"""Pluggable, stdlib-only LLM providers with BYOK config support and pinned model IDs."""
from __future__ import annotations

import http.client
import json
import os
import re
import shutil
import socket
import subprocess
import tempfile
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat.config import (
    DEFAULT_BASE_URLS,
    DEFAULT_MODELS,
    LOOPBACK_HOSTS,
    get_api_key,
    get_base_url,
    load_config,
    normalize_provider,
    scrub_secrets,
    validate_base_url,
)

_MAX_RESPONSE_BYTES = 4_194_304
_ORIGINAL_URLOPEN = urllib.request.urlopen


class _NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Block all HTTP 3xx redirects so API key headers are never forwarded cross-origin."""

    def redirect_request(self, req: Any, fp: Any, code: int, msg: str, headers: Any, newurl: str) -> Any:
        raise urllib.error.HTTPError(
            req.full_url,
            code,
            "HTTP redirects are disabled for security",
            headers,
            fp,
        )


def _build_secure_opener(*, allow_loopback_http: bool = False) -> urllib.request.OpenerDirector:
    """Build an OpenerDirector without file/ftp/data handlers, redirects, or remote plain HTTP."""
    opener = urllib.request.OpenerDirector()
    handlers: List[Any] = [
        urllib.request.ProxyHandler(),
        urllib.request.UnknownHandler(),
        urllib.request.HTTPDefaultErrorHandler(),
        urllib.request.HTTPErrorProcessor(),
        _NoRedirectHandler(),
        urllib.request.HTTPSHandler(),
    ]
    if allow_loopback_http:
        handlers.append(urllib.request.HTTPHandler())
    for handler in handlers:
        opener.add_handler(handler)
    return opener


def _open_url(
    req: urllib.request.Request,
    *,
    timeout: int,
    allow_loopback_http: bool,
) -> Any:
    # Preserve unittest.mock.patch("urllib.request.urlopen", ...) compatibility.
    if urllib.request.urlopen is not _ORIGINAL_URLOPEN:
        return urllib.request.urlopen(req, timeout=timeout)
    opener = _build_secure_opener(allow_loopback_http=allow_loopback_http)
    return opener.open(req, timeout=timeout)


def _validate_gemini_model(model: str) -> str:
    """Validate and URL-encode a Gemini model ID to prevent path/query injection."""
    raw = str(model)
    if any(ord(ch) < 0x20 or ord(ch) >= 0x7F for ch in raw):
        raise ValueError("invalid Gemini model identifier")
    cleaned = raw.strip()
    if (
        not cleaned
        or ".." in cleaned
        or any(ch in cleaned for ch in ("/", "\\", "?", "#", "%"))
    ):
        raise ValueError("invalid Gemini model identifier")
    return urllib.parse.quote(cleaned, safe="._-")

_SYSTEM_PROMPT = (
    "You are LEAN CAT, a rigorous Solana security auditor and formal-methods reviewer. "
    "Return valid JSON matching the requested schema only."
)


@dataclass
class ProviderResponse:
    provider: str
    model: str
    data: Dict[str, Any]


def codex_executable() -> str:
    bundled = Path("/Applications/ChatGPT.app/Contents/Resources/codex-cli/bin/codex")
    binary = shutil.which("codex") or (str(bundled) if os.access(bundled, os.X_OK) else None)
    if not binary:
        raise ValueError("Codex CLI not found. Install and sign into Codex, or configure an API key.")
    return binary


def detect_provider(preferred: Optional[str] = None) -> str:
    """Resolve the active LLM provider.

    Precedence:
    1. Explicit provider argument (normalizing 'google' -> 'gemini')
    2. Saved config `default_provider`
    3. Environment API keys (ANTHROPIC, OPENAI, GEMINI/GOOGLE, OPENROUTER, OLLAMA)
    4. Saved config API keys / Ollama base URL
    5. Local Codex CLI
    """
    if preferred is not None:
        cleaned = str(preferred).strip().lower()
        if cleaned and cleaned != "auto":
            normalized = normalize_provider(cleaned)
            assert normalized is not None
            return normalized

    cfg = load_config()
    if cfg.get("default_provider"):
        return str(cfg["default_provider"])

    if os.environ.get("ANTHROPIC_API_KEY", "").strip():
        return "anthropic"
    if os.environ.get("OPENAI_API_KEY", "").strip():
        return "openai"
    if os.environ.get("GEMINI_API_KEY", "").strip() or os.environ.get("GOOGLE_API_KEY", "").strip():
        return "gemini"
    if os.environ.get("VENICE_API_KEY", "").strip():
        return "venice"
    if os.environ.get("OPENROUTER_API_KEY", "").strip():
        return "openrouter"
    if os.environ.get("NOUS_API_KEY", "").strip():
        return "nous"
    if os.environ.get("OLLAMA_BASE_URL", "").strip() or os.environ.get("OLLAMA_API_KEY", "").strip():
        return "ollama"
    if (
        os.environ.get("OPENAI_COMPAT_BASE_URL", "").strip()
        or os.environ.get("OPENAI_COMPAT_API_KEY", "").strip()
        or os.environ.get("LOCAL_LLM_API_KEY", "").strip()
    ):
        return "openai-compat"

    saved_keys = cfg.get("keys") or {}
    saved_urls = cfg.get("base_urls") or {}
    for candidate in ("anthropic", "openai", "gemini", "venice", "openrouter", "nous"):
        if saved_keys.get(candidate):
            return candidate
    if saved_keys.get("ollama") or saved_urls.get("ollama"):
        return "ollama"
    if saved_keys.get("openai-compat") or saved_urls.get("openai-compat"):
        return "openai-compat"

    try:
        codex_executable()
        return "codex"
    except ValueError as exc:
        raise ValueError(
            "No LLM provider available. Run `leancat connect`, set ANTHROPIC_API_KEY, "
            "OPENAI_API_KEY, GEMINI_API_KEY/GOOGLE_API_KEY, VENICE_API_KEY, OPENROUTER_API_KEY, "
            "NOUS_API_KEY, OLLAMA_BASE_URL, or OPENAI_COMPAT_BASE_URL, sign into Codex CLI, or "
            "run with --offline for deterministic static analysis."
        ) from exc


def _http_json_post(
    url: str,
    payload: Dict[str, Any],
    headers: Dict[str, str],
    timeout: int = 180,
    *,
    secrets: Sequence[Optional[str]] = (),
) -> Dict[str, Any]:
    try:
        validated_url = validate_base_url(url)
        parts = urllib.parse.urlsplit(validated_url)
        allow_loopback_http = (
            parts.scheme == "http" and (parts.hostname or "").lower() in LOOPBACK_HOSTS
        )
        body = json.dumps(payload).encode("utf-8")
        req = urllib.request.Request(validated_url, data=body, headers=headers, method="POST")
        with _open_url(req, timeout=timeout, allow_loopback_http=allow_loopback_http) as resp:
            try:
                raw_bytes = resp.read(_MAX_RESPONSE_BYTES + 1)
            except TypeError:
                raw_bytes = resp.read()
            if len(raw_bytes) > _MAX_RESPONSE_BYTES:
                raise ValueError("provider response exceeded maximum allowed size")
            raw = raw_bytes.decode("utf-8")
            parsed = json.loads(raw)
            if not isinstance(parsed, dict):
                raise ValueError("provider returned unexpected JSON payload")
            return parsed
    except urllib.error.HTTPError as exc:
        if 300 <= exc.code < 400:
            raise ValueError(f"provider HTTP redirect {exc.code} blocked for security") from None
        raise ValueError(
            f"provider HTTP error {exc.code}; check API key, model name, and quota"
        ) from None
    except urllib.error.URLError as exc:
        reason = scrub_secrets(str(exc.reason), extra_secrets=secrets)
        raise ValueError(f"provider network error: {reason}") from None
    except (TimeoutError, socket.timeout):
        raise ValueError(f"provider request timed out after {timeout}s") from None
    except (UnicodeDecodeError, json.JSONDecodeError):
        raise ValueError("provider returned invalid JSON response") from None
    except (ValueError, UnicodeEncodeError, http.client.HTTPException, OSError) as exc:
        detail = scrub_secrets(str(exc), extra_secrets=secrets)
        if detail.startswith("provider "):
            raise ValueError(detail) from None
        raise ValueError(f"provider request failed: {detail}") from None


_THINK_BLOCK_RE = re.compile(
    r"(?is)<(?:think|thinking|reasoning)>.*?</(?:think|thinking|reasoning)>"
)
_FENCED_JSON_RE = re.compile(r"```(?:json)?\s*\n(.*?)\n```", re.DOTALL | re.IGNORECASE)


def _extract_json_object(text: Any) -> Dict[str, Any]:
    if isinstance(text, dict):
        return text
    if not isinstance(text, str):
        raise ValueError("provider returned non-text structured content")
    # Strip chain-of-thought blocks emitted by reasoning / abliterated open-weight models
    cleaned = _THINK_BLOCK_RE.sub("", text).strip()
    if cleaned.startswith("```"):
        lines = cleaned.splitlines()
        if len(lines) >= 3 and lines[-1].strip() == "```":
            cleaned = "\n".join(lines[1:-1]).strip()
    candidates: List[str] = [cleaned]
    for match in _FENCED_JSON_RE.finditer(cleaned):
        candidates.append(match.group(1).strip())

    saw_non_dict_json = False
    for candidate in candidates:
        if not candidate:
            continue
        try:
            parsed = json.loads(candidate)
        except json.JSONDecodeError:
            continue
        if isinstance(parsed, dict):
            return parsed
        saw_non_dict_json = True

    # Fallback: scan balanced JSON objects via JSONDecoder.raw_decode so prose mentioning
    # Rust/Lean braces (e.g. `struct Foo { x: u64 }`) does not break JSON extraction.
    decoder = json.JSONDecoder()
    pos = 0
    while True:
        brace_idx = cleaned.find("{", pos)
        if brace_idx == -1:
            break
        try:
            parsed, _end = decoder.raw_decode(cleaned, brace_idx)
        except json.JSONDecodeError:
            pos = brace_idx + 1
            continue
        if isinstance(parsed, dict):
            return parsed
        pos = brace_idx + 1

    if saw_non_dict_json:
        raise ValueError("provider structured response must be a JSON object")
    raise ValueError("provider returned invalid structured JSON")


def _chat_completions_url(base_url: str, *, require_v1: bool = False) -> str:
    clean = base_url.rstrip("/")
    if clean.endswith("/chat/completions"):
        return clean
    if require_v1 and not clean.endswith("/v1"):
        return f"{clean}/v1/chat/completions"
    return f"{clean}/chat/completions"


def _openai_compatible_payload(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    *,
    include_response_format: bool = True,
) -> Dict[str, Any]:
    user_content = prompt
    if not include_response_format:
        schema_json = json.dumps(schema, separators=(",", ":"))
        user_content = (
            f"{prompt}\n\n"
            "Return ONLY a single valid JSON object matching this JSON Schema "
            f"(no prose, no markdown fences): {schema_json}"
        )
    payload: Dict[str, Any] = {
        "model": model,
        "temperature": 0,
        "messages": [
            {"role": "system", "content": _SYSTEM_PROMPT},
            {"role": "user", "content": user_content},
        ],
    }
    if include_response_format:
        payload["response_format"] = {
            "type": "json_schema",
            "json_schema": {"name": "leancat_output", "strict": True, "schema": schema},
        }
    return payload


def _post_openai_compatible_with_fallback(
    url: str,
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    headers: Dict[str, str],
    timeout: int,
    *,
    secrets: Sequence[Optional[str]] = (),
) -> Dict[str, Any]:
    """Post to an OpenAI-compatible server, retrying without strict json_schema on HTTP 400/422."""
    strict_payload = _openai_compatible_payload(prompt, schema, model, include_response_format=True)
    try:
        return _http_json_post(url, strict_payload, headers, timeout=timeout, secrets=secrets)
    except ValueError as exc:
        msg = str(exc)
        if any(f"HTTP error {code}" in msg for code in (400, 422)):
            fallback_payload = _openai_compatible_payload(
                prompt, schema, model, include_response_format=False
            )
            return _http_json_post(
                url, fallback_payload, headers, timeout=timeout, secrets=secrets
            )
        raise


def _parse_chat_completion_response(
    resp: Dict[str, Any], provider: str, model: str
) -> ProviderResponse:
    try:
        content = resp["choices"][0]["message"]["content"]
    except (KeyError, IndexError, TypeError):
        raise ValueError(f"{provider} response did not include message content") from None
    return ProviderResponse(provider, str(resp.get("model") or model), _extract_json_object(content))


def call_structured_llm(
    prompt: str,
    schema: Dict[str, Any],
    *,
    provider: Optional[str] = None,
    model: Optional[str] = None,
    timeout: int = 180,
) -> ProviderResponse:
    """Invoke a configured LLM provider with strict JSON schema output."""
    chosen = detect_provider(provider)
    cfg = load_config()
    configured_model = (cfg.get("models") or {}).get(chosen)
    chosen_model = model or configured_model or DEFAULT_MODELS[chosen]

    if chosen == "codex":
        return _call_codex(prompt, schema, chosen_model, timeout)
    if chosen == "openai":
        return _call_openai(prompt, schema, chosen_model, timeout, cfg=cfg)
    if chosen == "anthropic":
        return _call_anthropic(prompt, schema, chosen_model, timeout, cfg=cfg)
    if chosen == "gemini":
        return _call_gemini(prompt, schema, chosen_model, timeout, cfg=cfg)
    if chosen == "venice":
        return _call_venice(prompt, schema, chosen_model, timeout, cfg=cfg)
    if chosen == "openrouter":
        return _call_openrouter(prompt, schema, chosen_model, timeout, cfg=cfg)
    if chosen == "nous":
        return _call_nous(prompt, schema, chosen_model, timeout, cfg=cfg)
    if chosen == "ollama":
        return _call_ollama(prompt, schema, chosen_model, timeout, cfg=cfg)
    if chosen == "openai-compat":
        return _call_openai_compat(prompt, schema, chosen_model, timeout, cfg=cfg)
    raise ValueError(f"unsupported provider: {chosen}")


def _call_codex(
    prompt: str, schema: Dict[str, Any], model: str, timeout: int
) -> ProviderResponse:
    binary = codex_executable()
    env = {
        k: os.environ[k]
        for k in ("HOME", "PATH", "TMPDIR", "USER", "LOGNAME", "LANG")
        if k in os.environ
    }
    with tempfile.TemporaryDirectory(prefix="leancat-review-") as tmp:
        work = Path(tmp)
        inbox = work / "empty"
        inbox.mkdir()
        schema_path, answer_path = work / "schema.json", work / "answer.json"
        schema_path.write_text(json.dumps(schema), encoding="utf-8")
        command = [
            binary,
            "--ask-for-approval",
            "never",
            "exec",
            "--ignore-user-config",
            "--ignore-rules",
            "--ephemeral",
            "--skip-git-repo-check",
            "--sandbox",
            "read-only",
            "--no-subagents",
            "--disable",
            "shell_tool",
            "--disable",
            "unified_exec",
            "--disable",
            "hooks",
            "--disable",
            "external_agent_memory_import",
            "-c",
            'web_search="disabled"',
            "--color",
            "never",
            "--output-schema",
            str(schema_path),
            "--output-last-message",
            str(answer_path),
        ]
        if model and model != "codex-cli":
            command.extend(["-m", model])
        command.append("-")
        result = subprocess.run(
            command,
            cwd=inbox,
            env=env,
            input=prompt,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
        if result.returncode or not answer_path.is_file():
            raise ValueError(
                f"Codex did not return a review (exit {result.returncode}); check `codex login status`"
            )
        return ProviderResponse("codex", model, _extract_json_object(answer_path.read_text(encoding="utf-8")))


def _call_openai(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("openai", cfg=cfg)
    if not api_key:
        raise ValueError(
            "OpenAI API key is not configured. Set OPENAI_API_KEY or run `leancat connect --provider openai`."
        )
    base_url = get_base_url("openai", cfg=cfg) or DEFAULT_BASE_URLS["openai"]
    payload = _openai_compatible_payload(prompt, schema, model)
    resp = _http_json_post(
        _chat_completions_url(base_url),
        payload,
        {"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"},
        timeout=timeout,
        secrets=(api_key,),
    )
    return _parse_chat_completion_response(resp, "openai", model)


def _call_anthropic(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("anthropic", cfg=cfg)
    if not api_key:
        raise ValueError(
            "Anthropic API key is not configured. Set ANTHROPIC_API_KEY or run `leancat connect --provider anthropic`."
        )
    base_url = (get_base_url("anthropic", cfg=cfg) or DEFAULT_BASE_URLS["anthropic"]).rstrip("/")
    if base_url.endswith("/v1/messages"):
        url = base_url
    elif base_url.endswith("/v1"):
        url = f"{base_url}/messages"
    else:
        url = f"{base_url}/v1/messages"

    payload = {
        "model": model,
        "max_tokens": 4096,
        "temperature": 0,
        "system": (
            "You are LEAN CAT, a rigorous Solana security auditor and formal-methods reviewer. "
            "Always emit your complete answer via the submit_result tool."
        ),
        "tools": [
            {
                "name": "submit_result",
                "description": "Return the structured LEAN CAT audit or verification plan.",
                "input_schema": schema,
            }
        ],
        "tool_choice": {"type": "tool", "name": "submit_result"},
        "messages": [{"role": "user", "content": prompt}],
    }
    resp = _http_json_post(
        url,
        payload,
        {
            "x-api-key": api_key,
            "anthropic-version": "2023-06-01",
            "Content-Type": "application/json",
        },
        timeout=timeout,
        secrets=(api_key,),
    )
    for block in resp.get("content", []):
        if isinstance(block, dict) and block.get("type") == "tool_use" and block.get("name") == "submit_result":
            data = block.get("input")
            if isinstance(data, dict):
                return ProviderResponse("anthropic", str(resp.get("model") or model), data)
    raise ValueError("Anthropic response did not include structured submit_result output")


def _call_gemini(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("gemini", cfg=cfg)
    if not api_key:
        raise ValueError(
            "Google Gemini API key is not configured. Set GEMINI_API_KEY or GOOGLE_API_KEY, "
            "or run `leancat connect --provider google`."
        )
    base_url = (get_base_url("gemini", cfg=cfg) or DEFAULT_BASE_URLS["gemini"]).rstrip("/")
    payload = {
        "contents": [{"role": "user", "parts": [{"text": prompt}]}],
        "generationConfig": {
            "temperature": 0,
            "responseMimeType": "application/json",
            "responseSchema": schema,
        },
    }
    encoded_model = _validate_gemini_model(model)
    resp = _http_json_post(
        f"{base_url}/models/{encoded_model}:generateContent",
        payload,
        {"x-goog-api-key": api_key, "Content-Type": "application/json"},
        timeout=timeout,
        secrets=(api_key,),
    )
    try:
        text = resp["candidates"][0]["content"]["parts"][0]["text"]
    except (KeyError, IndexError, TypeError):
        raise ValueError("Google Gemini response did not include structured content") from None
    return ProviderResponse("gemini", model, _extract_json_object(text))


def _call_openrouter(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("openrouter", cfg=cfg)
    if not api_key:
        raise ValueError(
            "OpenRouter API key is not configured. Set OPENROUTER_API_KEY or run `leancat connect --provider openrouter`."
        )
    base_url = get_base_url("openrouter", cfg=cfg) or DEFAULT_BASE_URLS["openrouter"]
    headers = {
        "Authorization": f"Bearer {api_key}",
        "Content-Type": "application/json",
        "X-Title": os.environ.get("OPENROUTER_TITLE", "LEAN CAT"),
    }
    referer = (
        os.environ.get("OPENROUTER_REFERER", "").strip()
        or os.environ.get("OPENROUTER_HTTP_REFERER", "").strip()
    )
    if referer:
        headers["HTTP-Referer"] = referer
    payload = _openai_compatible_payload(prompt, schema, model)
    resp = _http_json_post(
        _chat_completions_url(base_url),
        payload,
        headers,
        timeout=timeout,
        secrets=(api_key,),
    )
    return _parse_chat_completion_response(resp, "openrouter", model)


def _call_venice(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("venice", cfg=cfg)
    if not api_key:
        raise ValueError(
            "Venice AI API key is not configured. Set VENICE_API_KEY or run `leancat connect --provider venice`."
        )
    base_url = get_base_url("venice", cfg=cfg) or DEFAULT_BASE_URLS["venice"]
    resp = _post_openai_compatible_with_fallback(
        _chat_completions_url(base_url),
        prompt,
        schema,
        model,
        {"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"},
        timeout=timeout,
        secrets=(api_key,),
    )
    return _parse_chat_completion_response(resp, "venice", model)


def _call_nous(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("nous", cfg=cfg)
    if not api_key:
        raise ValueError(
            "Nous / Hermes API key is not configured. Set NOUS_API_KEY or run `leancat connect --provider nous`."
        )
    base_url = get_base_url("nous", cfg=cfg) or DEFAULT_BASE_URLS["nous"]
    resp = _post_openai_compatible_with_fallback(
        _chat_completions_url(base_url),
        prompt,
        schema,
        model,
        {"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"},
        timeout=timeout,
        secrets=(api_key,),
    )
    return _parse_chat_completion_response(resp, "nous", model)


def _call_ollama(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("ollama", cfg=cfg) or "ollama"
    base_url = get_base_url("ollama", cfg=cfg) or DEFAULT_BASE_URLS["ollama"]
    secrets_to_scrub = (api_key,) if api_key != "ollama" else ()
    resp = _post_openai_compatible_with_fallback(
        _chat_completions_url(base_url, require_v1=True),
        prompt,
        schema,
        model,
        {"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"},
        timeout=timeout,
        secrets=secrets_to_scrub,
    )
    return _parse_chat_completion_response(resp, "ollama", model)


def _call_openai_compat(
    prompt: str,
    schema: Dict[str, Any],
    model: str,
    timeout: int,
    *,
    cfg: Optional[Dict[str, Any]] = None,
) -> ProviderResponse:
    api_key = get_api_key("openai-compat", cfg=cfg) or "local"
    base_url = get_base_url("openai-compat", cfg=cfg) or DEFAULT_BASE_URLS["openai-compat"]
    headers = {"Content-Type": "application/json"}
    secrets_to_scrub: Tuple[str, ...] = ()
    if api_key and api_key != "local":
        headers["Authorization"] = f"Bearer {api_key}"
        secrets_to_scrub = (api_key,)
    else:
        headers["Authorization"] = "Bearer local"
    resp = _post_openai_compatible_with_fallback(
        _chat_completions_url(base_url),
        prompt,
        schema,
        model,
        headers,
        timeout=timeout,
        secrets=secrets_to_scrub,
    )
    return _parse_chat_completion_response(resp, "openai-compat", model)
