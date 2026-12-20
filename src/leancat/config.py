"""Secure BYOK configuration store and cross-model routing for LEAN CAT."""
from __future__ import annotations

import errno
import json
import os
import re
import secrets
import shutil
import stat
import subprocess
import urllib.parse
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

CANONICAL_PROVIDERS: Tuple[str, ...] = (
    "gemini",
    "anthropic",
    "openai",
    "venice",
    "openrouter",
    "nous",
    "ollama",
    "openai-compat",
    "codex",
)

PROVIDER_ALIASES: Dict[str, str] = {
    "google": "gemini",
    "veniceai": "venice",
    "hermes": "nous",
    "vllm": "openai-compat",
    "lmstudio": "openai-compat",
    "llamacpp": "openai-compat",
    "local": "openai-compat",
    "custom": "openai-compat",
    "abliterated": "openai-compat",
}

PROVIDER_CHOICES: Tuple[str, ...] = (
    "google",
    "gemini",
    "anthropic",
    "openai",
    "venice",
    "veniceai",
    "openrouter",
    "nous",
    "hermes",
    "ollama",
    "openai-compat",
    "vllm",
    "lmstudio",
    "llamacpp",
    "local",
    "custom",
    "abliterated",
    "codex",
)

PROVIDER_LABELS: Dict[str, str] = {
    "gemini": "Google Gemini",
    "anthropic": "Anthropic Claude",
    "openai": "OpenAI",
    "venice": "Venice AI",
    "openrouter": "OpenRouter",
    "nous": "Nous / Hermes",
    "ollama": "Ollama (Local)",
    "openai-compat": "OpenAI-Compatible",
    "codex": "Codex CLI",
}

DEFAULT_MODELS: Dict[str, str] = {
    "gemini": "gemini-2.5-pro",
    "anthropic": "claude-sonnet-4-20250514",
    "openai": "gpt-4.1",
    "venice": "venice-uncensored",
    "openrouter": "anthropic/claude-sonnet-4",
    "nous": "Hermes-3-Llama-3.1-70B",
    "ollama": "qwen2.5-coder:32b",
    "openai-compat": "qwen2.5-coder-32b-abliterated",
    "codex": "codex-cli",
}

PROVIDER_ENV_VARS: Dict[str, Tuple[str, ...]] = {
    "gemini": ("GEMINI_API_KEY", "GOOGLE_API_KEY"),
    "anthropic": ("ANTHROPIC_API_KEY",),
    "openai": ("OPENAI_API_KEY",),
    "venice": ("VENICE_API_KEY",),
    "openrouter": ("OPENROUTER_API_KEY",),
    "nous": ("NOUS_API_KEY",),
    "ollama": ("OLLAMA_API_KEY",),
    "openai-compat": ("OPENAI_COMPAT_API_KEY", "LOCAL_LLM_API_KEY"),
    "codex": (),
}

BASE_URL_ENV_VARS: Dict[str, str] = {
    "gemini": "GEMINI_BASE_URL",
    "anthropic": "ANTHROPIC_BASE_URL",
    "openai": "OPENAI_BASE_URL",
    "venice": "VENICE_BASE_URL",
    "openrouter": "OPENROUTER_BASE_URL",
    "nous": "NOUS_BASE_URL",
    "ollama": "OLLAMA_BASE_URL",
    "openai-compat": "OPENAI_COMPAT_BASE_URL",
}

DEFAULT_BASE_URLS: Dict[str, str] = {
    "gemini": "https://generativelanguage.googleapis.com/v1beta",
    "anthropic": "https://api.anthropic.com",
    "openai": "https://api.openai.com/v1",
    "venice": "https://api.venice.ai/api/v1",
    "openrouter": "https://openrouter.ai/api/v1",
    "nous": "https://inference-api.nousresearch.com/v1",
    "ollama": "http://localhost:11434/v1",
    "openai-compat": "http://localhost:1234/v1",
}

VALID_ROLES: Tuple[str, ...] = ("auditor", "skeptic", "prover")

_CONFIG_VERSION = 1
_MAX_CONFIG_BYTES = 262_144
LOOPBACK_HOSTS = frozenset({"localhost", "127.0.0.1", "::1"})
_BEARER_RE = re.compile(r"(?i)(bearer\s+)([^\s'\"\\,;]{4,}|(?:[^\s'\"]|\\[rntx0-9a-fA-F]){4,})")
_QUERY_KEY_RE = re.compile(r"(?i)([?&](?:api_?key|key|token)=)([^&\s]+)")
_URL_USERINFO_RE = re.compile(r"(://)([^/\s@]+)@")
_HEADER_SECRET_RE = re.compile(
    r"(?i)((?:authorization|x-api-key|x-goog-api-key|api-key)\s*[:=]\s*(?:bearer\s+)?)(['\"]?)([^\s'\";,]{4,})\2"
)
_INVALID_HEADER_RE = re.compile(r"(?i)(invalid header value\s+)(.+)")


def config_path() -> Path:
    """Return the active LEAN CAT BYOK configuration file path."""
    override = os.environ.get("LEANCAT_CONFIG")
    if override:
        return Path(override).expanduser()
    xdg = os.environ.get("XDG_CONFIG_HOME")
    base = Path(xdg).expanduser() if xdg else (Path.home() / ".config")
    return base / "leancat" / "config.json"


def normalize_provider(name: Optional[str]) -> Optional[str]:
    """Normalize provider aliases (e.g. 'google' -> 'gemini') to canonical IDs."""
    if name is None:
        return None
    cleaned = str(name).strip().lower()
    if not cleaned:
        return None
    canonical = PROVIDER_ALIASES.get(cleaned, cleaned)
    if canonical not in CANONICAL_PROVIDERS:
        choices = ", ".join(PROVIDER_CHOICES)
        raise ValueError(f"unknown provider {name!r}; choose from: {choices}")
    return canonical


def _normalize_role(role: Optional[str], *, allow_default_none: bool = False) -> Optional[str]:
    if role is None:
        return None if allow_default_none else "auditor"
    cleaned = str(role).strip().lower()
    if not cleaned or cleaned == "default":
        return None if allow_default_none else "auditor"
    if cleaned in VALID_ROLES:
        return cleaned
    raise ValueError(f"unknown role {role!r}; choose from: default, auditor, skeptic, prover")


def default_model_for(provider: str) -> str:
    """Return the pinned default model ID for a supported provider."""
    canonical = normalize_provider(provider)
    assert canonical is not None
    return DEFAULT_MODELS[canonical]


def validate_api_key(key: str) -> str:
    """Validate an API key contains printable ASCII only (no control chars or non-ASCII)."""
    if not isinstance(key, str):
        raise ValueError("API key must be a string")
    if any(ch in "\r\n\0" or ord(ch) < 0x20 or ord(ch) >= 0x7F for ch in key):
        raise ValueError("API key must contain printable ASCII characters only (no control characters)")
    cleaned = key.strip()
    if any(ord(ch) < 0x20 or ord(ch) >= 0x7F for ch in cleaned):
        raise ValueError("API key must contain printable ASCII characters only (no control characters)")
    return cleaned


def validate_base_url(url: str) -> str:
    """Validate provider base_url scheme: https:// for remote hosts; http:// only for loopback."""
    if not isinstance(url, str):
        raise ValueError("base_url must be a string")
    if any(ch in "\r\n\0" or ord(ch) < 0x20 or ord(ch) >= 0x7F for ch in url):
        raise ValueError("base_url contains invalid control or non-ASCII characters")
    cleaned = url.strip().rstrip("/")
    if not cleaned:
        raise ValueError("base_url must not be empty")
    try:
        parts = urllib.parse.urlsplit(cleaned)
        _ = parts.port  # Validates numeric port if present
    except ValueError as exc:
        raise ValueError("invalid base_url format") from exc
    scheme = (parts.scheme or "").lower()
    host = (parts.hostname or "").lower()
    if scheme not in ("https", "http"):
        raise ValueError("base_url must use https:// (or http:// for localhost/127.0.0.1/::1)")
    if not host:
        raise ValueError("base_url must include a valid hostname")
    if scheme == "http" and host not in LOOPBACK_HOSTS:
        raise ValueError(
            "base_url must use https:// for remote hosts (http:// is allowed only for localhost, 127.0.0.1, or ::1)"
        )
    return cleaned


def _is_unsafe_symlink_parent(parent: Path) -> bool:
    """Return True if parent is a symlink other than macOS's root-owned /tmp -> private/tmp."""
    if not parent.is_symlink():
        return False
    try:
        st = os.lstat(parent)
        if str(parent) == "/tmp" and st.st_uid == 0 and os.readlink(parent) == "private/tmp":
            return False
    except OSError:
        return True
    return True


def masked_key(key: Optional[str]) -> str:
    """Return a non-reversible masked preview of an API key (never raw secrets)."""
    if not key:
        return ""
    text = str(key).strip()
    if not text:
        return ""
    if len(text) < 12:
        return "***"
    if len(text) < 16:
        return f"***{text[-4:]}"
    return f"{text[:4]}…{text[-4:]}"


def _sanitize_url(url: Optional[str]) -> Optional[str]:
    if not url:
        return None
    try:
        parts = urllib.parse.urlsplit(url)
    except ValueError:
        return "[invalid-url]"
    if parts.username or parts.password:
        host = parts.hostname or ""
        if parts.port is not None:
            host = f"{host}:{parts.port}"
        netloc = f"***@{host}" if host else "***"
        return urllib.parse.urlunsplit((parts.scheme, netloc, parts.path, "", ""))
    if parts.query:
        return urllib.parse.urlunsplit((parts.scheme, parts.netloc, parts.path, "", ""))
    return url


def scrub_secrets(text: str, extra_secrets: Sequence[Optional[str]] = ()) -> str:
    """Remove any known secret values or auth tokens from an error/status string."""
    cleaned = str(text)
    candidates: List[str] = []
    for item in extra_secrets:
        if item and len(item) >= 4:
            candidates.append(item)
            escaped = repr(item)[1:-1]
            if escaped and len(escaped) >= 4 and escaped != item:
                candidates.append(escaped)
    for env_names in PROVIDER_ENV_VARS.values():
        for env_name in env_names:
            val = os.environ.get(env_name, "").strip()
            if val and len(val) >= 4:
                candidates.append(val)
                escaped = repr(val)[1:-1]
                if escaped and len(escaped) >= 4 and escaped != val:
                    candidates.append(escaped)
    for secret in sorted(set(candidates), key=len, reverse=True):
        cleaned = cleaned.replace(secret, "[REDACTED]")
    cleaned = _URL_USERINFO_RE.sub(r"\1[REDACTED]@", cleaned)
    cleaned = _INVALID_HEADER_RE.sub(r"\1[REDACTED]", cleaned)
    cleaned = _HEADER_SECRET_RE.sub(r"\1\2[REDACTED]\2", cleaned)
    cleaned = _BEARER_RE.sub(r"\1[REDACTED]", cleaned)
    cleaned = _QUERY_KEY_RE.sub(r"\1[REDACTED]", cleaned)
    if len(cleaned) > 300:
        cleaned = cleaned[:297] + "..."
    return cleaned


def _empty_config() -> Dict[str, Any]:
    return {
        "version": _CONFIG_VERSION,
        "default_provider": None,
        "keys": {},
        "models": {},
        "base_urls": {},
        "roles": {},
    }


def _normalize_config_dict(raw: Any) -> Dict[str, Any]:
    if not isinstance(raw, dict):
        raise ValueError("LEAN CAT config file must contain a JSON object")

    out = _empty_config()

    default_prov = raw.get("default_provider")
    if isinstance(default_prov, str) and default_prov.strip():
        out["default_provider"] = normalize_provider(default_prov)

    raw_keys = raw.get("keys")
    if isinstance(raw_keys, dict):
        for k, v in raw_keys.items():
            if isinstance(k, str) and isinstance(v, str) and v.strip():
                canonical = normalize_provider(k)
                if canonical:
                    out["keys"][canonical] = validate_api_key(v)

    raw_models = raw.get("models")
    if isinstance(raw_models, dict):
        for k, v in raw_models.items():
            if isinstance(k, str) and isinstance(v, str) and v.strip():
                canonical = normalize_provider(k)
                if canonical:
                    out["models"][canonical] = v.strip()

    raw_urls = raw.get("base_urls")
    if isinstance(raw_urls, dict):
        for k, v in raw_urls.items():
            if isinstance(k, str) and isinstance(v, str) and v.strip():
                canonical = normalize_provider(k)
                if canonical:
                    out["base_urls"][canonical] = validate_base_url(v)

    raw_roles = raw.get("roles")
    if isinstance(raw_roles, dict):
        for role_name, spec in raw_roles.items():
            if not isinstance(role_name, str) or not isinstance(spec, dict):
                continue
            canonical_role = _normalize_role(role_name)
            if canonical_role not in VALID_ROLES:
                continue
            entry: Dict[str, str] = {}
            prov = spec.get("provider")
            if isinstance(prov, str) and prov.strip():
                canonical_prov = normalize_provider(prov)
                if canonical_prov:
                    entry["provider"] = canonical_prov
            mod = spec.get("model")
            if isinstance(mod, str) and mod.strip():
                entry["model"] = mod.strip()
            if entry:
                out["roles"][canonical_role] = entry

    return out


def load_config() -> Dict[str, Any]:
    """Load and normalize the BYOK configuration file, returning an empty config if absent."""
    path = config_path()
    if _is_unsafe_symlink_parent(path.parent):
        raise ValueError(f"LEAN CAT config parent must not be a symlink: {path.parent}")
    if path.is_symlink():
        raise ValueError(f"LEAN CAT config path must be a regular file: {path}")

    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK

    try:
        fd = os.open(path, flags)
    except FileNotFoundError:
        return _empty_config()
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.EISDIR, errno.ENXIO):
            raise ValueError(f"LEAN CAT config path must be a regular file: {path}") from exc
        raise ValueError(f"cannot read LEAN CAT config file: {path}") from exc

    with os.fdopen(fd, "rb") as handle:
        st = os.fstat(handle.fileno())
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"LEAN CAT config path must be a regular file: {path}")
        raw_bytes = handle.read(_MAX_CONFIG_BYTES + 1)

    if len(raw_bytes) > _MAX_CONFIG_BYTES:
        raise ValueError("LEAN CAT config file is too large")
    try:
        parsed = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("LEAN CAT config file contains invalid JSON") from exc
    return _normalize_config_dict(parsed)


def save_config(cfg: Dict[str, Any]) -> Path:
    """Atomically save configuration with strict 0o700 dedicated dir and 0o600 file permissions."""
    path = config_path()
    parent = path.parent
    if _is_unsafe_symlink_parent(parent):
        raise ValueError(f"refusing to write config inside symlink directory: {parent}")
    if path.is_symlink():
        raise ValueError(f"refusing to write config through symlink: {path}")
    if path.exists() and not path.is_file():
        raise ValueError(f"LEAN CAT config path must be a regular file: {path}")

    parent_existed = parent.exists()
    if not parent_existed:
        parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    if _is_unsafe_symlink_parent(parent):
        raise ValueError(f"refusing to write config inside symlink directory: {parent}")

    parent_lstat = os.lstat(parent)
    if not parent.is_symlink():
        has_sticky = bool(parent_lstat.st_mode & stat.S_ISVTX)
        is_owned = (not hasattr(os, "geteuid")) or (parent_lstat.st_uid == os.geteuid())
        should_chmod_parent = (not parent_existed) or (
            parent.name == "leancat" and is_owned and not has_sticky
        )
        if should_chmod_parent and is_owned and not has_sticky:
            os.chmod(parent, 0o700)

    normalized = _normalize_config_dict(cfg)
    payload = (json.dumps(normalized, indent=2, sort_keys=True) + "\n").encode("utf-8")

    tmp_path = parent / f".{path.name}.{os.getpid()}.{secrets.token_hex(6)}.tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    fd = os.open(tmp_path, flags, 0o600)
    try:
        with os.fdopen(fd, "wb") as handle:
            os.fchmod(handle.fileno(), 0o600)
            handle.write(payload)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp_path, path)
    except Exception:
        try:
            tmp_path.unlink()
        except OSError:
            pass
        raise
    return path


def _env_api_key_info(canonical_provider: str) -> Tuple[Optional[str], Optional[str]]:
    for env_var in PROVIDER_ENV_VARS.get(canonical_provider, ()):
        raw_val = os.environ.get(env_var, "")
        if raw_val.strip():
            return env_var, validate_api_key(raw_val)
    return None, None


def get_api_key(provider: str, cfg: Optional[Dict[str, Any]] = None) -> Optional[str]:
    """Return the active API key for provider (env vars take precedence over saved config)."""
    canonical = normalize_provider(provider)
    if canonical is None:
        return None
    _, env_val = _env_api_key_info(canonical)
    if env_val:
        return env_val
    loaded = _normalize_config_dict(cfg) if cfg is not None else load_config()
    saved = loaded["keys"].get(canonical)
    if saved:
        return saved
    if canonical == "ollama":
        return "ollama"
    if canonical == "openai-compat":
        return "local"
    return None


def get_base_url(provider: str, cfg: Optional[Dict[str, Any]] = None) -> Optional[str]:
    """Return the active base URL for provider (env > saved config > default)."""
    canonical = normalize_provider(provider)
    if canonical is None:
        return None
    env_var = BASE_URL_ENV_VARS.get(canonical)
    if env_var:
        env_val = os.environ.get(env_var, "").strip()
        if env_val:
            return validate_base_url(env_val)
    loaded = _normalize_config_dict(cfg) if cfg is not None else load_config()
    saved = loaded["base_urls"].get(canonical)
    if saved:
        return validate_base_url(saved)
    default_url = DEFAULT_BASE_URLS.get(canonical)
    return validate_base_url(default_url) if default_url else None


def set_provider_config(
    provider: str,
    *,
    api_key: Optional[str] = None,
    model: Optional[str] = None,
    base_url: Optional[str] = None,
    set_default: bool = True,
    role: Optional[str] = None,
) -> Dict[str, Any]:
    """Persist provider credentials/model/base_url and optional role routing securely."""
    canonical = normalize_provider(provider)
    if canonical is None:
        raise ValueError("provider is required")
    target_role = _normalize_role(role, allow_default_none=True)

    cfg = load_config()

    if api_key is not None:
        validated_key = validate_api_key(api_key)
        if validated_key:
            cfg["keys"][canonical] = validated_key

    if base_url is not None:
        if base_url.strip():
            cfg["base_urls"][canonical] = validate_base_url(base_url)
    elif canonical in ("ollama", "openai-compat") and canonical not in cfg["base_urls"]:
        cfg["base_urls"][canonical] = DEFAULT_BASE_URLS[canonical]

    stripped_model = model.strip() if isinstance(model, str) and model.strip() else None

    if target_role is None:
        if stripped_model:
            cfg["models"][canonical] = stripped_model
        if set_default or not cfg.get("default_provider"):
            cfg["default_provider"] = canonical
        # Keep explicit auditor role aligned when setting default provider explicitly.
        if role is not None and str(role).strip().lower() == "default":
            cfg["roles"].pop("auditor", None)
    else:
        role_entry: Dict[str, str] = {"provider": canonical}
        if stripped_model:
            role_entry["model"] = stripped_model
        cfg["roles"][target_role] = role_entry
        if target_role == "auditor" and set_default and not cfg.get("default_provider"):
            cfg["default_provider"] = canonical

    save_config(cfg)
    return public_config_view(cfg)


def unset_provider_config(provider: str) -> Dict[str, Any]:
    """Remove stored credentials, overrides, and role bindings for a provider."""
    canonical = normalize_provider(provider)
    if canonical is None:
        raise ValueError("provider is required")
    cfg = load_config()
    cfg["keys"].pop(canonical, None)
    cfg["models"].pop(canonical, None)
    cfg["base_urls"].pop(canonical, None)
    if cfg.get("default_provider") == canonical:
        cfg["default_provider"] = None
    for role_name in list(cfg["roles"].keys()):
        if cfg["roles"][role_name].get("provider") == canonical:
            cfg["roles"].pop(role_name, None)
    save_config(cfg)
    return public_config_view(cfg)


def reset_config() -> Path:
    """Delete the stored BYOK configuration file if present."""
    path = config_path()
    if path.is_symlink():
        raise ValueError(f"refusing to delete symlink config path: {path}")
    if path.exists():
        path.unlink()
    return path


def _is_optional_key_provider_configured(loaded: Dict[str, Any], prov: str) -> bool:
    url_env = BASE_URL_ENV_VARS.get(prov)
    if url_env and os.environ.get(url_env, "").strip():
        return True
    _, key_val = _env_api_key_info(prov)
    if key_val:
        return True
    if prov in loaded["keys"] or prov in loaded["base_urls"] or prov in loaded["models"]:
        return True
    if loaded.get("default_provider") == prov:
        return True
    return any(spec.get("provider") == prov for spec in loaded["roles"].values())


def _is_ollama_configured(loaded: Dict[str, Any]) -> bool:
    return _is_optional_key_provider_configured(loaded, "ollama")


def _is_codex_configured(loaded: Dict[str, Any]) -> bool:
    if loaded.get("default_provider") == "codex" or "codex" in loaded["models"]:
        return True
    return any(spec.get("provider") == "codex" for spec in loaded["roles"].values())


def has_configured_llm(cfg: Optional[Dict[str, Any]] = None) -> bool:
    """Return True if any API key (env or saved config) or configured local endpoint exists."""
    loaded = _normalize_config_dict(cfg) if cfg is not None else load_config()
    for prov in ("gemini", "anthropic", "openai", "venice", "openrouter", "nous"):
        _, env_val = _env_api_key_info(prov)
        if env_val or loaded["keys"].get(prov):
            return True
    if _is_optional_key_provider_configured(loaded, "ollama"):
        return True
    if _is_optional_key_provider_configured(loaded, "openai-compat"):
        return True
    if _is_codex_configured(loaded):
        return True
    return False


def resolve_role_route(
    role: str,
    *,
    provider: Optional[str] = None,
    model: Optional[str] = None,
    cfg: Optional[Dict[str, Any]] = None,
) -> Tuple[Optional[str], Optional[str]]:
    """Resolve (provider, model) for role ('auditor', 'skeptic', 'prover').

    Precedence: explicit override > role-specific config > default config.
    """
    canonical_role = _normalize_role(role, allow_default_none=False)
    assert canonical_role is not None
    loaded = _normalize_config_dict(cfg) if cfg is not None else load_config()

    explicit_provider: Optional[str]
    if provider is None or str(provider).strip().lower() in ("", "auto"):
        explicit_provider = None
    else:
        explicit_provider = normalize_provider(provider)

    explicit_model = model.strip() if isinstance(model, str) and model.strip() else None

    role_cfg = loaded["roles"].get(canonical_role) or {}
    role_provider = role_cfg.get("provider")
    role_model = role_cfg.get("model")

    default_provider = loaded.get("default_provider")

    chosen_provider = explicit_provider or role_provider or default_provider

    if explicit_model:
        chosen_model: Optional[str] = explicit_model
    elif role_model and (explicit_provider is None or explicit_provider == role_provider):
        chosen_model = role_model
    elif chosen_provider is not None:
        chosen_model = loaded["models"].get(chosen_provider) or DEFAULT_MODELS.get(chosen_provider)
    else:
        chosen_model = None

    return chosen_provider, chosen_model


def public_config_view(cfg: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    """Return a JSON-serializable summary with ONLY masked keys, roles, and env overrides."""
    loaded = _normalize_config_dict(cfg) if cfg is not None else load_config()
    path = config_path()

    providers_view: Dict[str, Dict[str, Any]] = {}
    env_overrides: Dict[str, str] = {}

    for prov in CANONICAL_PROVIDERS:
        env_var, env_key = _env_api_key_info(prov)
        saved_key = loaded["keys"].get(prov)
        url_env_var = BASE_URL_ENV_VARS.get(prov)
        url_env_val = os.environ.get(url_env_var, "").strip() if url_env_var else ""

        if env_var and env_key:
            env_overrides[env_var] = masked_key(env_key)
        if url_env_var and url_env_val:
            env_overrides[url_env_var] = _sanitize_url(url_env_val.rstrip("/")) or ""

        if prov in ("ollama", "openai-compat"):
            configured = _is_optional_key_provider_configured(loaded, prov)
            if env_key:
                source = "env"
                key_preview = masked_key(env_key)
            elif saved_key:
                source = "config"
                key_preview = masked_key(saved_key)
            elif url_env_val:
                source = "env"
                key_preview = ""
            elif configured:
                source = "config"
                key_preview = ""
            else:
                source = "none"
                key_preview = ""
        elif prov == "codex":
            configured = _is_codex_configured(loaded)
            source = "config" if configured else "none"
            key_preview = ""
        else:
            if env_key:
                configured = True
                source = "env"
                key_preview = masked_key(env_key)
            elif saved_key:
                configured = True
                source = "config"
                key_preview = masked_key(saved_key)
            else:
                configured = False
                source = "none"
                key_preview = ""

        aliases = [alias for alias, target in PROVIDER_ALIASES.items() if target == prov]
        providers_view[prov] = {
            "label": PROVIDER_LABELS[prov],
            "aliases": aliases,
            "configured": configured,
            "source": source,
            "masked_key": key_preview,
            "env_var": env_var,
            "model": loaded["models"].get(prov) or DEFAULT_MODELS[prov],
            "base_url": _sanitize_url(get_base_url(prov, cfg=loaded)),
        }

    auditor_p, auditor_m = resolve_role_route("auditor", cfg=loaded)
    skeptic_p, skeptic_m = resolve_role_route("skeptic", cfg=loaded)
    prover_p, prover_m = resolve_role_route("prover", cfg=loaded)

    default_provider = loaded.get("default_provider")
    default_model = (
        (loaded["models"].get(default_provider) or DEFAULT_MODELS.get(default_provider))
        if default_provider
        else None
    )

    return {
        "config_path": str(path),
        "exists": path.is_file(),
        "default_provider": default_provider,
        "has_configured_llm": has_configured_llm(loaded),
        "providers": providers_view,
        "roles": {
            "default": {"provider": default_provider, "model": default_model},
            "auditor": {"provider": auditor_p, "model": auditor_m},
            "skeptic": {"provider": skeptic_p, "model": skeptic_m},
            "prover": {"provider": prover_p, "model": prover_m},
        },
        "env_overrides": env_overrides,
    }


def _find_codex_binary() -> Optional[str]:
    bundled = Path("/Applications/ChatGPT.app/Contents/Resources/codex-cli/bin/codex")
    return shutil.which("codex") or (str(bundled) if os.access(bundled, os.X_OK) else None)


def doctor_report(cfg: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    """Return a safe diagnostic report covering providers, routes, Lean 4, and git."""
    loaded = _normalize_config_dict(cfg) if cfg is not None else load_config()
    view = public_config_view(loaded)
    path = config_path()

    perms_str: Optional[str] = None
    perms_secure: Optional[bool] = None
    dir_perms_str: Optional[str] = None
    if path.is_file() and not path.is_symlink():
        mode = stat.S_IMODE(os.lstat(path).st_mode)
        perms_str = oct(mode)
        file_secure = (mode & 0o077) == 0
        dir_secure = True
        if not path.parent.is_symlink() and path.parent.is_dir():
            dir_mode = stat.S_IMODE(os.lstat(path.parent).st_mode)
            dir_perms_str = oct(dir_mode)
            if path.parent.name == "leancat":
                dir_secure = (dir_mode & 0o077) == 0
        perms_secure = file_secure and dir_secure

    lean_info: Dict[str, Any]
    try:
        from leancat.verify import find_lean_command

        cmd, toolchain = find_lean_command()
        lean_info = {
            "available": True,
            "toolchain": toolchain,
            "command": cmd[0] if cmd else "",
            "error": None,
        }
    except Exception as exc:
        lean_info = {
            "available": False,
            "toolchain": None,
            "command": None,
            "error": str(exc),
        }

    git_bin = shutil.which("git")
    git_version: Optional[str] = None
    if git_bin:
        try:
            proc = subprocess.run(
                [git_bin, "--version"],
                capture_output=True,
                text=True,
                timeout=5,
            )
            if proc.returncode == 0 and proc.stdout:
                git_version = proc.stdout.strip().splitlines()[0]
        except Exception:
            git_version = None

    git_info = {
        "available": bool(git_bin),
        "path": git_bin,
        "version": git_version,
    }

    codex_bin = _find_codex_binary()
    codex_info = {
        "available": bool(codex_bin),
        "path": codex_bin,
    }

    aeneas_info: Dict[str, Any]
    try:
        from leancat.aeneas import detect_aeneas_toolchain

        aeneas_info = detect_aeneas_toolchain()
    except Exception as exc:
        aeneas_info = {
            "charon": {"available": False, "version": None, "path": None},
            "aeneas": {"available": False, "version": None, "path": None},
            "cargo": {"available": False, "version": None, "path": None},
            "rustc": {"available": False, "version": None, "path": None},
            "lake": {"available": False, "version": None, "path": None},
            "ready_for_extraction": False,
            "error": scrub_secrets(str(exc)),
        }

    return {
        "ok": bool(lean_info["available"] and git_info["available"]),
        "llm_ready": bool(view["has_configured_llm"] or codex_info["available"]),
        "config_path": view["config_path"],
        "config_exists": view["exists"],
        "config_permissions": perms_str,
        "config_dir_permissions": dir_perms_str,
        "config_secure": perms_secure,
        "default_provider": view["default_provider"],
        "providers": view["providers"],
        "roles": view["roles"],
        "env_overrides": view["env_overrides"],
        "lean": lean_info,
        "git": git_info,
        "codex_cli": codex_info,
        "aeneas": aeneas_info,
    }
