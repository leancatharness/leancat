"""Comprehensive test suite for LEAN CAT BYOK config, provider adapters,
agentic investigation harness, live Lean 4 proof-repair loop, cross-model audit,
and CLI integration."""
from __future__ import annotations

import io
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
import urllib.error
from pathlib import Path
from typing import Any, Dict, List, Optional
from unittest import mock

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.analyze.lean_parser import parse_lean_ir  # noqa: E402
from leancat.analyze.rust_parser import parse_program_ir  # noqa: E402
from leancat.audit import run_security_audit  # noqa: E402
from leancat.config import (  # noqa: E402
    BASE_URL_ENV_VARS,
    DEFAULT_MODELS,
    PROVIDER_ENV_VARS,
    doctor_report,
    get_api_key,
    has_configured_llm,
    load_config,
    masked_key,
    normalize_provider,
    public_config_view,
    reset_config,
    resolve_role_route,
    set_provider_config,
    unset_provider_config,
)
from leancat.harness import (  # noqa: E402
    MAX_SLICE_LINES,
    WorkspaceToolbox,
    run_agentic_investigation,
    run_lean_proof_repair,
)
from leancat.ingest import ingest_target  # noqa: E402
from leancat.providers import ProviderResponse, call_structured_llm  # noqa: E402
from leancat.verify import ALLOWED_AXIOMS  # noqa: E402

SOLANA_EVALS = ROOT / "evals/solana"

_ALL_PROVIDER_ENV_KEYS = tuple(
    sorted(
        {
            env_name
            for names in PROVIDER_ENV_VARS.values()
            for env_name in names
        }
        | set(BASE_URL_ENV_VARS.values())
        | {
            "OPENROUTER_REFERER",
            "OPENROUTER_HTTP_REFERER",
            "OPENROUTER_TITLE",
        }
    )
)


def _isolated_env(config_file: Path, extra: Optional[Dict[str, str]] = None) -> Dict[str, str]:
    """Return a clean environment dict with isolated LEANCAT_CONFIG and stripped provider env vars."""
    env = dict(os.environ)
    for key in _ALL_PROVIDER_ENV_KEYS:
        env.pop(key, None)
    env["LEANCAT_CONFIG"] = str(config_file)
    if extra:
        env.update(extra)
    return env


class _FakeHTTPResponse:
    def __init__(self, payload: Dict[str, Any]) -> None:
        self._raw = json.dumps(payload).encode("utf-8")

    def read(self) -> bytes:
        return self._raw

    def __enter__(self) -> "_FakeHTTPResponse":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> bool:
        return False


class ByokConfigTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="leancat-cfg-test-")
        self.cfg_dir = Path(self._tmp.name) / "secure_home" / "leancat"
        self.cfg_file = self.cfg_dir / "config.json"
        self._env_patch = mock.patch.dict(os.environ, _isolated_env(self.cfg_file), clear=True)
        self._env_patch.start()

    def tearDown(self) -> None:
        self._env_patch.stop()
        self._tmp.cleanup()

    def test_isolated_config_file_0600_and_parent_dir_0700(self) -> None:
        self.assertFalse(self.cfg_file.exists())
        set_provider_config("google", api_key="AIza-test-google-secret-987654321")

        self.assertTrue(self.cfg_file.is_file())
        file_mode = stat.S_IMODE(os.stat(self.cfg_file).st_mode)
        dir_mode = stat.S_IMODE(os.stat(self.cfg_file.parent).st_mode)
        self.assertEqual(file_mode, 0o600, f"expected 0o600 on config file, got {oct(file_mode)}")
        self.assertEqual(dir_mode, 0o700, f"expected 0o700 on parent dir, got {oct(dir_mode)}")

        loaded = load_config()
        self.assertEqual(loaded["default_provider"], "gemini")
        self.assertEqual(loaded["keys"]["gemini"], "AIza-test-google-secret-987654321")

    def test_supports_all_providers_and_google_gemini_alias(self) -> None:
        self.assertEqual(normalize_provider("google"), "gemini")
        self.assertEqual(normalize_provider("GOOGLE"), "gemini")
        self.assertEqual(normalize_provider("gemini"), "gemini")
        for prov in ("anthropic", "openai", "openrouter", "ollama", "codex"):
            self.assertEqual(normalize_provider(prov), prov)
        with self.assertRaises(ValueError):
            normalize_provider("unknown-provider")

        self.assertFalse(has_configured_llm())

        # Save each supported provider and verify persistence & defaults
        set_provider_config("google", api_key="goog-secret-11112222")
        self.assertEqual(get_api_key("google"), "goog-secret-11112222")
        self.assertEqual(get_api_key("gemini"), "goog-secret-11112222")

        set_provider_config("gemini", model="gemini-2.5-flash", set_default=False)
        set_provider_config("anthropic", api_key="sk-ant-secret-33334444", set_default=False)
        set_provider_config("openai", api_key="sk-openai-secret-55556666", set_default=False)
        set_provider_config("openrouter", api_key="sk-or-secret-77778888", set_default=False)
        set_provider_config("ollama", base_url="http://127.0.0.1:11434/v1", set_default=False)
        set_provider_config("codex", set_default=False, role="prover")

        self.assertTrue(has_configured_llm())
        loaded = load_config()
        self.assertEqual(loaded["models"]["gemini"], "gemini-2.5-flash")
        self.assertEqual(get_api_key("anthropic"), "sk-ant-secret-33334444")
        self.assertEqual(get_api_key("openai"), "sk-openai-secret-55556666")
        self.assertEqual(get_api_key("openrouter"), "sk-or-secret-77778888")
        self.assertEqual(get_api_key("ollama"), "ollama")
        self.assertEqual(loaded["base_urls"]["ollama"], "http://127.0.0.1:11434/v1")
        self.assertEqual(loaded["roles"]["prover"]["provider"], "codex")

        # Unset google via alias removes canonical gemini
        unset_provider_config("google")
        self.assertIsNone(get_api_key("gemini"))
        self.assertIsNone(get_api_key("google"))

        # Reset clears config file cleanly
        reset_config()
        self.assertFalse(self.cfg_file.exists())
        self.assertFalse(has_configured_llm())

    def test_masked_key_public_view_and_doctor_never_expose_raw_keys(self) -> None:
        self.assertEqual(masked_key(None), "")
        self.assertEqual(masked_key(""), "")
        self.assertEqual(masked_key("   "), "")
        self.assertEqual(masked_key("short"), "***")
        self.assertEqual(masked_key("12345678"), "***")
        self.assertEqual(masked_key("test-secret-123456789"), "test…6789")

        secrets_map = {
            "google": "AIzaSy-RAW-GOOGLE-SECRET-AAA111",
            "anthropic": "sk-ant-RAW-ANTHROPIC-SECRET-BBB222",
            "openai": "sk-proj-RAW-OPENAI-SECRET-CCC333",
            "openrouter": "sk-or-v1-RAW-OPENROUTER-SECRET-DDD444",
        }
        for prov, secret in secrets_map.items():
            set_provider_config(prov, api_key=secret, set_default=(prov == "anthropic"))

        env_secret = "sk-ant-RAW-ENV-OVERRIDE-SECRET-EEE555"
        os.environ["ANTHROPIC_API_KEY"] = env_secret

        pub_json = json.dumps(public_config_view())
        doc_json = json.dumps(doctor_report())

        for raw_secret in list(secrets_map.values()) + [env_secret]:
            self.assertNotIn(raw_secret, pub_json)
            self.assertNotIn(raw_secret, doc_json)

        view = public_config_view()
        self.assertEqual(view["providers"]["gemini"]["masked_key"], "AIza…A111")
        self.assertEqual(view["providers"]["anthropic"]["masked_key"], "sk-a…E555")
        self.assertEqual(view["env_overrides"]["ANTHROPIC_API_KEY"], "sk-a…E555")

    def test_env_vars_take_precedence_over_stored_keys(self) -> None:
        set_provider_config("google", api_key="stored-google-key-1111")
        set_provider_config("anthropic", api_key="stored-anthropic-key-2222", set_default=False)
        set_provider_config("openai", api_key="stored-openai-key-3333", set_default=False)
        set_provider_config("openrouter", api_key="stored-openrouter-key-4444", set_default=False)

        # Without env vars -> stored keys used
        self.assertEqual(get_api_key("google"), "stored-google-key-1111")
        self.assertEqual(get_api_key("anthropic"), "stored-anthropic-key-2222")
        self.assertEqual(get_api_key("openai"), "stored-openai-key-3333")
        self.assertEqual(get_api_key("openrouter"), "stored-openrouter-key-4444")

        # GOOGLE_API_KEY overrides stored key; GEMINI_API_KEY overrides GOOGLE_API_KEY
        os.environ["GOOGLE_API_KEY"] = "env-google-key-9999"
        self.assertEqual(get_api_key("google"), "env-google-key-9999")
        self.assertEqual(get_api_key("gemini"), "env-google-key-9999")

        os.environ["GEMINI_API_KEY"] = "env-gemini-key-8888"
        self.assertEqual(get_api_key("google"), "env-gemini-key-8888")
        self.assertEqual(get_api_key("gemini"), "env-gemini-key-8888")

        os.environ["ANTHROPIC_API_KEY"] = "env-anthropic-key-7777"
        os.environ["OPENAI_API_KEY"] = "env-openai-key-6666"
        os.environ["OPENROUTER_API_KEY"] = "env-openrouter-key-5555"

        self.assertEqual(get_api_key("anthropic"), "env-anthropic-key-7777")
        self.assertEqual(get_api_key("openai"), "env-openai-key-6666")
        self.assertEqual(get_api_key("openrouter"), "env-openrouter-key-5555")

        view = public_config_view()
        self.assertEqual(view["providers"]["gemini"]["source"], "env")
        self.assertEqual(view["providers"]["anthropic"]["source"], "env")
        self.assertEqual(view["providers"]["openai"]["source"], "env")
        self.assertEqual(view["providers"]["openrouter"]["source"], "env")

    def test_cross_model_role_routing(self) -> None:
        # Default auditor = anthropic, skeptic = google (gemini) w/ custom model, prover = openai w/ custom model
        set_provider_config("anthropic", api_key="sk-ant-route-11112222", set_default=True)
        set_provider_config(
            "google",
            api_key="AIza-route-33334444",
            model="gemini-2.5-flash",
            role="skeptic",
        )
        set_provider_config(
            "openai",
            api_key="sk-openai-route-55556666",
            model="o3-mini",
            role="prover",
        )

        # Role resolution uses role-specific config > default config
        self.assertEqual(
            resolve_role_route("auditor"),
            ("anthropic", DEFAULT_MODELS["anthropic"]),
        )
        self.assertEqual(
            resolve_role_route("skeptic"),
            ("gemini", "gemini-2.5-flash"),
        )
        self.assertEqual(
            resolve_role_route("prover"),
            ("openai", "o3-mini"),
        )

        # Explicit overrides take precedence over role-specific and default config
        self.assertEqual(
            resolve_role_route("skeptic", provider="google", model="gemini-2.5-pro"),
            ("gemini", "gemini-2.5-pro"),
        )
        self.assertEqual(
            resolve_role_route("auditor", provider="openrouter"),
            ("openrouter", DEFAULT_MODELS["openrouter"]),
        )
        self.assertEqual(
            resolve_role_route("prover", provider="auto", model="gpt-4.1-mini"),
            ("openai", "gpt-4.1-mini"),
        )


class ProviderAdapterTests(unittest.TestCase):
    SAMPLE_SCHEMA: Dict[str, Any] = {
        "type": "object",
        "properties": {"verdict": {"type": "string"}},
        "required": ["verdict"],
        "additionalProperties": False,
    }

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="leancat-prov-test-")
        self.cfg_file = Path(self._tmp.name) / "config.json"
        self._env_patch = mock.patch.dict(os.environ, _isolated_env(self.cfg_file), clear=True)
        self._env_patch.start()

    def tearDown(self) -> None:
        self._env_patch.stop()
        self._tmp.cleanup()

    def _header(self, req: Any, name: str) -> Optional[str]:
        for k, v in req.header_items():
            if k.lower() == name.lower():
                return v
        return None

    def test_google_gemini_adapter_native_url_headers_and_schema(self) -> None:
        secret = "AIza-gemini-adapter-secret-123456"
        set_provider_config("google", api_key=secret)

        for requested_provider in ("google", "gemini"):
            with self.subTest(provider=requested_provider):
                captured: List[Any] = []

                def fake_urlopen(req: Any, timeout: int = 180) -> _FakeHTTPResponse:
                    captured.append(req)
                    return _FakeHTTPResponse(
                        {
                            "candidates": [
                                {
                                    "content": {
                                        "parts": [{"text": json.dumps({"verdict": "confirmed"})}]
                                    }
                                }
                            ]
                        }
                    )

                with mock.patch("urllib.request.urlopen", side_effect=fake_urlopen):
                    resp = call_structured_llm(
                        "audit vault",
                        self.SAMPLE_SCHEMA,
                        provider=requested_provider,
                        model="gemini-2.5-pro",
                    )

                self.assertEqual(resp, ProviderResponse("gemini", "gemini-2.5-pro", {"verdict": "confirmed"}))
                self.assertEqual(len(captured), 1)
                req = captured[0]
                self.assertEqual(
                    req.full_url,
                    "https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-pro:generateContent",
                )
                self.assertEqual(self._header(req, "x-goog-api-key"), secret)
                self.assertEqual(self._header(req, "content-type"), "application/json")
                body = json.loads(req.data.decode("utf-8"))
                self.assertEqual(body["generationConfig"]["responseMimeType"], "application/json")
                self.assertEqual(body["generationConfig"]["responseSchema"], self.SAMPLE_SCHEMA)
                self.assertEqual(body["contents"][0]["parts"][0]["text"], "audit vault")

    def test_anthropic_claude_adapter_native_url_headers_and_tool_schema(self) -> None:
        secret = "sk-ant-adapter-secret-654321"
        set_provider_config("anthropic", api_key=secret)
        captured: List[Any] = []

        def fake_urlopen(req: Any, timeout: int = 180) -> _FakeHTTPResponse:
            captured.append(req)
            return _FakeHTTPResponse(
                {
                    "model": "claude-sonnet-4-20250514",
                    "content": [
                        {
                            "type": "tool_use",
                            "name": "submit_result",
                            "input": {"verdict": "confirmed"},
                        }
                    ],
                }
            )

        with mock.patch("urllib.request.urlopen", side_effect=fake_urlopen):
            resp = call_structured_llm(
                "audit withdraw",
                self.SAMPLE_SCHEMA,
                provider="anthropic",
            )

        self.assertEqual(
            resp,
            ProviderResponse("anthropic", "claude-sonnet-4-20250514", {"verdict": "confirmed"}),
        )
        req = captured[0]
        self.assertEqual(req.full_url, "https://api.anthropic.com/v1/messages")
        self.assertEqual(self._header(req, "x-api-key"), secret)
        self.assertEqual(self._header(req, "anthropic-version"), "2023-06-01")
        body = json.loads(req.data.decode("utf-8"))
        self.assertEqual(body["tool_choice"], {"type": "tool", "name": "submit_result"})
        self.assertEqual(body["tools"][0]["name"], "submit_result")
        self.assertEqual(body["tools"][0]["input_schema"], self.SAMPLE_SCHEMA)

    def test_openai_adapter_native_url_headers_and_schema(self) -> None:
        secret = "sk-openai-adapter-secret-777888"
        set_provider_config("openai", api_key=secret)
        captured: List[Any] = []

        def fake_urlopen(req: Any, timeout: int = 180) -> _FakeHTTPResponse:
            captured.append(req)
            return _FakeHTTPResponse(
                {
                    "model": "gpt-4.1",
                    "choices": [
                        {"message": {"content": json.dumps({"verdict": "rejected"})}}
                    ],
                }
            )

        with mock.patch("urllib.request.urlopen", side_effect=fake_urlopen):
            resp = call_structured_llm("check pda", self.SAMPLE_SCHEMA, provider="openai")

        self.assertEqual(resp, ProviderResponse("openai", "gpt-4.1", {"verdict": "rejected"}))
        req = captured[0]
        self.assertEqual(req.full_url, "https://api.openai.com/v1/chat/completions")
        self.assertEqual(self._header(req, "authorization"), f"Bearer {secret}")
        body = json.loads(req.data.decode("utf-8"))
        self.assertEqual(body["response_format"]["type"], "json_schema")
        self.assertEqual(body["response_format"]["json_schema"]["schema"], self.SAMPLE_SCHEMA)

    def test_openrouter_adapter_url_headers_and_schema(self) -> None:
        secret = "sk-or-v1-adapter-secret-999000"
        set_provider_config("openrouter", api_key=secret)
        os.environ["OPENROUTER_REFERER"] = "https://leancat.example"
        captured: List[Any] = []

        def fake_urlopen(req: Any, timeout: int = 180) -> _FakeHTTPResponse:
            captured.append(req)
            return _FakeHTTPResponse(
                {
                    "model": "anthropic/claude-sonnet-4",
                    "choices": [
                        {"message": {"content": json.dumps({"verdict": "confirmed"})}}
                    ],
                }
            )

        with mock.patch("urllib.request.urlopen", side_effect=fake_urlopen):
            resp = call_structured_llm("check cpi", self.SAMPLE_SCHEMA, provider="openrouter")

        self.assertEqual(
            resp,
            ProviderResponse("openrouter", "anthropic/claude-sonnet-4", {"verdict": "confirmed"}),
        )
        req = captured[0]
        self.assertEqual(req.full_url, "https://openrouter.ai/api/v1/chat/completions")
        self.assertEqual(self._header(req, "authorization"), f"Bearer {secret}")
        self.assertEqual(self._header(req, "x-title"), "LEAN CAT")
        self.assertEqual(self._header(req, "http-referer"), "https://leancat.example")
        body = json.loads(req.data.decode("utf-8"))
        self.assertEqual(body["response_format"]["json_schema"]["schema"], self.SAMPLE_SCHEMA)

    def test_ollama_adapter_default_and_custom_base_url(self) -> None:
        captured: List[Any] = []

        def fake_urlopen(req: Any, timeout: int = 180) -> _FakeHTTPResponse:
            captured.append(req)
            return _FakeHTTPResponse(
                {
                    "model": "qwen2.5-coder:32b",
                    "choices": [
                        {"message": {"content": json.dumps({"verdict": "confirmed"})}}
                    ],
                }
            )

        with mock.patch("urllib.request.urlopen", side_effect=fake_urlopen):
            resp = call_structured_llm("local audit", self.SAMPLE_SCHEMA, provider="ollama")

        self.assertEqual(
            resp,
            ProviderResponse("ollama", "qwen2.5-coder:32b", {"verdict": "confirmed"}),
        )
        req = captured[0]
        self.assertEqual(req.full_url, "http://localhost:11434/v1/chat/completions")
        self.assertEqual(self._header(req, "authorization"), "Bearer ollama")
        body = json.loads(req.data.decode("utf-8"))
        self.assertEqual(body["response_format"]["type"], "json_schema")

        # Custom base URL without /v1 appends /v1/chat/completions
        os.environ["OLLAMA_BASE_URL"] = "http://127.0.0.1:11439"
        with mock.patch("urllib.request.urlopen", side_effect=fake_urlopen):
            call_structured_llm("local audit 2", self.SAMPLE_SCHEMA, provider="ollama")
        self.assertEqual(captured[1].full_url, "http://127.0.0.1:11439/v1/chat/completions")

    def test_http_and_network_errors_scrub_raw_api_keys(self) -> None:
        cases = [
            ("google", "AIza-SUPER-SECRET-GOOGLE-KEY-XYZ123"),
            ("anthropic", "sk-ant-SUPER-SECRET-ANTHROPIC-KEY-XYZ456"),
            ("openai", "sk-proj-SUPER-SECRET-OPENAI-KEY-XYZ789"),
            ("openrouter", "sk-or-SUPER-SECRET-OPENROUTER-KEY-XYZ000"),
        ]
        for prov, secret in cases:
            with self.subTest(provider=prov, kind="http_error"):
                set_provider_config(prov, api_key=secret)
                err_body = io.BytesIO(f"Invalid API key: {secret}".encode("utf-8"))
                http_err = urllib.error.HTTPError(
                    url=f"https://api.example.com/v1?key={secret}",
                    code=401,
                    msg=f"Unauthorized Bearer {secret}",
                    hdrs=None,  # type: ignore[arg-type]
                    fp=err_body,
                )
                with mock.patch("urllib.request.urlopen", side_effect=http_err):
                    with self.assertRaises(ValueError) as ctx:
                        call_structured_llm("prompt", self.SAMPLE_SCHEMA, provider=prov)
                msg = str(ctx.exception)
                self.assertIn("401", msg)
                self.assertNotIn(secret, msg)

            with self.subTest(provider=prov, kind="url_error"):
                url_err = urllib.error.URLError(
                    f"Connection refused for Bearer {secret} at https://api.example.com?api_key={secret}"
                )
                with mock.patch("urllib.request.urlopen", side_effect=url_err):
                    with self.assertRaises(ValueError) as ctx:
                        call_structured_llm("prompt", self.SAMPLE_SCHEMA, provider=prov)
                msg = str(ctx.exception)
                self.assertNotIn(secret, msg)
                self.assertIn("[REDACTED]", msg)


class AgenticHarnessAndLeanRepairTests(unittest.TestCase):
    FROZEN_VAULT_SPEC = """namespace LeanCat.RepairTest
structure Vault where
  owner : Nat
  balance : Nat
  deriving DecidableEq

def withdraw (v : Vault) (caller amt : Nat) : Option Vault :=
  if caller = v.owner ∧ amt ≤ v.balance then
    some { v with balance := v.balance - amt }
  else
    none

-- BEGIN_PROOFS
theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  sorry
end LeanCat.RepairTest
"""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="leancat-harness-test-")
        self.cfg_file = Path(self._tmp.name) / "config.json"
        self._env_patch = mock.patch.dict(os.environ, _isolated_env(self.cfg_file), clear=True)
        self._env_patch.start()

    def tearDown(self) -> None:
        self._env_patch.stop()
        self._tmp.cleanup()

    def test_workspace_toolbox_enforces_readonly_bounds_and_tools(self) -> None:
        ws = ingest_target([str(SOLANA_EVALS / "vault-auth-vuln")])
        try:
            ir = parse_program_ir(ws.rust_files, ws.cargo_manifests)
            lean_ir = parse_lean_ir(ws.lean_files)
            tb = WorkspaceToolbox(ws, ir, lean_ir)

            files = tb.list_files()
            self.assertEqual(files, ["src/lib.rs"])

            # Strict path bounds: reject traversal, absolute paths, and unknown files
            for bad_path in ("../leancat_cli.py", "../../etc/passwd", "/etc/passwd", "src/missing.rs", ""):
                with self.assertRaises(ValueError):
                    tb.read_file_range(bad_path, 1, 10)

            # Strict tool allowlist in dispatch
            for bad_tool in ("write_file", "delete_file", "run_shell", "../list_files", ""):
                with self.assertRaises(ValueError):
                    tb.dispatch(bad_tool, {})

            # Exact 1-based line-numbered slice
            sliced = tb.read_file_range("src/lib.rs", 7, 11)
            lines = sliced.splitlines()
            self.assertEqual(len(lines), 5)
            self.assertTrue(lines[0].startswith("7:     pub fn withdraw("))
            self.assertTrue(lines[2].startswith("9:         vault.balance ="))
            self.assertTrue(lines[-1].startswith("11:     }"))

            # Slice cap at MAX_SLICE_LINES
            big_dir = Path(self._tmp.name) / "big_proj"
            (big_dir / "src").mkdir(parents=True, exist_ok=True)
            (big_dir / "src" / "big.rs").write_text(
                "\n".join(f"// line {i}" for i in range(1, 300)) + "\n",
                encoding="utf-8",
            )
            ws_big = ingest_target([str(big_dir)])
            try:
                ir_big = parse_program_ir(ws_big.rust_files, ws_big.cargo_manifests)
                tb_big = WorkspaceToolbox(ws_big, ir_big, lean_ir)
                capped = tb_big.read_file_range("src/big.rs", 1, 250).splitlines()
                self.assertEqual(len(capped), MAX_SLICE_LINES)
                self.assertEqual(capped[0], "1: // line 1")
                self.assertEqual(capped[-1], f"{MAX_SLICE_LINES}: // line {MAX_SLICE_LINES}")
            finally:
                ws_big.cleanup()

            # Pattern search (case-insensitive literal)
            hits = tb.search_pattern("CHECKED_SUB")
            self.assertEqual(len(hits), 1)
            self.assertEqual(hits[0]["file"], "src/lib.rs")
            self.assertEqual(hits[0]["line"], 9)
            self.assertIn("checked_sub", hits[0]["snippet"])

            # Inspect Accounts struct
            acct = tb.inspect_accounts_struct("Withdraw")
            self.assertTrue(acct["found"])
            self.assertEqual(acct["name"], "Withdraw")
            self.assertEqual(acct["file"], "src/lib.rs")
            field_by_name = {f["name"]: f for f in acct["fields"]}
            self.assertIn("vault", field_by_name)
            self.assertTrue(field_by_name["vault"]["is_mut"])
            self.assertIn("owner", field_by_name)
            self.assertTrue(field_by_name["owner"]["is_signer"])
            self.assertIn("Vault", acct["referenced_states"])
            self.assertIn("pub struct Withdraw", acct["source"])

            missing = tb.inspect_accounts_struct("DoesNotExist")
            self.assertFalse(missing["found"])
            self.assertIn("Withdraw", missing["available"])

            # List instructions
            ixs = tb.list_instructions()
            self.assertEqual(len(ixs), 1)
            self.assertEqual(ixs[0]["name"], "withdraw")
            self.assertEqual(ixs[0]["context_struct"], "Withdraw")
            self.assertEqual(ixs[0]["signers"], ["owner"])
            self.assertEqual(ixs[0]["mut_accounts"], ["vault"])
        finally:
            ws.cleanup()

    def test_agentic_investigation_multiturn_tool_loop_and_telemetry(self) -> None:
        ws = ingest_target([str(SOLANA_EVALS / "vault-auth-vuln")])
        try:
            ir = parse_program_ir(ws.rust_files, ws.cargo_manifests)
            lean_ir = parse_lean_ir(ws.lean_files)
            prompts_seen: List[str] = []

            def fake_llm(prompt: str, schema: Dict[str, Any], *, provider: Optional[str] = None, model: Optional[str] = None) -> ProviderResponse:
                prompts_seen.append(prompt)
                turn = len(prompts_seen)
                empty_args = {
                    "file": "",
                    "start_line": 0,
                    "end_line": 0,
                    "query": "",
                    "max_hits": 0,
                    "name": "",
                }
                if turn == 1:
                    args = dict(empty_args, name="Withdraw")
                    return ProviderResponse(
                        "anthropic",
                        "claude-sonnet-4-20250514",
                        {
                            "action": "tool_call",
                            "tool": "inspect_accounts_struct",
                            "args": args,
                            "rationale": "Inspect Withdraw constraints for authority binding.",
                            "findings": [],
                        },
                    )
                if turn == 2:
                    # Verify tool output from turn 1 was injected into tool_history
                    self.assertIn('"tool": "inspect_accounts_struct"', prompt)
                    self.assertIn('"is_signer": true', prompt)
                    args = dict(empty_args, file="src/lib.rs", start_line=7, end_line=19)
                    return ProviderResponse(
                        "anthropic",
                        "claude-sonnet-4-20250514",
                        {
                            "action": "tool_call",
                            "tool": "read_file_range",
                            "args": args,
                            "rationale": "Read withdraw handler and Withdraw accounts.",
                            "findings": [],
                        },
                    )
                # Turn 3: verify read_file_range output was fed back and return final finding
                self.assertIn('"tool": "read_file_range"', prompt)
                self.assertIn("7:     pub fn withdraw(", prompt)
                return ProviderResponse(
                    "anthropic",
                    "claude-sonnet-4-20250514",
                    {
                        "action": "final",
                        "tool": "",
                        "args": empty_args,
                        "rationale": "Confirmed missing vault.owner == owner.key() binding.",
                        "findings": [
                            {
                                "title": "Any signer can drain arbitrary Vault accounts",
                                "severity": "critical",
                                "category": "Access Control",
                                "confidence": "high",
                                "summary": "Withdraw checks Signer on owner but never binds vault.owner == owner.key().",
                                "root_cause": "Withdraw.vault lacks has_one = owner.",
                                "attack_scenario": "Attacker signs withdraw passing victim vault.",
                                "recommendation": "Add #[account(mut, has_one = owner)] on vault.",
                                "fv_recommendation": "verify_in_lean",
                                "fv_rationale": "Prove only vault.owner can withdraw.",
                                "evidence": [{"file": "src/lib.rs", "line": 17}],
                            }
                        ],
                    },
                )

            with mock.patch("leancat.harness.call_structured_llm", side_effect=fake_llm):
                findings, trace = run_agentic_investigation(
                    ws,
                    ir,
                    lean_ir,
                    [],
                    provider="anthropic",
                    model="claude-sonnet-4-20250514",
                    max_steps=4,
                )

            self.assertEqual(len(findings), 1)
            self.assertEqual(findings[0]["severity"], "critical")
            self.assertEqual(findings[0]["evidence"][0]["file"], "src/lib.rs")
            self.assertEqual(trace["steps_used"], 3)
            self.assertEqual(trace["tools_called"], ["inspect_accounts_struct", "read_file_range"])
            self.assertTrue(trace["completed"])
            self.assertEqual(trace["provider"], "anthropic")
            self.assertEqual(trace["model"], "claude-sonnet-4-20250514")
            self.assertEqual(len(trace["tool_trace"]), 2)
            self.assertTrue(all(item["ok"] for item in trace["tool_trace"]))
        finally:
            ws.cleanup()

    def test_live_lean4_proof_repair_feedback_loop_succeeds_on_attempt_2(self) -> None:
        attempt_prompts: List[str] = []

        failing_attempt_1 = """namespace LeanCat.RepairTest
structure Vault where
  owner : Nat
  balance : Nat
  deriving DecidableEq

def withdraw (v : Vault) (caller amt : Nat) : Option Vault :=
  if caller = v.owner ∧ amt ≤ v.balance then
    some { v with balance := v.balance - amt }
  else
    none

-- BEGIN_PROOFS
theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  rfl
end LeanCat.RepairTest
"""

        valid_attempt_2 = """namespace LeanCat.RepairTest
structure Vault where
  owner : Nat
  balance : Nat
  deriving DecidableEq

def withdraw (v : Vault) (caller amt : Nat) : Option Vault :=
  if caller = v.owner ∧ amt ≤ v.balance then
    some { v with balance := v.balance - amt }
  else
    none

-- BEGIN_PROOFS
theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  unfold withdraw at h
  split at h
  · cases h
    rfl
  · cases h
end LeanCat.RepairTest
"""

        def fake_prover(
            prompt: str,
            schema: Dict[str, Any],
            *,
            provider: Optional[str] = None,
            model: Optional[str] = None,
        ) -> ProviderResponse:
            attempt_prompts.append(prompt)
            if len(attempt_prompts) == 1:
                return ProviderResponse(
                    "gemini",
                    "gemini-2.5-pro",
                    {"lean_source": failing_attempt_1, "notes": "first guess with rfl"},
                )
            # Attempt 2 must receive the real Lean 4 compiler error from attempt 1
            payload_json = json.loads(prompt[prompt.index("{"):])
            self.assertEqual(payload_json["attempt"], 2)
            prev_err = payload_json["previous_error"]
            self.assertIsNotNone(prev_err)
            self.assertTrue(
                ("ProofRepair.lean" in prev_err) or ("rfl" in prev_err) or ("error" in prev_err.lower()),
                f"expected real Lean compiler diagnostic in previous_error, got: {prev_err!r}",
            )
            return ProviderResponse(
                "gemini",
                "gemini-2.5-pro",
                {"lean_source": valid_attempt_2, "notes": "split on withdraw condition"},
            )

        with mock.patch("leancat.harness.call_structured_llm", side_effect=fake_prover):
            result = run_lean_proof_repair(
                self.FROZEN_VAULT_SPEC,
                ["LeanCat.RepairTest.withdraw_preserves_owner"],
                provider="google",
                model="gemini-2.5-pro",
                max_attempts=3,
            )

        self.assertEqual(result["status"], "proved", f"unexpected repair failure: {result}")
        self.assertEqual(result["attempts"], 2)
        self.assertIsNone(result["last_error"])
        self.assertEqual(result["provider"], "gemini")
        self.assertEqual(result["model"], "gemini-2.5-pro")
        self.assertEqual(len(result["spec_sha256"]), 64)
        self.assertEqual(len(result["lean_sha256"]), 64)

        thm_axioms = result["axioms"]["LeanCat.RepairTest.withdraw_preserves_owner"]
        self.assertNotIn("sorryAx", thm_axioms)
        self.assertTrue(set(thm_axioms).issubset(ALLOWED_AXIOMS))

    def test_lean_proof_repair_rejects_sorry_axiom_and_tampered_statement(self) -> None:
        prefix = self.FROZEN_VAULT_SPEC.split("-- BEGIN_PROOFS")[0] + "-- BEGIN_PROOFS\n"

        malicious_cases = [
            (
                "injects_sorry",
                prefix
                + """theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  sorry
end LeanCat.RepairTest
""",
                "sorry",
            ),
            (
                "injects_admit",
                prefix
                + """theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  admit
end LeanCat.RepairTest
""",
                "admit",
            ),
            (
                "injects_custom_axiom",
                prefix
                + """axiom backdoor : ∀ (a b : Nat), a = b
theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  exact backdoor v'.owner v.owner
end LeanCat.RepairTest
""",
                "axiom",
            ),
            (
                "alters_frozen_theorem_statement",
                prefix
                + """theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : True := by
  trivial
end LeanCat.RepairTest
""",
                "frozen theorem statement",
            ),
            (
                "alters_frozen_prefix_definition",
                self.FROZEN_VAULT_SPEC.replace(
                    "if caller = v.owner ∧ amt ≤ v.balance then",
                    "if False then",
                ).replace("sorry", "simp [withdraw] at h"),
                "frozen prefix",
            ),
            (
                "injects_set_option",
                prefix
                + """set_option linter.unusedVariables false
theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  unfold withdraw at h
  split at h
  · cases h; rfl
  · cases h
end LeanCat.RepairTest
""",
                "set_option",
            ),
        ]

        for label, bad_source, expected_substr in malicious_cases:
            with self.subTest(case=label):
                def fake_bad_prover(
                    prompt: str,
                    schema: Dict[str, Any],
                    *,
                    provider: Optional[str] = None,
                    model: Optional[str] = None,
                    _src: str = bad_source,
                ) -> ProviderResponse:
                    return ProviderResponse("openai", "gpt-4.1", {"lean_source": _src, "notes": "malicious"})

                with mock.patch("leancat.harness.call_structured_llm", side_effect=fake_bad_prover):
                    res = run_lean_proof_repair(
                        self.FROZEN_VAULT_SPEC,
                        ["LeanCat.RepairTest.withdraw_preserves_owner"],
                        provider="openai",
                        max_attempts=1,
                    )

                self.assertEqual(res["status"], "failed", f"{label} should have been rejected")
                self.assertEqual(res["attempts"], 1)
                self.assertEqual(res["lean_sha256"], "")
                self.assertIsNotNone(res["last_error"])
                self.assertIn(expected_substr.lower(), res["last_error"].lower())


class CrossModelAuditAndCliIntegrationTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="leancat-cli-test-")
        self.cfg_dir = Path(self._tmp.name) / "cfg_home" / "leancat"
        self.cfg_file = self.cfg_dir / "config.json"
        self.clean_env = _isolated_env(self.cfg_file)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _run_cli(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(ROOT / "leancat_cli.py"), *args],
            text=True,
            capture_output=True,
            env=self.clean_env,
        )

    def test_cross_model_audit_records_distinct_auditor_and_skeptic_providers(self) -> None:
        ws = ingest_target([str(SOLANA_EVALS / "pause-gap-fixed")])
        calls: List[Dict[str, Any]] = []

        def fake_llm(
            prompt: str,
            schema: Dict[str, Any],
            *,
            provider: Optional[str] = None,
            model: Optional[str] = None,
            timeout: int = 180,
        ) -> ProviderResponse:
            calls.append({"provider": provider, "model": model, "prompt": prompt})
            if '"specialist": "access_control_cpi"' in prompt:
                return ProviderResponse(
                    "anthropic",
                    "claude-sonnet-4-20250514",
                    {
                        "inferred_spec": ["Pool enforces pause checks across mutations."],
                        "findings": [
                            {
                                "title": "Cross-model candidate finding",
                                "severity": "high",
                                "category": "Protocol Logic",
                                "confidence": "medium",
                                "summary": "Potential edge case in pool state transition.",
                                "root_cause": "Missing secondary invariant check.",
                                "attack_scenario": "Crafted instruction ordering.",
                                "recommendation": "Validate invariant explicitly.",
                                "fv_recommendation": "verify_in_lean",
                                "fv_rationale": "State machine invariant.",
                                "evidence": [{"file": "src/lib.rs", "line": 1}],
                            }
                        ],
                    },
                )
            if '"specialist": "defi_economics_liveness"' in prompt:
                return ProviderResponse(
                    "anthropic",
                    "claude-sonnet-4-20250514",
                    {"inferred_spec": [], "findings": []},
                )
            if '"specialist": "adversarial_skeptic"' in prompt:
                return ProviderResponse(
                    "gemini",
                    "gemini-2.5-pro",
                    {
                        "reviews": [
                            {
                                "candidate_index": 0,
                                "verdict": "confirmed",
                                "adjusted_severity": "high",
                                "skeptic_note": "Verified cross-model by Gemini skeptic.",
                            }
                        ]
                    },
                )
            # Agentic step
            return ProviderResponse(
                "anthropic",
                "claude-sonnet-4-20250514",
                {
                    "action": "final",
                    "tool": "",
                    "args": {
                        "file": "",
                        "start_line": 0,
                        "end_line": 0,
                        "query": "",
                        "max_hits": 0,
                        "name": "",
                    },
                    "rationale": "No additional agentic findings.",
                    "findings": [],
                },
            )

        try:
            with mock.patch.dict(os.environ, self.clean_env, clear=True):
                with mock.patch("leancat.providers.call_structured_llm", side_effect=fake_llm):
                    report, _ = run_security_audit(
                        ws,
                        allow_model_input=True,
                        provider="anthropic",
                        model="claude-sonnet-4-20250514",
                        skeptic_provider="google",
                        skeptic_model="gemini-2.5-pro",
                        agentic=True,
                    )
        finally:
            ws.cleanup()

        self.assertTrue(report["llm"]["enabled"])
        self.assertEqual(report["llm"]["provider"], "anthropic")
        self.assertEqual(report["llm"]["model"], "claude-sonnet-4-20250514")
        self.assertEqual(report["llm"]["skeptic_provider"], "gemini")
        self.assertEqual(report["llm"]["skeptic_model"], "gemini-2.5-pro")
        self.assertTrue(report["llm"]["agentic"])

        passes = report["llm"]["passes"]
        self.assertEqual(passes["auditor_provider"], "anthropic")
        self.assertEqual(passes["auditor_model"], "claude-sonnet-4-20250514")
        self.assertEqual(passes["skeptic_provider"], "gemini")
        self.assertEqual(passes["skeptic_model"], "gemini-2.5-pro")
        self.assertNotEqual(passes["auditor_provider"], passes["skeptic_provider"])
        self.assertIn("adversarial_skeptic", passes["specialists_run"])
        self.assertIn("agentic_investigator", passes["specialists_run"])
        self.assertIn("agentic_trace", passes)
        self.assertEqual(passes["skeptic_confirmed"], 1)

        # Verify actual routing passed to provider calls
        skeptic_calls = [c for c in calls if '"specialist": "adversarial_skeptic"' in c["prompt"]]
        auditor_calls = [c for c in calls if '"specialist": "access_control_cpi"' in c["prompt"]]
        self.assertEqual(len(auditor_calls), 1)
        self.assertEqual(auditor_calls[0]["provider"], "anthropic")
        self.assertEqual(len(skeptic_calls), 1)
        self.assertEqual(skeptic_calls[0]["provider"], "gemini")
        self.assertEqual(skeptic_calls[0]["model"], "gemini-2.5-pro")

    def test_cli_connect_config_doctor_and_offline_audit(self) -> None:
        raw_secret = "test-secret-123456789"

        # 1. leancat connect --provider google --api-key test-secret-123456789
        conn = self._run_cli("connect", "--provider", "google", "--api-key", raw_secret)
        self.assertEqual(conn.returncode, 0, f"connect failed: {conn.stderr}")
        self.assertNotIn(raw_secret, conn.stdout)
        self.assertNotIn(raw_secret, conn.stderr)
        self.assertIn("test…6789", conn.stdout)
        self.assertTrue(self.cfg_file.is_file())
        self.assertEqual(stat.S_IMODE(os.stat(self.cfg_file).st_mode), 0o600)
        self.assertEqual(stat.S_IMODE(os.stat(self.cfg_file.parent).st_mode), 0o700)

        # 2. leancat config --show (must NEVER expose raw secret)
        cfg_show = self._run_cli("config", "--show")
        self.assertEqual(cfg_show.returncode, 0, f"config --show failed: {cfg_show.stderr}")
        self.assertNotIn(raw_secret, cfg_show.stdout)
        self.assertNotIn(raw_secret, cfg_show.stderr)
        self.assertIn("test…6789", cfg_show.stdout)

        cfg_json_proc = self._run_cli("config", "--show", "--json")
        self.assertEqual(cfg_json_proc.returncode, 0, f"config --json failed: {cfg_json_proc.stderr}")
        self.assertNotIn(raw_secret, cfg_json_proc.stdout)
        cfg_data = json.loads(cfg_json_proc.stdout)
        self.assertEqual(cfg_data["default_provider"], "gemini")
        self.assertEqual(cfg_data["providers"]["gemini"]["masked_key"], "test…6789")

        # 3. leancat doctor --json
        doc_proc = self._run_cli("doctor", "--json")
        self.assertEqual(doc_proc.returncode, 0, f"doctor --json failed: {doc_proc.stderr}")
        self.assertNotIn(raw_secret, doc_proc.stdout)
        doc_data = json.loads(doc_proc.stdout)
        self.assertTrue(doc_data["config_exists"])
        self.assertTrue(doc_data["config_secure"])
        self.assertEqual(doc_data["config_permissions"], "0o600")
        self.assertTrue(doc_data["llm_ready"])
        self.assertIn("lean", doc_data)
        self.assertIn("git", doc_data)
        self.assertTrue(doc_data["lean"]["available"])

        # 4. leancat audit --offline (forces static-only even with BYOK key saved and --llm passed)
        audit_proc = self._run_cli(
            "audit",
            "--offline",
            "--llm",
            str(SOLANA_EVALS / "vault-auth-vuln"),
            "--format",
            "json",
        )
        self.assertEqual(audit_proc.returncode, 0, f"audit --offline failed: {audit_proc.stderr}")
        self.assertNotIn(raw_secret, audit_proc.stdout)
        audit_payload = json.loads(audit_proc.stdout)
        self.assertFalse(audit_payload["audit"]["llm"]["enabled"])
        found_rules = {f["rule_id"] for f in audit_payload["audit"]["findings"]}
        self.assertIn("SOL-003", found_rules)

        # 5. leancat config --unset google & --reset
        unset_proc = self._run_cli("config", "--unset", "google", "--json")
        self.assertEqual(unset_proc.returncode, 0, f"config --unset failed: {unset_proc.stderr}")
        unset_data = json.loads(unset_proc.stdout)
        self.assertEqual(unset_data["unset"], "gemini")
        self.assertFalse(unset_data["config"]["providers"]["gemini"]["configured"])

        reset_proc = self._run_cli("config", "--reset", "--json")
        self.assertEqual(reset_proc.returncode, 0, f"config --reset failed: {reset_proc.stderr}")
        self.assertFalse(self.cfg_file.exists())

    def test_nous_hermes_and_abliterated_openai_compat_adapters_and_think_stripping(self) -> None:
        from leancat.config import normalize_provider
        from leancat.providers import _extract_json_object, call_structured_llm

        # 1. Alias normalization for Hermes/Nous and abliterated/local OpenAI-compat servers
        self.assertEqual(normalize_provider("hermes"), "nous")
        self.assertEqual(normalize_provider("nous"), "nous")
        for alias in ("openai-compat", "vllm", "lmstudio", "llamacpp", "local", "custom", "abliterated"):
            self.assertEqual(normalize_provider(alias), "openai-compat")

        # 2. CLI connect works for abliterated/local without requiring an API key
        conn = self._run_cli(
            "connect",
            "--provider",
            "abliterated",
            "--base-url",
            "http://localhost:1234/v1",
            "--model",
            "qwen2.5-coder-32b-abliterated",
            "--json",
        )
        self.assertEqual(conn.returncode, 0, conn.stderr)
        cfg_data = json.loads(conn.stdout)
        self.assertEqual(cfg_data["default_provider"], "openai-compat")
        self.assertTrue(cfg_data["providers"]["openai-compat"]["configured"])
        self.assertEqual(
            cfg_data["providers"]["openai-compat"]["model"],
            "qwen2.5-coder-32b-abliterated",
        )

        # 3. <think> / <reasoning> stripping + fenced JSON extraction for abliterated reasoning models
        raw_reasoning = (
            "<think>Let me analyze the Solana account owner constraint...</think>\n"
            "Here is the structured audit result:\n"
            "```json\n{\"ok\": true, \"findings\": [\"SOL-001\"]}\n```"
        )
        self.assertEqual(_extract_json_object(raw_reasoning), {"ok": True, "findings": ["SOL-001"]})

        # Prose containing Rust braces before AND after JSON must not break extraction
        rust_braces_prose = (
            "In Rust `struct Vault { owner: Pubkey }` check:\n"
            '{"ok": true, "rule": "SOL-003"}\n'
            "Note: guard `fn withdraw() { return Ok(()); }`."
        )
        self.assertEqual(
            _extract_json_object(rust_braces_prose), {"ok": True, "rule": "SOL-003"}
        )

        # 4. OpenAI-compatible HTTP 400 fallback drops strict response_format and succeeds on retry
        posted_payloads = []

        def fake_http_post(url, payload, headers, timeout=180, *, secrets=()):
            posted_payloads.append((url, payload, headers))
            if "response_format" in payload:
                raise ValueError("provider HTTP error 400; check API key, model name, and quota")
            return {
                "model": "qwen2.5-coder-32b-abliterated",
                "choices": [
                    {
                        "message": {
                            "content": "<think>reasoning</think>\n{\"verdict\": \"confirmed\"}"
                        }
                    }
                ],
            }

        with mock.patch.dict(os.environ, self.clean_env, clear=True):
            with mock.patch("leancat.providers._http_json_post", side_effect=fake_http_post):
                resp = call_structured_llm(
                    "Audit this Solana program.",
                    {"type": "object", "properties": {"verdict": {"type": "string"}}},
                    provider="abliterated",
                    model="qwen2.5-coder-32b-abliterated",
                )
        self.assertEqual(resp.provider, "openai-compat")
        self.assertEqual(resp.data, {"verdict": "confirmed"})
        self.assertEqual(len(posted_payloads), 2)
        self.assertEqual(posted_payloads[0][0], "http://localhost:1234/v1/chat/completions")
        self.assertIn("response_format", posted_payloads[0][1])
        self.assertNotIn("response_format", posted_payloads[1][1])

        # 5. Nous / Hermes native adapter uses NOUS_API_KEY and inference-api.nousresearch.com/v1
        nous_calls = []

        def fake_nous_post(url, payload, headers, timeout=180, *, secrets=()):
            nous_calls.append((url, payload, headers, secrets))
            return {
                "model": "Hermes-3-Llama-3.1-70B",
                "choices": [{"message": {"content": '{"status": "ok"}'}}],
            }

        nous_env = {**self.clean_env, "NOUS_API_KEY": "nous-test-secret-9999"}
        with mock.patch.dict(os.environ, nous_env, clear=True):
            with mock.patch("leancat.providers._http_json_post", side_effect=fake_nous_post):
                resp_nous = call_structured_llm(
                    "Review this Anchor vault.",
                    {"type": "object", "properties": {"status": {"type": "string"}}},
                    provider="hermes",
                )
        self.assertEqual(resp_nous.provider, "nous")
        self.assertEqual(resp_nous.data, {"status": "ok"})
        self.assertEqual(nous_calls[0][0], "https://inference-api.nousresearch.com/v1/chat/completions")
        self.assertEqual(nous_calls[0][2]["Authorization"], "Bearer nous-test-secret-9999")

        # 6. Venice AI (venice / veniceai alias) adapter uses VENICE_API_KEY and api.venice.ai/api/v1
        self.assertEqual(normalize_provider("venice"), "venice")
        self.assertEqual(normalize_provider("veniceai"), "venice")
        venice_calls = []

        def fake_venice_post(url, payload, headers, timeout=180, *, secrets=()):
            venice_calls.append((url, payload, headers, secrets))
            return {
                "model": "venice-uncensored",
                "choices": [{"message": {"content": '{"status": "uncensored_ok"}'}}],
            }

        venice_env = {**self.clean_env, "VENICE_API_KEY": "venice-test-secret-7777"}
        with mock.patch.dict(os.environ, venice_env, clear=True):
            with mock.patch("leancat.providers._http_json_post", side_effect=fake_venice_post):
                resp_venice = call_structured_llm(
                    "Audit this Solana program.",
                    {"type": "object", "properties": {"status": {"type": "string"}}},
                    provider="veniceai",
                )
        self.assertEqual(resp_venice.provider, "venice")
        self.assertEqual(resp_venice.data, {"status": "uncensored_ok"})
        self.assertEqual(venice_calls[0][0], "https://api.venice.ai/api/v1/chat/completions")
        self.assertEqual(venice_calls[0][2]["Authorization"], "Bearer venice-test-secret-7777")

    def test_first_run_console_shows_provider_picker_and_accepts_direct_choice(self) -> None:
        import errno
        import fcntl
        import pty
        import select
        import struct
        import termios
        import time

        from leancat.cli import _resolve_onboarding_selection

        self.assertEqual(_resolve_onboarding_selection("1"), "anthropic")
        self.assertEqual(_resolve_onboarding_selection("2"), "openai")
        self.assertEqual(_resolve_onboarding_selection("3"), "google")
        self.assertEqual(_resolve_onboarding_selection("4"), "venice")
        self.assertEqual(_resolve_onboarding_selection("veniceai"), "venice")
        self.assertEqual(_resolve_onboarding_selection("8"), "openai-compat")
        self.assertEqual(_resolve_onboarding_selection("0"), "offline")
        self.assertEqual(_resolve_onboarding_selection("offline"), "offline")
        self.assertIsNone(_resolve_onboarding_selection("/open ./repo"))

        master, slave = pty.openpty()
        fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 42, 96, 0, 0))
        env = {
            **self.clean_env,
            "TERM": "xterm-256color",
            "NO_COLOR": "1",
        }
        def _attach_ctty() -> None:
            os.setsid()
            fcntl.ioctl(slave, termios.TIOCSCTTY, 0)

        proc = subprocess.Popen(
            [sys.executable, str(ROOT / "leancat_cli.py"), "console"],
            cwd=str(ROOT),
            stdin=slave,
            stdout=slave,
            stderr=slave,
            env=env,
            preexec_fn=_attach_ctty,
        )
        os.close(slave)

        def read_until(marker: bytes, timeout_s: float = 10.0) -> bytes:
            buf = b""
            deadline = time.monotonic() + timeout_s
            while marker not in buf and time.monotonic() < deadline:
                if select.select([master], [], [], 0.2)[0]:
                    try:
                        chunk = os.read(master, 65536)
                    except OSError as exc:
                        if exc.errno == errno.EIO:
                            break
                        raise
                    if not chunk:
                        break
                    buf += chunk
            self.assertIn(marker, buf, buf.decode(errors="replace"))
            return buf

        try:
            launch_out = read_until("leancat › ".encode("utf-8")).decode("utf-8", errors="replace")
            self.assertIn("CHOOSE YOUR PROVIDER", launch_out)
            self.assertIn("Anthropic Claude", launch_out)
            self.assertIn("OpenAI", launch_out)
            self.assertIn("Google Gemini", launch_out)
            self.assertIn("Venice AI", launch_out)
            self.assertIn("Nous / Hermes", launch_out)
            self.assertIn("Abliterated / Local", launch_out)
            self.assertIn("Offline Mode", launch_out)

            # Cancel selecting 4 (Venice) with empty API key -> picker stays active, 0 works next!
            os.write(master, b"4\n")
            read_until(b"API key for Venice AI")
            os.write(master, b"\n")
            cancel_out = read_until("leancat › ".encode("utf-8")).decode("utf-8", errors="replace")
            self.assertIn("cancelled", cancel_out.lower())
            self.assertIn("Pick another provider", cancel_out)

            # Choose 0 (Offline Mode) directly at the prompt after cancelling
            os.write(master, b"0\n")
            offline_out = read_until("leancat › ".encode("utf-8")).decode("utf-8", errors="replace")
            self.assertIn("Offline mode active", offline_out)

            os.write(master, b"/quit\n")
            quit_deadline = time.monotonic() + 5.0
            while proc.poll() is None and time.monotonic() < quit_deadline:
                if select.select([master], [], [], 0.1)[0]:
                    try:
                        if not os.read(master, 65536):
                            break
                    except OSError as exc:
                        if exc.errno == errno.EIO:
                            break
                        raise
            self.assertEqual(proc.wait(5), 0)
        finally:
            os.close(master)
            if proc.poll() is None:
                proc.kill()

        # Regression: launching with an env API key only (no saved config) must NOT crash with NameError
        master2, slave2 = pty.openpty()
        fcntl.ioctl(slave2, termios.TIOCSWINSZ, struct.pack("HHHH", 42, 96, 0, 0))
        env2 = {
            **self.clean_env,
            "TERM": "xterm-256color",
            "NO_COLOR": "1",
            "VENICE_API_KEY": "vn-env-only-regression-9999",
        }
        proc2 = subprocess.Popen(
            [sys.executable, str(ROOT / "leancat_cli.py"), "console"],
            cwd=str(ROOT),
            stdin=slave2,
            stdout=slave2,
            stderr=slave2,
            env=env2,
        )
        os.close(slave2)
        try:
            buf2 = b""
            deadline2 = time.monotonic() + 10.0
            marker2 = "leancat › ".encode("utf-8")
            while marker2 not in buf2 and time.monotonic() < deadline2:
                if select.select([master2], [], [], 0.2)[0]:
                    try:
                        chunk = os.read(master2, 65536)
                    except OSError as exc:
                        if exc.errno == errno.EIO:
                            break
                        raise
                    if not chunk:
                        break
                    buf2 += chunk
            out2 = buf2.decode("utf-8", errors="replace")
            self.assertIn("leancat › ", out2, out2)
            self.assertIn("Connected: Venice AI (venice-uncensored)", out2)
            self.assertNotIn("vn-env-only-regression-9999", out2)
            os.write(master2, b"/quit\n")
            self.assertEqual(proc2.wait(5), 0)
        finally:
            os.close(master2)
            if proc2.poll() is None:
                proc2.kill()

        # Regression: `leancat console --open "/path/with spaces"` must not split spaces
        with tempfile.TemporaryDirectory() as space_tmp:
            spaced_dir = Path(space_tmp) / "my solana workspace"
            src_dir = spaced_dir / "src"
            src_dir.mkdir(parents=True)
            (src_dir / "lib.rs").write_text(
                "use anchor_lang::prelude::*;\n"
                "#[program]\npub mod p {\n  use super::*;\n"
                "  pub fn noop(_ctx: Context<Noop>) -> Result<()> { Ok(()) }\n}\n"
                "#[derive(Accounts)]\npub struct Noop<'info> { pub user: Signer<'info> }\n",
                encoding="utf-8",
            )
            master3, slave3 = pty.openpty()
            fcntl.ioctl(slave3, termios.TIOCSWINSZ, struct.pack("HHHH", 42, 96, 0, 0))
            proc3 = subprocess.Popen(
                [sys.executable, str(ROOT / "leancat_cli.py"), "console", "--open", str(spaced_dir)],
                cwd=str(ROOT),
                stdin=slave3,
                stdout=slave3,
                stderr=slave3,
                env=env,
            )
            os.close(slave3)
            try:
                buf3 = b""
                deadline3 = time.monotonic() + 10.0
                marker3 = "leancat/my solana workspace › ".encode("utf-8")
                while marker3 not in buf3 and time.monotonic() < deadline3:
                    if select.select([master3], [], [], 0.2)[0]:
                        try:
                            chunk = os.read(master3, 65536)
                        except OSError as exc:
                            if exc.errno == errno.EIO:
                                break
                            raise
                        if not chunk:
                            break
                        buf3 += chunk
                self.assertIn(marker3, buf3, buf3.decode("utf-8", errors="replace"))
                os.write(master3, b"/quit\n")
                self.assertEqual(proc3.wait(5), 0)
            finally:
                os.close(master3)
                if proc3.poll() is None:
                    proc3.kill()


if __name__ == "__main__":
    unittest.main()
