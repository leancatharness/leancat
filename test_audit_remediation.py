"""Regression test suite verifying Critical, High, and Medium audit remediations
across security, accuracy, Lean 4 soundness, packaging, CLI/console UX, and reports."""
from __future__ import annotations

import io
import json
import os
import secrets
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, Optional
from unittest import mock

ROOT = Path(__file__).resolve().parent
SRC_DIR = ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from leancat.analyze.lean_parser import mask_lean_code, parse_lean_ir  # noqa: E402
from leancat.analyze.rust_parser import parse_program_ir  # noqa: E402
from leancat.audit import run_security_audit  # noqa: E402
from leancat.cli import (  # noqa: E402
    _looks_like_direct_target,
    _render_connect_confirmation,
    _strip_tty_controls,
    _write_text_file,
)
from leancat.config import (  # noqa: E402
    BASE_URL_ENV_VARS,
    PROVIDER_ENV_VARS,
    load_config,
    save_config,
    set_provider_config,
)
from leancat.harness import run_lean_proof_repair  # noqa: E402
from leancat.html_report import render_html_report  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402
from leancat.propose import build_fv_proposal, make_fv_approval  # noqa: E402
from leancat.providers import ProviderResponse  # noqa: E402
from leancat.reports import (  # noqa: E402
    render_markdown_report,
    render_sarif_report,
    render_terminal_finding_detail,
)
from leancat.terminal_ui import View  # noqa: E402
from leancat.verify import verify_proposal  # noqa: E402

SOLANA_EVALS = ROOT / "evals/solana"

_ALL_PROVIDER_ENV_KEYS = tuple(
    sorted(
        {env_name for names in PROVIDER_ENV_VARS.values() for env_name in names}
        | set(BASE_URL_ENV_VARS.values())
    )
)


def _clean_env(cfg_path: Path, extra: Optional[Dict[str, str]] = None) -> Dict[str, str]:
    env = dict(os.environ)
    for k in _ALL_PROVIDER_ENV_KEYS:
        env.pop(k, None)
    env["LEANCAT_CONFIG"] = str(cfg_path)
    if extra:
        env.update(extra)
    return env


class PackagingAndCliUxRemediationTests(unittest.TestCase):
    def _cli(self, *args: str, env: Optional[Dict[str, str]] = None, stdin_text: Optional[str] = None):
        return subprocess.run(
            [sys.executable, str(ROOT / "leancat_cli.py"), *args],
            input=stdin_text,
            text=True,
            capture_output=True,
            env=env,
        )

    def test_wheel_only_import_without_repo_root_on_sys_path(self) -> None:
        env = dict(os.environ)
        env["PYTHONPATH"] = str(SRC_DIR)
        proc = subprocess.run(
            [
                sys.executable,
                "-I",
                "-c",
                (
                    f"import sys; sys.path.insert(0, {str(SRC_DIR)!r}); "
                    "import leancat.cli, leancat.reports, leancat.html_report, "
                    "leancat.terminal_ui, leancat.logo_pixels; "
                    "print('OK')"
                ),
            ],
            cwd="/tmp",
            text=True,
            capture_output=True,
            env=env,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stdout.strip(), "OK")

    def test_pasted_absolute_path_recognized_before_slash_command(self) -> None:
        self.assertTrue(_looks_like_direct_target("/tmp"))
        self.assertTrue(_looks_like_direct_target(str(ROOT / "examples/anchor-limit")))
        self.assertFalse(_looks_like_direct_target("/help"))
        self.assertFalse(_looks_like_direct_target("/status"))
        self.assertFalse(_looks_like_direct_target("/"))

        with tempfile.TemporaryDirectory(prefix="leancat space dir ") as tmp:
            quoted = f'"{tmp}"'
            self.assertTrue(_looks_like_direct_target(quoted))

    def test_save_config_directly_in_tmp_does_not_crash_or_chmod_tmp(self) -> None:
        cfg_file = Path("/tmp") / f"leancat-test-cfg-{os.getpid()}-{secrets.token_hex(6)}.json"
        try:
            with mock.patch.dict(os.environ, _clean_env(cfg_file), clear=True):
                saved = save_config({
                    "version": 1,
                    "default_provider": "openai",
                    "keys": {"openai": "sk-test-1234567890abcdef"},
                    "models": {},
                    "base_urls": {},
                    "roles": {},
                })
                self.assertEqual(saved, cfg_file)
                self.assertTrue(cfg_file.is_file())
                loaded = load_config()
                self.assertEqual(loaded["default_provider"], "openai")
        finally:
            if cfg_file.exists():
                cfg_file.unlink()

    def test_connect_nontty_requires_key_and_supports_api_key_stdin_and_warns_cli_flag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cfg_file = Path(tmp) / "leancat" / "config.json"
            env = _clean_env(cfg_file)

            # Non-TTY cloud provider without key must fail
            fail_proc = self._cli("connect", "--provider", "openai", "--model", "gpt-4.1", env=env)
            self.assertNotEqual(fail_proc.returncode, 0)
            self.assertIn("API key required", fail_proc.stderr)
            self.assertFalse(cfg_file.exists())

            # --api-key-stdin succeeds cleanly without warning
            secret_stdin = "sk-stdin-secret-0123456789abcdef"
            ok_stdin = self._cli(
                "connect",
                "--provider",
                "openai",
                "--api-key-stdin",
                env=env,
                stdin_text=secret_stdin + "\n",
            )
            self.assertEqual(ok_stdin.returncode, 0, ok_stdin.stderr)
            self.assertNotIn(secret_stdin, ok_stdin.stdout)
            self.assertNotIn(secret_stdin, ok_stdin.stderr)

            # --api-key emits a stderr warning without echoing the secret
            secret_flag = "sk-flag-secret-fedcba9876543210"
            ok_flag = self._cli(
                "connect",
                "--provider",
                "anthropic",
                "--api-key",
                secret_flag,
                env=env,
            )
            self.assertEqual(ok_flag.returncode, 0, ok_flag.stderr)
            self.assertIn("warning:", ok_flag.stderr.lower())
            self.assertNotIn(secret_flag, ok_flag.stderr)

            # _render_connect_confirmation must NOT label cloud provider as "local CLI"
            out = io.StringIO()
            fake_cfg = {
                "config_path": str(cfg_file),
                "providers": {
                    "openai": {"label": "OpenAI", "masked_key": "", "model": "gpt-4.1"},
                    "codex": {"label": "Codex CLI", "masked_key": "", "model": "codex-cli"},
                },
                "roles": {},
            }
            _render_connect_confirmation(View(out, color=False), "openai", "default", fake_cfg)
            self.assertNotIn("local CLI", out.getvalue())

            out_codex = io.StringIO()
            _render_connect_confirmation(View(out_codex, color=False), "codex", "default", fake_cfg)
            self.assertIn("local CLI", out_codex.getvalue())

    def test_audit_out_terminal_error_force_overwrite_symlink_and_verify_json_stdout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. --out with --format terminal must error clearly
            res_term = self._cli("audit", str(ROOT / "examples/anchor-limit"), "--out", str(root / "out.txt"))
            self.assertNotEqual(res_term.returncode, 0)
            self.assertIn("--format", res_term.stderr)

            # 2. --format md --out respects --force
            md_path = root / "REPORT.md"
            md_path.write_text("existing", encoding="utf-8")
            res_no_force = self._cli(
                "audit", str(ROOT / "examples/anchor-limit"), "--format", "md", "--out", str(md_path)
            )
            self.assertNotEqual(res_no_force.returncode, 0)
            self.assertEqual(md_path.read_text(encoding="utf-8"), "existing")

            res_force = self._cli(
                "audit",
                str(ROOT / "examples/anchor-limit"),
                "--format",
                "md",
                "--out",
                str(md_path),
                "--force",
            )
            self.assertEqual(res_force.returncode, 0, res_force.stderr)
            self.assertIn("LEAN CAT", md_path.read_text(encoding="utf-8"))

            # 3. Symlink destination rejected
            real_target = root / "target.md"
            real_target.write_text("do-not-clobber", encoding="utf-8")
            link_path = root / "link.md"
            link_path.symlink_to(real_target)
            with self.assertRaisesRegex(ValueError, "symlink"):
                _write_text_file(link_path, "evil", overwrite=True)
            self.assertEqual(real_target.read_text(encoding="utf-8"), "do-not-clobber")

            # 4. leancat verify --out <file> --json prints JSON to stdout AND writes file
            out_dir = root / "dossier"
            r_aud = self._cli(
                "audit", str(ROOT / "examples/anchor-limit"), "--out-dir", str(out_dir), "--format", "json"
            )
            self.assertEqual(r_aud.returncode, 0, r_aud.stderr)
            prop = json.loads((out_dir / "proposal.json").read_text(encoding="utf-8"))
            app_path = out_dir / "approval.json"
            r_app = self._cli(
                "approve-fv",
                str(out_dir / "proposal.json"),
                str(ROOT / "examples/anchor-limit"),
                "--digest",
                prop["proposal_sha256"],
                "--out",
                str(app_path),
            )
            self.assertEqual(r_app.returncode, 0, r_app.stderr)

            ver_out = out_dir / "verify.json"
            r_ver = self._cli(
                "verify",
                str(out_dir / "proposal.json"),
                str(app_path),
                str(ROOT / "examples/anchor-limit"),
                "--out",
                str(ver_out),
                "--json",
            )
            self.assertEqual(r_ver.returncode, 0, r_ver.stderr)
            self.assertTrue(ver_out.is_file())
            stdout_json = json.loads(r_ver.stdout)
            file_json = json.loads(ver_out.read_text(encoding="utf-8"))
            self.assertEqual(stdout_json["format"], "leancat.verify-result.v1")
            self.assertEqual(stdout_json, file_json)

            # 5. TTY control stripping preserves \n and \t while removing ANSI/OSC/bidi
            cleaned = _strip_tty_controls("line1\n\t\x1b[31mred\x1b[0m\u202ebidi\x07")
            self.assertIn("\n\t", cleaned)
            self.assertNotIn("\x1b", cleaned)
            self.assertNotIn("\u202e", cleaned)
            self.assertNotIn("\x07", cleaned)


class LeanSoundnessAndRepairRemediationTests(unittest.TestCase):
    FROZEN_SPEC = """namespace LeanCat.SecTest
def balance : Nat := 0

-- BEGIN_PROOFS
theorem impossible : balance = 999 := by
  sorry
end LeanCat.SecTest
"""

    def test_lean_proof_repair_rejects_eval_variable_include_and_char_literal_desync(self) -> None:
        prefix = self.FROZEN_SPEC.split("-- BEGIN_PROOFS")[0] + "-- BEGIN_PROOFS\n"
        attack_payloads = [
            (
                "eval_command_execution",
                prefix
                + '#eval IO.println "pwned"\n'
                + "theorem impossible : balance = 999 := by\n  rfl\nend LeanCat.SecTest\n",
            ),
            (
                "variable_include_false_hypothesis",
                prefix
                + "variable (h_bypass : False)\ninclude h_bypass\n"
                + "theorem impossible : balance = 999 := by\n  exact False.elim h_bypass\nend LeanCat.SecTest\n",
            ),
            (
                "char_literal_desync_hiding_sorry",
                prefix
                + 'def q1 : Char := \'"\'\n'
                + "theorem impossible : balance = 999 := by\n  sorry\n"
                + 'def q2 : Char := \'"\'\n'
                + "end LeanCat.SecTest\n",
            ),
        ]

        for label, bad_src in attack_payloads:
            with self.subTest(attack=label):
                def fake_prover(
                    prompt: str,
                    schema: Dict[str, Any],
                    *,
                    provider: Optional[str] = None,
                    model: Optional[str] = None,
                    _src: str = bad_src,
                ) -> ProviderResponse:
                    return ProviderResponse("openai", "gpt-4.1", {"lean_source": _src, "notes": label})

                with mock.patch("leancat.harness.call_structured_llm", side_effect=fake_prover):
                    res = run_lean_proof_repair(
                        self.FROZEN_SPEC,
                        ["LeanCat.SecTest.impossible"],
                        provider="openai",
                        max_attempts=1,
                    )
                self.assertEqual(res["status"], "failed", f"{label} was NOT rejected: {res}")
                self.assertTrue(res["last_error"])

    def test_mask_lean_code_char_literal_and_lean_detectors_catch_sorryax_and_attr_axiom(self) -> None:
        lean_src = (
            "def isQuote (c : Char) : Bool := c == '\"'\n"
            "theorem sneaky_sorryax : False := sorryAx False false\n"
            "@[simp] axiom hidden_ax : False\n"
            "theorem braced_admit : True := by { admit }\n"
        )
        masked = mask_lean_code(lean_src)
        self.assertIn("sorryAx", masked)
        self.assertIn("axiom", masked)
        self.assertIn("admit", masked)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Bad.lean").write_text(lean_src, encoding="utf-8")
            ws = ingest_target([str(root)])
            report, _ = run_security_audit(ws, allow_model_input=False)
            rule_ids = {f["rule_id"] for f in report["findings"]}
            self.assertIn("LEAN-001", rule_ids)
            self.assertIn("LEAN-002", rule_ids)
            ir = parse_lean_ir({"Bad.lean": lean_src})
            summary = ir.summary_dict()
            self.assertGreaterEqual(int(summary["sorry_count"]), 2)
            self.assertGreaterEqual(int(summary["custom_axiom_count"]), 1)


class AccuracyAndVerificationRemediationTests(unittest.TestCase):
    def test_sol003_catches_vault_authority_hijack(self) -> None:
        hijack_rs = """use anchor_lang::prelude::*;

#[account]
pub struct Vault {
    pub authority: Pubkey,
    pub balance: u64,
}

#[derive(Accounts)]
pub struct Hijack<'info> {
    #[account(mut)]
    pub vault: Account<'info, Vault>,
    pub attacker: Signer<'info>,
}

#[program]
pub mod vault_hijack {
    use super::*;
    pub fn hijack(ctx: Context<Hijack>, new_auth: Pubkey) -> Result<()> {
        ctx.accounts.vault.authority = new_auth;
        Ok(())
    }
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.toml").write_text('[package]\nname = "vault_hijack"\nversion = "0.1.0"\n')
            src = root / "src"
            src.mkdir()
            (src / "lib.rs").write_text(hijack_rs, encoding="utf-8")
            ws = ingest_target([str(root)])
            report, _ = run_security_audit(ws, allow_model_input=False)
            rules = {f["rule_id"] for f in report["findings"]}
            self.assertIn("SOL-003", rules, f"Expected SOL-003 on authority hijack, got {report['findings']}")

    def test_rust_parser_handles_comments_and_lt_inside_account_attr(self) -> None:
        code = """use anchor_lang::prelude::*;

#[account]
pub struct Pool {
    pub authority: Pubkey,
    pub cap: u64,
}

#[derive(Accounts)]
pub struct UpdateCap<'info> {
    #[account(
        mut,
        // ensure cap < 1000 and authority matches
        constraint = pool.cap < 1000 && pool.authority == authority.key()
    )]
    pub pool: Account<'info, Pool>,
    pub authority: Signer<'info>,
}
"""
        ir = parse_program_ir({"src/lib.rs": code})
        self.assertIn("UpdateCap", ir.accounts_structs)
        acc = ir.accounts_structs["UpdateCap"].fields[0]
        self.assertTrue(acc.is_mut)
        self.assertTrue(acc.constraints, f"Expected parsed constraint, got {acc}")
        self.assertTrue(any("pool.cap < 1000" in c for c in acc.constraints))

    def test_pub_fn_open_verifies_cleanly_in_lean4(self) -> None:
        code = """use anchor_lang::prelude::*;

#[account]
pub struct Vault {
    pub authority: Pubkey,
    pub limit: u64,
}

#[derive(Accounts)]
pub struct OpenVault<'info> {
    #[account(mut, has_one = authority)]
    pub vault: Account<'info, Vault>,
    pub authority: Signer<'info>,
}

#[program]
pub mod open_demo {
    use super::*;
    pub fn open(ctx: Context<OpenVault>, new_limit: u64) -> Result<()> {
        require!(new_limit >= 1 && new_limit <= 100, CustomError::OutOfBounds);
        ctx.accounts.vault.limit = new_limit;
        Ok(())
    }
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Cargo.toml").write_text('[package]\nname = "open_demo"\nversion = "0.1.0"\n')
            src = root / "src"
            src.mkdir()
            (src / "lib.rs").write_text(code, encoding="utf-8")
            ws = ingest_target([str(root)])
            report, ir = run_security_audit(ws, allow_model_input=False)
            proposal = build_fv_proposal(report, ir)
            self.assertTrue(proposal["candidates"])
            v_res = verify_proposal(proposal, make_fv_approval(proposal), ws.file_hashes)
            self.assertTrue(v_res["results"])
            for item in v_res["results"]:
                self.assertEqual(item["status"], "proved", f"Expected clean Lean 4 proof for `open`, got {item}")
                self.assertNotIn("sorryAx", item["axioms"])

    def test_cpi_reload_fixed_and_pda_escrow_fixed_prove_cleanly_without_false_disproved(self) -> None:
        for case_name in ("cpi-reload-fixed", "pda-escrow-fixed"):
            with self.subTest(case=case_name):
                ws = ingest_target([str(SOLANA_EVALS / case_name)])
                report, ir = run_security_audit(ws, allow_model_input=False)
                self.assertEqual(report["summary"]["total_findings"], 0)
                proposal = build_fv_proposal(report, ir)
                self.assertTrue(proposal["candidates"])
                v_res = verify_proposal(proposal, make_fv_approval(proposal), ws.file_hashes)
                self.assertTrue(v_res["results"])
                for item in v_res["results"]:
                    self.assertEqual(
                        item["status"],
                        "proved",
                        f"{case_name} produced false non-proved status: {item}",
                    )
                    self.assertNotIn("sorryAx", item["axioms"])


class ReportsAndSarifRemediationTests(unittest.TestCase):
    def test_sarif_lean_tags_generic_help_related_locations_and_fingerprints(self) -> None:
        audit_report = {
            "findings": [
                {
                    "id": "LC-001",
                    "rule_id": "LEAN-001",
                    "severity": "critical",
                    "category": "Lean 4 Proof Soundness",
                    "confidence": "high",
                    "title": "Unproved sorry in theorem foo",
                    "summary": "Theorem uses sorry.",
                    "recommendation": "Replace sorry in theorem foo specifically.",
                    "fv_recommendation": "verify_in_lean",
                    "evidence": [
                        {"file": "Proofs.lean", "line": 10, "snippet": "theorem foo := by sorry"},
                        {"file": "Proofs.lean", "line": 22, "snippet": "def helper := 1"},
                    ],
                },
                {
                    "id": "LC-002",
                    "rule_id": "SOL-025",
                    "severity": "high",
                    "category": "Pause Guard Gap",
                    "confidence": "high",
                    "title": "Missing pause check in withdraw",
                    "summary": "withdraw lacks pause check.",
                    "recommendation": "Add !pool.paused in withdraw.",
                    "fv_recommendation": "verify_in_lean",
                    "evidence": [
                        {"file": "src/lib.rs", "line": 30, "snippet": "pub fn withdraw(...)"},
                        {"file": "src/lib.rs", "line": 65, "snippet": "pub paused: bool"},
                    ],
                },
            ]
        }
        sarif = render_sarif_report(audit_report)
        rules = sarif["runs"][0]["tool"]["driver"]["rules"]
        results = sarif["runs"][0]["results"]
        rules_by_id = {r["id"]: r for r in rules}

        # LEAN-* tags vs SOL-* tags
        self.assertEqual(rules_by_id["LEAN-001"]["properties"]["tags"], ["lean4", "formal-verification", "security"])
        self.assertEqual(rules_by_id["SOL-025"]["properties"]["tags"], ["solana", "rust", "security"])

        # Generic rule help.text (must not leak instance-specific function names)
        self.assertNotIn("theorem foo", rules_by_id["LEAN-001"]["help"]["text"])
        self.assertNotIn("withdraw", rules_by_id["SOL-025"]["help"]["text"])

        # Primary location in locations[0], secondary in relatedLocations, plus ruleIndex & partialFingerprints
        for idx, res in enumerate(results):
            self.assertEqual(res["ruleIndex"], idx)
            self.assertEqual(len(res["locations"]), 1)
            self.assertIn("relatedLocations", res)
            self.assertEqual(len(res["relatedLocations"]), 1)
            self.assertIn("primaryLocationLineHash", res["partialFingerprints"])

    def test_terminal_finding_detail_renders_skeptic_note(self) -> None:
        out = io.StringIO()
        finding = {
            "id": "LC-001",
            "rule_id": "LLM-001",
            "severity": "high",
            "category": "Protocol Logic",
            "confidence": "high",
            "title": "Cross-instruction accounting drift",
            "root_cause": "Missing balance sync.",
            "attack_scenario": "Attacker drains pool.",
            "recommendation": "Sync balance before transfer.",
            "fv_recommendation": "verify_in_lean",
            "fv_rationale": "Model conservation in Lean 4.",
            "skeptic_note": "Confirmed by independent Gemini skeptic after checking line 42.",
            "evidence": [{"file": "src/lib.rs", "line": 42, "snippet": "pool.total -= amount;"}],
        }
        render_terminal_finding_detail(View(out, width=88, color=False), finding)
        rendered = out.getvalue()
        self.assertIn("Confirmed by independent Gemini skeptic", rendered)

    def test_markdown_dynamic_backticks_html_neutralization_telemetry_and_pure_lean_report(self) -> None:
        # 1. Hostile snippet with backticks + raw HTML in prose + cross-model skeptic/agentic telemetry
        report = {
            "format": "leancat.audit.v1",
            "scope": "security_audit_not_formal_proof",
            "audit_sha256": "a" * 64,
            "source_sha256": {"Bad.lean": "b" * 64},
            "target": {
                "name": "lean-only-repo",
                "source_kind": "local",
                "origin": "/tmp/lean-only-repo",
                "languages": ["lean4"],
            },
            "summary": {
                "total_findings": 1,
                "recommended_for_lean": 1,
                "by_severity": {"critical": 1, "high": 0, "medium": 0, "low": 0, "info": 0},
            },
            "llm": {
                "enabled": True,
                "provider": "anthropic",
                "model": "claude-sonnet-4-20250514",
                "skeptic_provider": "gemini",
                "skeptic_model": "gemini-2.5-pro",
                "agentic": True,
                "passes": {
                    "auditor_provider": "anthropic",
                    "auditor_model": "claude-sonnet-4-20250514",
                    "skeptic_provider": "gemini",
                    "skeptic_model": "gemini-2.5-pro",
                    "agentic_steps": 3,
                    "specialists_run": ["lean_soundness", "agentic_investigator", "adversarial_skeptic"],
                    "candidates_proposed": 2,
                    "skeptic_confirmed": 1,
                    "skeptic_downgraded": 0,
                    "skeptic_rejected": 1,
                },
            },
            "attack_surface": {
                "privilege_summary": {
                    "total_instructions": 0,
                    "unsigned_mutators": 0,
                    "cpi_instructions": 0,
                    "pure_math_helpers": 0,
                },
                "instructions": [],
                "state_mutations": [],
            },
            "findings": [
                {
                    "id": "LC-001",
                    "rule_id": "LEAN-001",
                    "severity": "critical",
                    "category": "Lean 4 Soundness",
                    "confidence": "high",
                    "title": "Injected <script>alert(1)</script> title",
                    "summary": "Summary with <img src=x onerror=alert(1)>.",
                    "root_cause": "Uses sorry.",
                    "attack_scenario": "Unsound proof.",
                    "recommendation": "Prove without sorry.",
                    "fv_recommendation": "verify_in_lean",
                    "fv_rationale": "Eliminate sorry.",
                    "skeptic_note": "Confirmed <a href=evil>link</a>.",
                    "evidence": [
                        {
                            "file": "Bad.lean",
                            "line": 5,
                            "snippet": "let s := ``<script>alert(1)</script>`` -- backticks",
                        }
                    ],
                }
            ],
        }

        md = render_markdown_report(report)
        # Dynamic backtick fence strictly exceeds `` inside snippet (needs ```)
        self.assertIn("```let s := ``<script>alert(1)</script>`` -- backticks```", md)
        # Raw HTML angle brackets neutralized in untrusted prose
        self.assertNotIn("Injected <script>alert(1)</script>", md)
        self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", md)
        self.assertNotIn("<img src=x", md)
        self.assertIn("&lt;img src=x", md)
        # Pure Lean 4 skips Solana Attack-Surface section
        self.assertNotIn("Attack-Surface & Privilege Matrix", md)
        # KPI label clarified & skeptic/agentic telemetry present
        self.assertIn("Findings Flagged for Lean 4", md)
        self.assertIn("gemini/gemini-2.5-pro", md)
        self.assertIn("3 step(s)", md)

        # HTML report checks: CSP meta tag, pure Lean 4 skips Attack-Surface, telemetry & KPI label
        html_doc = render_html_report(report)
        self.assertIn('http-equiv="Content-Security-Policy"', html_doc)
        self.assertIn("default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'", html_doc)
        self.assertNotIn("Attack-Surface &amp; Privilege Matrix", html_doc)
        self.assertIn("Findings Flagged for Lean 4", html_doc)
        self.assertIn("gemini/gemini-2.5-pro", html_doc)
        self.assertIn("enabled (3 steps)", html_doc)

    def test_lean4_ffi_runtime_severity_and_tailored_recommendations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (root / "leanc/native").mkdir(parents=True)
            (root / "leanc/native/LeancHost.lean").write_text(
                '@[extern "leanc_ptr"] opaque addr (b : @& ByteArray) : UInt64\n'
                '@[extern "leanc_ofptr"] opaque ofAddr (p : UInt64) : ByteArray\n',
                encoding="utf-8",
            )
            (root / "rt").mkdir()
            (root / "rt/Rt.lean").write_text(
                '@[extern "rt_clock_now"] opaque clockNow : IO UInt64\n'
                'partial def eventLoop : IO Unit := eventLoop\n',
                encoding="utf-8",
            )
            (root / "Protocol").mkdir()
            (root / "Protocol/Vault.lean").write_text(
                '@[extern "evil_bypass"] opaque bypassCheck (x : Nat) : Bool\n'
                'partial def computeShares (n : Nat) : Nat := computeShares (n + 1)\n',
                encoding="utf-8",
            )
            ws = ingest_target([str(root)])
            report, _ = run_security_audit(ws, allow_model_input=False)
            by_file_rule = {
                (f["evidence"][0]["file"], f["rule_id"]): f
                for f in report["findings"]
                if f.get("evidence")
            }

            host_f = by_file_rule[("leanc/native/LeancHost.lean", "LEAN-003")]
            self.assertEqual(host_f["severity"], "medium")
            self.assertIn("raw-pointer", host_f["title"])
            self.assertNotIn("native_decide", host_f["recommendation"])
            self.assertNotIn("ofReduceBool", host_f["fv_rationale"])

            rt_ext = by_file_rule[("rt/Rt.lean", "LEAN-003")]
            self.assertEqual(rt_ext["severity"], "low")
            self.assertNotIn("native_decide", rt_ext["recommendation"])

            rt_partial = by_file_rule[("rt/Rt.lean", "LEAN-004")]
            self.assertEqual(rt_partial["severity"], "low")

            proto_ext = by_file_rule[("Protocol/Vault.lean", "LEAN-003")]
            self.assertEqual(proto_ext["severity"], "high")
            proto_partial = by_file_rule[("Protocol/Vault.lean", "LEAN-004")]
            self.assertEqual(proto_partial["severity"], "medium")


if __name__ == "__main__":
    unittest.main()
