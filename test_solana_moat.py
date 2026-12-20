"""Comprehensive tests for LEAN CAT Option A Solana moat:
- Native Solana & Pinocchio framework detection and SOL-026..SOL-031 detectors
- Charon + Aeneas readiness classification, pure-Rust crate export (+ real rustc compile check), and mocked extraction
- GitHub Actions / CI Gate Mode (`leancat ci`) and `leancat aeneas` CLI workflows
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from typing import Optional
from unittest import mock

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.aeneas import (  # noqa: E402
    analyze_aeneas_readiness,
    detect_aeneas_toolchain,
    export_aeneas_crate,
    run_aeneas_extraction,
)
from leancat.analyze.native_solana import analyze_native_solana  # noqa: E402
from leancat.analyze.rust_parser import parse_program_ir  # noqa: E402
from leancat.audit import run_security_audit  # noqa: E402
from leancat.ci import render_pr_comment, should_fail_ci  # noqa: E402
from leancat.config import doctor_report  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402
from leancat.propose import build_fv_proposal  # noqa: E402

SOLANA_EVALS = ROOT / "evals/solana"


def _find_rustc() -> Optional[str]:
    found = shutil.which("rustc")
    if found:
        return found
    candidate = Path.home() / ".cargo" / "bin" / "rustc"
    if candidate.is_file() and os.access(candidate, os.X_OK):
        return str(candidate)
    return None


class SolanaMoatTests(unittest.TestCase):
    def cmd(self, *parts) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(ROOT / "leancat_cli.py"), *map(str, parts)],
            text=True,
            capture_output=True,
        )

    # ------------------------------------------------------------------
    # 1. Native Solana & Pinocchio Recall + Zero False Positives
    # ------------------------------------------------------------------
    def test_native_solana_and_pinocchio_benchmark_recall_and_zero_fps(self):
        expectations = [
            ("native-signer-owner-vuln", {"SOL-026", "SOL-027", "SOL-028", "SOL-030"}),
            ("native-signer-owner-fixed", set()),
            ("native-discriminator-vuln", {"SOL-029"}),
            ("native-discriminator-fixed", set()),
            ("pinocchio-unchecked-vuln", {"SOL-027", "SOL-031"}),
            ("pinocchio-unchecked-fixed", set()),
            ("aeneas-core-math", set()),
        ]
        for case_name, expected_rules in expectations:
            with self.subTest(case=case_name):
                ws = ingest_target([str(SOLANA_EVALS / case_name)])
                report, _ = run_security_audit(ws, allow_model_input=False)
                found_rules = {f["rule_id"] for f in report["findings"]}
                if expected_rules:
                    self.assertTrue(
                        expected_rules.issubset(found_rules),
                        f"{case_name}: expected {expected_rules}, got {found_rules}",
                    )
                else:
                    self.assertEqual(
                        found_rules,
                        set(),
                        f"{case_name}: unexpected false positive(s): {report['findings']}",
                    )

    # ------------------------------------------------------------------
    # 2. Framework Detection (native_solana, pinocchio, anchor, rust)
    # ------------------------------------------------------------------
    def test_framework_detection_across_solana_ecosystems(self):
        cases = [
            (SOLANA_EVALS / "native-signer-owner-vuln", "native_solana", True, False),
            (SOLANA_EVALS / "native-discriminator-fixed", "native_solana", True, False),
            (SOLANA_EVALS / "pinocchio-unchecked-vuln", "pinocchio", False, True),
            (SOLANA_EVALS / "pinocchio-unchecked-fixed", "pinocchio", False, True),
            (ROOT / "examples/anchor-limit", "anchor", False, False),
            (SOLANA_EVALS / "vault-auth-fixed", "anchor", False, False),
            (SOLANA_EVALS / "aeneas-core-math", "rust", False, False),
        ]
        for target_path, expected_fw, exp_native, exp_pino in cases:
            with self.subTest(target=target_path.name):
                ws = ingest_target([str(target_path)])
                report, ir = run_security_audit(ws, allow_model_input=False)
                self.assertEqual(report["target"]["framework"], expected_fw)
                self.assertEqual(report["program_summary"]["framework"], expected_fw)
                _, native_summary = analyze_native_solana(ir)
                self.assertEqual(native_summary["framework"], expected_fw)
                self.assertEqual(native_summary["uses_native_solana"], exp_native)
                self.assertEqual(native_summary["uses_pinocchio"], exp_pino)

    # ------------------------------------------------------------------
    # 3. Aeneas Readiness Classification (ready / refactorable / incompatible)
    # ------------------------------------------------------------------
    def test_aeneas_readiness_classification_and_refactor_hints(self):
        # 100% ready pure-Rust DeFi math crate
        ws_math = ingest_target([str(SOLANA_EVALS / "aeneas-core-math")])
        rep_math, ir_math = run_security_audit(ws_math, allow_model_input=False)
        readiness = rep_math["aeneas_readiness"]
        self.assertEqual(readiness["total_functions"], 3)
        self.assertEqual(readiness["ready_count"], 3)
        self.assertEqual(readiness["refactorable_count"], 0)
        self.assertEqual(readiness["incompatible_count"], 0)
        ready_names = {fn["name"] for fn in readiness["ready_functions"]}
        self.assertEqual(ready_names, {"compute_lp_shares", "compute_fee", "apply_withdrawal"})

        # Proposal marks aeneas_ready on pure-math candidates
        proposal = build_fv_proposal(rep_math, ir_math)
        self.assertGreaterEqual(len(proposal["candidates"]), 1)
        self.assertTrue(any(c.get("aeneas_ready") is True for c in proposal["candidates"]))

        # Anchor / native handler with accounting -> refactorable with functional-core hint
        ws_anchor = ingest_target([str(SOLANA_EVALS / "vault-auth-fixed")])
        rep_anchor, _ = run_security_audit(ws_anchor, allow_model_input=False)
        r_anchor = rep_anchor["aeneas_readiness"]
        self.assertGreaterEqual(r_anchor["refactorable_count"], 1)
        self.assertTrue(
            all(bool(c.get("hint")) for c in r_anchor["refactor_candidates"]),
            f"Expected refactor hints in {r_anchor['refactor_candidates']}",
        )

        # Pinocchio unsafe handler -> incompatible with `unsafe` blocker
        ws_pino = ingest_target([str(SOLANA_EVALS / "pinocchio-unchecked-fixed")])
        rep_pino, _ = run_security_audit(ws_pino, allow_model_input=False)
        r_pino = rep_pino["aeneas_readiness"]
        self.assertGreaterEqual(r_pino["incompatible_count"], 1)
        self.assertIn("unsafe", r_pino["blockers_summary"])

        # Mixed synthetic IR containing ready + refactorable + incompatible functions
        synthetic_rs = """
pub fn pure_fee(amount: u64, bps: u16) -> Option<u64> {
    u64::try_from(u128::from(amount).checked_mul(u128::from(bps))?.checked_div(10_000)?).ok()
}

pub fn anchor_deposit(ctx: Context<Deposit>, amount: u64) -> Result<()> {
    ctx.accounts.vault.balance = ctx.accounts.vault.balance.checked_add(amount).unwrap();
    Ok(())
}

pub fn unsafe_raw_write(ptr: *mut u8, val: u8) {
    unsafe {
        *ptr = val;
    }
}
"""
        ir_mix = parse_program_ir({"src/lib.rs": synthetic_rs})
        r_mix = analyze_aeneas_readiness(ir_mix)
        self.assertEqual(r_mix["ready_count"], 1)
        self.assertEqual(r_mix["refactorable_count"], 1)
        self.assertEqual(r_mix["incompatible_count"], 1)
        self.assertEqual(r_mix["ready_functions"][0]["name"], "pure_fee")
        self.assertEqual(r_mix["refactor_candidates"][0]["name"], "anchor_deposit")
        self.assertTrue(r_mix["refactor_candidates"][0]["hint"])
        self.assertIn("unsafe", r_mix["blockers_summary"])
        self.assertIn("raw_pointer", r_mix["blockers_summary"])

    # ------------------------------------------------------------------
    # 4. Aeneas Crate Export + Real rustc Compile Check + Symlink Rejection
    # ------------------------------------------------------------------
    def test_export_aeneas_crate_and_compile_with_rustc(self):
        ws = ingest_target([str(SOLANA_EVALS / "aeneas-core-math")])
        _, ir = run_security_audit(ws, allow_model_input=False)

        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "exported_core"
            info = export_aeneas_crate(ir, out_dir, crate_name="aeneas_core_math")
            self.assertEqual(info["crate_name"], "aeneas_core_math")
            self.assertEqual(
                set(info["exported_functions"]),
                {"compute_lp_shares", "compute_fee", "apply_withdrawal"},
            )
            for rel in ("Cargo.toml", "src/lib.rs", "lakefile.toml", "README_AENEAS.md"):
                fpath = out_dir / rel
                self.assertTrue(fpath.is_file(), f"missing exported file {rel}")
                actual_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
                self.assertEqual(info["source_sha256"][rel], actual_sha)

            cargo_toml = (out_dir / "Cargo.toml").read_text(encoding="utf-8")
            self.assertIn('edition = "2021"', cargo_toml)
            self.assertIn("overflow-checks = true", cargo_toml)

            # Reject symlink export destination
            real_target = Path(tmp) / "real_target"
            real_target.mkdir()
            sym_dest = Path(tmp) / "sym_export"
            sym_dest.symlink_to(real_target)
            with self.assertRaises(ValueError):
                export_aeneas_crate(ir, sym_dest)

            # Compile exported src/lib.rs with REAL local rustc!
            rustc_bin = _find_rustc()
            if rustc_bin is None:
                self.skipTest("rustc not installed on PATH")
            rlib_out = Path(tmp) / "libaeneas_core_math.rlib"
            proc = subprocess.run(
                [
                    rustc_bin,
                    "--crate-type",
                    "lib",
                    "--edition",
                    "2021",
                    str(out_dir / "src/lib.rs"),
                    "-o",
                    str(rlib_out),
                ],
                text=True,
                capture_output=True,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"Exported Aeneas crate failed rustc compile:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
            )
            self.assertTrue(rlib_out.is_file())

    # ------------------------------------------------------------------
    # 5. Mocked run_aeneas_extraction (charon -> aeneas, sanitized env, .lean SHA-256)
    # ------------------------------------------------------------------
    def test_mocked_run_aeneas_extraction_pipeline_and_sanitized_env(self):
        ws = ingest_target([str(SOLANA_EVALS / "aeneas-core-math")])
        _, ir = run_security_audit(ws, allow_model_input=False)

        with tempfile.TemporaryDirectory() as tmp:
            crate_dir = Path(tmp) / "crate"
            lean_dir = Path(tmp) / "lean_out"
            export_aeneas_crate(ir, crate_dir, crate_name="aeneas_core_math")

            invocations = []
            generated_lean = (
                "import Aeneas\n"
                "namespace AeneasCoreMath\n"
                "def compute_fee (amount : U64) (fee_bps : U16) : Result (Option U64) := sorry\n"
                "end AeneasCoreMath\n"
            )

            def fake_runner(cmd, *, cwd=None, env=None, capture_output=True, text=True, timeout=180):
                invocations.append((list(cmd), cwd, dict(env or {})))
                if cmd[0] == "charon":
                    dest_idx = cmd.index("--dest-file") + 1
                    Path(cmd[dest_idx]).write_text('{"llbc":"mock"}\n', encoding="utf-8")
                elif cmd[0] == "aeneas":
                    dest_idx = cmd.index("-dest") + 1
                    (Path(cmd[dest_idx]) / "AeneasCoreMath.lean").write_text(
                        generated_lean, encoding="utf-8"
                    )
                return SimpleNamespace(returncode=0, stdout="ok\n", stderr="")

            secret_env = {
                "OPENAI_API_KEY": "sk-test-secret-openai-999",
                "ANTHROPIC_API_KEY": "sk-ant-secret-999",
                "GEMINI_API_KEY": "AIzaSySecretKey999",
                "GITHUB_TOKEN": "ghp_secret_token_999",
            }
            with mock.patch.dict(os.environ, secret_env, clear=False):
                result = run_aeneas_extraction(crate_dir, lean_dir, runner=fake_runner)

            self.assertEqual(len(invocations), 2)
            # First call: charon cargo --dest-file <llbc>
            self.assertEqual(invocations[0][0][:3], ["charon", "cargo", "--dest-file"])
            self.assertEqual(invocations[0][1], str(crate_dir))
            # Second call: aeneas -backend lean -dest <lean_dir> <llbc>
            self.assertEqual(invocations[1][0][:4], ["aeneas", "-backend", "lean", "-dest"])
            self.assertEqual(invocations[1][0][4], str(lean_dir))
            self.assertEqual(invocations[1][0][5], result["llbc_file"])

            # Sanitized env: zero secret keys leaked to charon or aeneas
            for _, _, call_env in invocations:
                for forbidden in secret_env:
                    self.assertNotIn(forbidden, call_env)

            self.assertEqual(result["format"], "leancat.aeneas-extract.v1")
            self.assertEqual(result["implementation_link"], "aeneas_llbc_extracted_rust")
            expected_hash = hashlib.sha256(generated_lean.encode("utf-8")).hexdigest()
            self.assertEqual(result["lean_files"], {"AeneasCoreMath.lean": expected_hash})

    # ------------------------------------------------------------------
    # 6. `leancat ci` CLI Subprocess Tests (clean, fail-on thresholds, workflow)
    # ------------------------------------------------------------------
    def test_ci_cli_clean_repo_passes_and_writes_all_artifacts(self):
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "ci-clean"
            proc = self.cmd(
                "ci",
                SOLANA_EVALS / "native-signer-owner-fixed",
                "--fail-on",
                "high",
                "--out-dir",
                out_dir,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            for fname in ("REPORT.md", "report.html", "report.sarif", "pr-comment.md"):
                self.assertTrue((out_dir / fname).is_file(), f"missing CI artifact {fname}")

            pr_md = (out_dir / "pr-comment.md").read_text(encoding="utf-8")
            self.assertIn("PASSED", pr_md)
            self.assertIn("Native Solana", pr_md)

            sarif = json.loads((out_dir / "report.sarif").read_text(encoding="utf-8"))
            self.assertEqual(sarif["version"], "2.1.0")
            self.assertEqual(sarif["runs"][0]["results"], [])

    def test_ci_cli_fail_on_thresholds_critical_high_and_never(self):
        with tempfile.TemporaryDirectory() as tmp:
            # 1. Critical+High vuln repo fails under --fail-on high (exit code 1)
            out_vuln = Path(tmp) / "ci-vuln"
            proc_fail = self.cmd(
                "ci",
                SOLANA_EVALS / "native-signer-owner-vuln",
                "--fail-on",
                "high",
                "--out-dir",
                out_vuln,
            )
            self.assertEqual(proc_fail.returncode, 1, proc_fail.stderr)
            pr_md = (out_vuln / "pr-comment.md").read_text(encoding="utf-8")
            self.assertIn("FAILED", pr_md)
            self.assertIn("SOL-026", pr_md)

            # 2. High-only repo (native-discriminator-vuln -> SOL-029 high, 0 critical):
            #    --fail-on high -> exit 1; --fail-on critical -> exit 0; --fail-on never -> exit 0
            proc_high_blocks = self.cmd(
                "ci",
                SOLANA_EVALS / "native-discriminator-vuln",
                "--fail-on",
                "high",
                "--json",
            )
            self.assertEqual(proc_high_blocks.returncode, 1, proc_high_blocks.stderr)

            proc_crit_passes = self.cmd(
                "ci",
                SOLANA_EVALS / "native-discriminator-vuln",
                "--fail-on",
                "critical",
                "--json",
            )
            self.assertEqual(proc_crit_passes.returncode, 0, proc_crit_passes.stderr)
            payload = json.loads(proc_crit_passes.stdout)
            self.assertEqual(payload["format"], "leancat.ci.v1")
            self.assertTrue(payload["passed"])
            self.assertEqual(payload["blocking_count"], 0)
            self.assertEqual(payload["blocking_findings"], [])

            proc_never_passes = self.cmd(
                "ci",
                SOLANA_EVALS / "native-signer-owner-vuln",
                "--fail-on",
                "never",
                "--json",
            )
            self.assertEqual(proc_never_passes.returncode, 0, proc_never_passes.stderr)

    def test_ci_cli_init_workflow_generates_valid_github_actions_yaml(self):
        with tempfile.TemporaryDirectory() as tmp:
            wf_path = Path(tmp) / "leancat-audit.yml"
            proc = self.cmd("ci", "--init-workflow", wf_path)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertTrue(wf_path.is_file())
            yaml_text = wf_path.read_text(encoding="utf-8")
            self.assertIn("name:", yaml_text)
            self.assertIn("permissions:", yaml_text)
            self.assertIn("git+https://github.com/leancatharness/leancat.git", yaml_text)
            self.assertNotIn("pip install --upgrade .\n", yaml_text)
            self.assertIn("contents: read", yaml_text)
            self.assertIn("security-events: write", yaml_text)
            self.assertIn("upload-sarif", yaml_text)
            self.assertIn("leancat ci", yaml_text)

    def test_ci_helpers_should_fail_and_pr_comment_xss_escaping(self):
        fake_report = {
            "target": {
                "name": "repo`<script>alert(1)</script>",
                "framework": "native_solana",
                "languages": ["rust"],
            },
            "program_summary": {"framework": "native_solana"},
            "summary": {"total_findings": 1, "by_severity": {"high": 1}},
            "findings": [
                {
                    "id": "LC-001",
                    "rule_id": "SOL-029",
                    "severity": "high",
                    "title": "Missing discriminator",
                    "recommendation": "Verify <img src=x onerror=alert(1)> | discriminator",
                    "evidence": [{"file": "src/lib.rs", "line": 42}],
                }
            ],
            "aeneas_readiness": {"total_functions": 2, "ready_count": 1, "refactorable_count": 1},
        }
        self.assertTrue(should_fail_ci(fake_report, "high")[0])
        self.assertFalse(should_fail_ci(fake_report, "critical")[0])
        self.assertFalse(should_fail_ci(fake_report, "never")[0])

        md = render_pr_comment(
            fake_report,
            {"candidates": []},
            None,
            fail_on="high",
            failed=True,
            verify_error="Source drifted: <svg onload=alert(2)>",
        )
        # Dynamic backtick code fence prevents breaking out of target name code span
        self.assertIn("``repo`<script>alert(1)</script>``", md)
        # Prose & table cell HTML angle brackets and pipes are neutralized
        self.assertIn("&lt;img src=x onerror=alert(1)&gt;", md)
        self.assertIn("\\| discriminator", md)
        self.assertNotIn("<img ", md)
        self.assertIn("&lt;svg onload=alert(2)&gt;", md)
        self.assertNotIn("<svg ", md)
        self.assertIn("FAILED", md)

    def test_terminal_audit_pinocchio_and_ci_symlink_parent_rejection(self):
        # Default terminal audit mode must render cleanly without crashing (regression for reports.py)
        proc_vuln = self.cmd("audit", SOLANA_EVALS / "pinocchio-unchecked-vuln")
        self.assertEqual(proc_vuln.returncode, 0, proc_vuln.stderr)
        self.assertIn("SOL-031", proc_vuln.stdout)

        proc_fixed = self.cmd("audit", SOLANA_EVALS / "pinocchio-unchecked-fixed")
        self.assertEqual(proc_fixed.returncode, 0, proc_fixed.stderr)
        self.assertNotIn("SOL-031", proc_fixed.stdout)
        self.assertNotIn("SOL-027", proc_fixed.stdout)

        # CI gate & workflow init must reject ancestor symlink directories
        with tempfile.TemporaryDirectory() as tmp:
            real_dir = Path(tmp) / "real_dir"
            real_dir.mkdir()
            sym_dir = Path(tmp) / "sym_dir"
            sym_dir.symlink_to(real_dir)

            wf_proc = self.cmd("ci", "--init-workflow", sym_dir / "leancat-audit.yml")
            self.assertNotEqual(wf_proc.returncode, 0)
            self.assertFalse((real_dir / "leancat-audit.yml").exists())

            ci_proc = self.cmd(
                "ci",
                SOLANA_EVALS / "aeneas-core-math",
                "--out-dir",
                sym_dir / "sub",
            )
            self.assertNotEqual(ci_proc.returncode, 0)
            self.assertFalse((real_dir / "sub").exists())

    # ------------------------------------------------------------------
    # 7. `leancat aeneas` & `leancat doctor` CLI Subprocess Tests
    # ------------------------------------------------------------------
    def test_aeneas_cli_json_and_export_crate(self):
        with tempfile.TemporaryDirectory() as tmp:
            export_dir = Path(tmp) / "cli_aeneas_export"
            proc = self.cmd(
                "aeneas",
                SOLANA_EVALS / "aeneas-core-math",
                "--json",
                "--export-crate",
                export_dir,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["readiness"]["ready_count"], 3)
            self.assertEqual(payload["readiness"]["total_functions"], 3)
            self.assertIn("toolchain", payload)
            self.assertIn("export", payload)
            self.assertEqual(
                set(payload["export"]["exported_functions"]),
                {"compute_lp_shares", "compute_fee", "apply_withdrawal"},
            )
            self.assertTrue((export_dir / "src/lib.rs").is_file())
            self.assertTrue((export_dir / "Cargo.toml").is_file())

            rustc_bin = _find_rustc()
            if rustc_bin is not None:
                rlib_out = Path(tmp) / "libcli_exported.rlib"
                c_proc = subprocess.run(
                    [
                        rustc_bin,
                        "--crate-type",
                        "lib",
                        "--edition",
                        "2021",
                        str(export_dir / "src/lib.rs"),
                        "-o",
                        str(rlib_out),
                    ],
                    text=True,
                    capture_output=True,
                )
                self.assertEqual(c_proc.returncode, 0, c_proc.stderr)

    def test_doctor_includes_aeneas_toolchain_without_secrets(self):
        tc = detect_aeneas_toolchain()
        for tool in ("charon", "aeneas", "cargo", "rustc"):
            self.assertIn(tool, tc)
            self.assertIn("available", tc[tool])
        self.assertIn("ready_for_extraction", tc)

        doc = doctor_report()
        self.assertIn("aeneas", doc)
        proc = self.cmd("doctor", "--json")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        cli_doc = json.loads(proc.stdout)
        self.assertIn("aeneas", cli_doc)


if __name__ == "__main__":
    unittest.main()
