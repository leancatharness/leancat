"""End-to-end tests for LEAN CAT Solana Rust ingestion, auditing, FV proposals, and Lean 4 verification."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.audit import run_security_audit  # noqa: E402
from leancat.cli import _parse_console_command  # noqa: E402
from leancat.ingest import ingest_target, parse_github_target  # noqa: E402
from leancat.propose import build_fv_proposal, make_fv_approval, verify_fv_approval  # noqa: E402
from leancat.reports import render_markdown_report, render_sarif_report  # noqa: E402
from leancat.verify import audit_lean_source_safety, verify_proposal  # noqa: E402

SOLANA_EVALS = ROOT / "evals/solana"


class SolanaAuditAndVerifyTests(unittest.TestCase):
    def cmd(self, *parts):
        return subprocess.run(
            [sys.executable, str(ROOT / "leancat_cli.py"), *map(str, parts)],
            text=True,
            capture_output=True,
        )

    def test_github_url_parsing_variants(self):
        self.assertEqual(
            parse_github_target("https://github.com/leancatharness/leancat"),
            ("https://github.com/leancatharness/leancat.git", "leancatharness/leancat", None, None),
        )
        self.assertEqual(
            parse_github_target("https://github.com/Org/SolanaVault/tree/main/programs/vault"),
            ("https://github.com/Org/SolanaVault.git", "Org/SolanaVault", "main", "programs/vault"),
        )
        self.assertEqual(
            parse_github_target("git@github.com:Org/Vault.git@v1.2.0"),
            ("https://github.com/Org/Vault.git", "Org/Vault", "v1.2.0", None),
        )
        self.assertIsNone(parse_github_target("./local/path"))

    def test_console_command_preserves_argument_case(self):
        verb, arg = _parse_console_command("/OPEN https://github.com/leancatharness/MySolanaRepo")
        self.assertEqual(verb, "open")
        self.assertEqual(arg, "https://github.com/leancatharness/MySolanaRepo")

    def test_paired_solana_benchmark_recall_and_zero_false_positives(self):
        expectations = [
            ("vault-auth-vuln", {"SOL-003"}),
            ("vault-auth-fixed", set()),
            ("vault-aliasing-vuln", {"SOL-004", "SOL-008"}),
            ("vault-aliasing-fixed", set()),
            ("pda-escrow-vuln", {"SOL-005", "SOL-006"}),
            ("pda-escrow-fixed", set()),
            ("staking-math-vuln", {"SOL-008", "SOL-009", "SOL-010"}),
            ("staking-math-fixed", set()),
            ("limit-vacuous-vuln", {"SOL-012"}),
            ("limit-vacuous-fixed", set()),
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

    def test_anchor_limit_clean_audit_and_live_lean4_verification(self):
        ws = ingest_target([str(ROOT / "examples/anchor-limit")])
        report, ir = run_security_audit(ws, allow_model_input=False)
        self.assertEqual(report["summary"]["total_findings"], 0)
        self.assertEqual(report["spec_source"], "user_supplied")

        proposal = build_fv_proposal(report, ir)
        self.assertEqual(proposal["format"], "leancat.fv-plan.v1")
        self.assertGreaterEqual(len(proposal["candidates"]), 1)

        approval = make_fv_approval(proposal)
        result = verify_proposal(proposal, approval, ws.file_hashes)
        self.assertEqual(result["format"], "leancat.verify-result.v1")
        self.assertEqual(result["implementation_link"], "abstract_model_synthesized_from_ir")
        statuses = {r["theorem"].split(".")[-1]: r["status"] for r in result["results"]}
        self.assertEqual(statuses.get("set_limit_only_authority"), "proved")
        self.assertEqual(statuses.get("set_limit_stores_bounded_value"), "proved")
        self.assertEqual(statuses.get("set_limit_eligible_succeeds"), "proved")

    def test_live_lean4_distinguishes_vulnerable_vs_fixed_solana_programs(self):
        # 1. Vault authorization: vulnerable proves counterexample, fixed proves safety + progress
        ws_vuln = ingest_target([str(SOLANA_EVALS / "vault-auth-vuln")])
        rep_v, ir_v = run_security_audit(ws_vuln)
        prop_v = build_fv_proposal(rep_v, ir_v)
        res_v = verify_proposal(prop_v, make_fv_approval(prop_v), ws_vuln.file_hashes)
        self.assertTrue(any(r["status"] == "disproved_in_model" for r in res_v["results"]))

        ws_fix = ingest_target([str(SOLANA_EVALS / "vault-auth-fixed")])
        rep_f, ir_f = run_security_audit(ws_fix)
        prop_f = build_fv_proposal(rep_f, ir_f)
        res_f = verify_proposal(prop_f, make_fv_approval(prop_f), ws_fix.file_hashes)
        self.assertTrue(all(r["status"] == "proved" for r in res_f["results"]))

        # 2. Transfer aliasing conservation: vulnerable proves inflation, fixed proves a' + b' = a + b
        ws_av = ingest_target([str(SOLANA_EVALS / "vault-aliasing-vuln")])
        rep_av, ir_av = run_security_audit(ws_av)
        prop_av = build_fv_proposal(rep_av, ir_av)
        res_av = verify_proposal(prop_av, make_fv_approval(prop_av), ws_av.file_hashes)
        self.assertTrue(any("aliasing_inflates_balance" in r["theorem"] for r in res_av["results"]))

        ws_af = ingest_target([str(SOLANA_EVALS / "vault-aliasing-fixed")])
        rep_af, ir_af = run_security_audit(ws_af)
        prop_af = build_fv_proposal(rep_af, ir_af)
        res_af = verify_proposal(prop_af, make_fv_approval(prop_af), ws_af.file_hashes)
        self.assertTrue(
            any(
                "conserves_total" in r["theorem"] and r["status"] == "proved"
                for r in res_af["results"]
            )
        )

        # 3. Vacuous handler: proves authorization is vacuous AND missing_progress counterexample
        ws_vac = ingest_target([str(SOLANA_EVALS / "limit-vacuous-vuln")])
        rep_vac, ir_vac = run_security_audit(ws_vac)
        prop_vac = build_fv_proposal(rep_vac, ir_vac)
        res_vac = verify_proposal(prop_vac, make_fv_approval(prop_vac), ws_vac.file_hashes)
        names = {r["theorem"].split(".")[-1] for r in res_vac["results"]}
        self.assertIn("set_limit_auth_vacuous", names)
        self.assertIn("set_limit_missing_progress", names)

    def test_pure_math_tagged_as_aeneas_candidate(self):
        ws = ingest_target([str(SOLANA_EVALS / "staking-math-fixed")])
        report, ir = run_security_audit(ws)
        proposal = build_fv_proposal(report, ir)
        self.assertEqual(len(proposal["candidates"]), 1)
        self.assertEqual(proposal["candidates"][0]["verification_tier"], "aeneas_rust_core_candidate")

    def test_fv_approval_blocks_tampering_and_source_drift(self):
        ws = ingest_target([str(ROOT / "examples/anchor-limit")])
        report, ir = run_security_audit(ws)
        proposal = build_fv_proposal(report, ir)
        approval = make_fv_approval(proposal)
        self.assertEqual(verify_fv_approval(proposal, approval, ws.file_hashes), [c["id"] for c in proposal["candidates"]])

        drifted = dict(ws.file_hashes)
        drifted["src/lib.rs"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "source files changed"):
            verify_fv_approval(proposal, approval, drifted)

        with self.assertRaisesRegex(ValueError, "forbidden sorry"):
            audit_lean_source_safety("theorem bad : False := by sorry")

    def test_cli_end_to_end_audit_approve_verify_and_reports(self):
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "dossier"
            run_audit = self.cmd("audit", SOLANA_EVALS / "vault-auth-vuln", "--out-dir", out_dir, "--format", "json")
            self.assertEqual(run_audit.returncode, 0, run_audit.stderr)
            self.assertTrue((out_dir / "REPORT.md").is_file())
            self.assertTrue((out_dir / "report.sarif").is_file())
            self.assertTrue((out_dir / "audit.json").is_file())
            self.assertTrue((out_dir / "proposal.json").is_file())

            sarif = json.loads((out_dir / "report.sarif").read_text())
            self.assertEqual(sarif["version"], "2.1.0")
            self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 1)

            proposal = json.loads((out_dir / "proposal.json").read_text())
            approval_path = out_dir / "approval.json"
            run_approve = self.cmd(
                "approve-fv",
                out_dir / "proposal.json",
                SOLANA_EVALS / "vault-auth-vuln",
                "--digest",
                proposal["proposal_sha256"],
                "--out",
                approval_path,
            )
            self.assertEqual(run_approve.returncode, 0, run_approve.stderr)

            lean_file = out_dir / "Model.lean"
            result_file = out_dir / "verify.json"
            run_verify = self.cmd(
                "verify",
                out_dir / "proposal.json",
                approval_path,
                SOLANA_EVALS / "vault-auth-vuln",
                "--lean-out",
                lean_file,
                "--out",
                result_file,
                "--json",
            )
            self.assertEqual(run_verify.returncode, 0, run_verify.stderr)
            self.assertTrue(lean_file.is_file())
            v_res = json.loads(result_file.read_text())
            self.assertEqual(v_res["format"], "leancat.verify-result.v1")

            md = render_markdown_report(
                json.loads((out_dir / "audit.json").read_text()),
                proposal,
                v_res,
            )
            self.assertIn("SOL-003", md)
            self.assertIn("Lean 4 Verification Results", md)
            self.assertIsInstance(render_sarif_report(json.loads((out_dir / "audit.json").read_text())), dict)

    def test_lean4_repo_ingestion_audit_and_live_verification(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
            (root / "lakefile.toml").write_text('name = "demo"\n[[require]]\nname = "lean-solana-kit"\n')
            (root / "Bad.lean").write_text(
                "axiom trusted_oracle : Nat -> Prop\n"
                "partial def loop (n : Nat) : Nat := loop (n + 1)\n"
                "theorem unproved : True := by sorry\n"
                "theorem fast : 1 + 1 = 2 := by native_decide\n"
            )
            ws = ingest_target([str(root)])
            self.assertEqual(ws.languages, ["lean4"])
            report, ir = run_security_audit(ws)
            rules = {f["rule_id"] for f in report["findings"]}
            self.assertTrue({"LEAN-001", "LEAN-002", "LEAN-003", "LEAN-004", "LEAN-006"}.issubset(rules))
            self.assertTrue(report["lean_summary"]["uses_lean_svm"])

            proposal = build_fv_proposal(report, ir)
            self.assertGreaterEqual(len(proposal["candidates"]), 1)
            res = verify_proposal(proposal, make_fv_approval(proposal), ws.file_hashes)
            self.assertTrue(any(r["status"] == "disproved_in_model" for r in res["results"]))

        # Clean Lean 4 repo (built-in examples/vault)
        ws_clean = ingest_target([str(ROOT / "examples/vault")])
        self.assertEqual(ws_clean.languages, ["lean4"])
        rep_clean, ir_clean = run_security_audit(ws_clean)
        self.assertEqual(rep_clean["summary"]["total_findings"], 0)
        prop_clean = build_fv_proposal(rep_clean, ir_clean)
        res_clean = verify_proposal(prop_clean, make_fv_approval(prop_clean), ws_clean.file_hashes)
        self.assertTrue(all(r["status"] == "proved" for r in res_clean["results"]))

        # Regression: method call `s.guard.admit ...` must NOT trigger LEAN-001 (admit tactic)
        with tempfile.TemporaryDirectory() as tmp2:
            r2 = Path(tmp2)
            (r2 / "RunVote.lean").write_text(
                "def step (s : Nat) : Nat :=\n"
                "  let (g, ok) := s.guard.admit ⟨a.kind, a.slot, a.id⟩\n"
                "  g\n"
            )
            ws_vote = ingest_target([str(r2)])
            rep_vote, _ = run_security_audit(ws_vote)
            self.assertNotIn("LEAN-001", {f["rule_id"] for f in rep_vote["findings"]})


if __name__ == "__main__":
    unittest.main()
