"""Comprehensive audit-firm test suite for LEAN CAT deep detectors, multi-pass skeptic LLM audit,
attack-surface matrix, readiness grading, HTML/MD/SARIF dossiers, and Lean 4 verification."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.audit import run_security_audit  # noqa: E402
from leancat.html_report import render_html_report  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402
from leancat.propose import build_fv_proposal, make_fv_approval  # noqa: E402
from leancat.providers import ProviderResponse  # noqa: E402
from leancat.reports import render_markdown_report, render_sarif_report  # noqa: E402
from leancat.verify import verify_proposal  # noqa: E402

SOLANA_EVALS = ROOT / "evals/solana"


class AuditFirmSuiteTests(unittest.TestCase):
    def cmd(self, *parts):
        return subprocess.run(
            [sys.executable, str(ROOT / "leancat_cli.py"), *map(str, parts)],
            text=True,
            capture_output=True,
        )

    def test_six_new_paired_solana_benchmarks_full_recall_and_zero_false_positives(self):
        expectations = [
            ("cpi-reload-vuln", {"SOL-017"}),
            ("cpi-reload-fixed", set()),
            ("precision-div-vuln", {"SOL-019"}),
            ("precision-div-fixed", set()),
            ("share-inflation-vuln", {"SOL-020"}),
            ("share-inflation-fixed", set()),
            ("oracle-slippage-vuln", {"SOL-021", "SOL-023"}),
            ("oracle-slippage-fixed", set()),
            ("token2022-fee-vuln", {"SOL-022"}),
            ("token2022-fee-fixed", set()),
            ("pause-gap-vuln", {"SOL-024", "SOL-025"}),
            ("pause-gap-fixed", set()),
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
                    self.assertEqual(report["readiness"]["grade"], "PASS_STATIC_GATE")
                    self.assertEqual(report["readiness"]["risk_score"], 0)

    def test_attack_surface_readiness_grading_and_remediation_roadmap(self):
        # 1. Critical finding -> BLOCK_MAINNET + P0 roadmap bucket
        ws_crit = ingest_target([str(SOLANA_EVALS / "vault-auth-vuln")])
        rep_crit, _ = run_security_audit(ws_crit, allow_model_input=False)
        self.assertEqual(rep_crit["readiness"]["grade"], "BLOCK_MAINNET")
        self.assertGreater(rep_crit["readiness"]["risk_score"], 0)
        self.assertLessEqual(rep_crit["readiness"]["risk_score"], 100)
        self.assertTrue(rep_crit["readiness"]["rationale"])
        self.assertGreaterEqual(len(rep_crit["remediation_roadmap"]["p0_before_mainnet"]), 1)

        # 2. Cross-instruction pause gap + single-step authority -> P0 + P1 buckets + state_mutations gap
        ws_pause = ingest_target([str(SOLANA_EVALS / "pause-gap-vuln")])
        rep_pause, _ = run_security_audit(ws_pause, allow_model_input=False)
        self.assertEqual(rep_pause["readiness"]["grade"], "NEEDS_REMEDIATION")
        surface = rep_pause["attack_surface"]
        ix_by_name = {ix["name"]: ix for ix in surface["instructions"]}
        self.assertTrue({"deposit", "withdraw", "set_authority"}.issubset(ix_by_name))
        self.assertIn("owner", ix_by_name["withdraw"]["signers"])
        self.assertIn("pool", ix_by_name["withdraw"]["mut_accounts"])
        self.assertTrue(ix_by_name["withdraw"]["finding_ids"])
        self.assertEqual(ix_by_name["withdraw"]["risk"], "high")

        self.assertTrue(
            any(
                sm["state"] == "LendingPool" and sm["has_pause_guard_gap"]
                for sm in surface["state_mutations"]
            ),
            f"Expected pause guard gap on LendingPool, got {surface['state_mutations']}",
        )
        roadmap = rep_pause["remediation_roadmap"]
        p0_rules = {item["rule_id"] for item in roadmap["p0_before_mainnet"]}
        p1_rules = {item["rule_id"] for item in roadmap["p1_high_priority"]}
        self.assertIn("SOL-025", p0_rules)
        self.assertIn("SOL-024", p1_rules)
        self.assertEqual(roadmap["p2_hardening"], [])

        # 3. CPI handler privilege summary
        ws_cpi = ingest_target([str(SOLANA_EVALS / "cpi-reload-vuln")])
        rep_cpi, _ = run_security_audit(ws_cpi, allow_model_input=False)
        priv = rep_cpi["attack_surface"]["privilege_summary"]
        self.assertEqual(priv["total_instructions"], 1)
        self.assertGreaterEqual(priv["cpi_instructions"], 1)
        self.assertTrue(rep_cpi["attack_surface"]["instructions"][0]["cpis"])

        # 4. Clean fixed program -> PASS_STATIC_GATE + empty roadmap buckets
        ws_clean = ingest_target([str(SOLANA_EVALS / "pause-gap-fixed")])
        rep_clean, _ = run_security_audit(ws_clean, allow_model_input=False)
        self.assertEqual(rep_clean["readiness"]["grade"], "PASS_STATIC_GATE")
        self.assertEqual(rep_clean["readiness"]["risk_score"], 0)
        self.assertEqual(rep_clean["remediation_roadmap"]["p0_before_mainnet"], [])
        self.assertEqual(rep_clean["remediation_roadmap"]["p1_high_priority"], [])
        self.assertEqual(rep_clean["remediation_roadmap"]["p2_hardening"], [])
        self.assertFalse(
            any(sm["has_pause_guard_gap"] for sm in rep_clean["attack_surface"]["state_mutations"])
        )

    def test_multipass_llm_audit_skeptic_prunes_rejected_and_preserves_confirmed(self):
        ws = ingest_target([str(SOLANA_EVALS / "pause-gap-fixed")])
        call_log = []

        def fake_llm(prompt, schema, *, provider=None, model=None, timeout=180):
            call_log.append(prompt)
            if '"specialist": "access_control_cpi"' in prompt:
                return ProviderResponse(
                    "openai",
                    "mock-auditor",
                    {
                        "inferred_spec": [
                            "deposit and withdraw both enforce !pool.paused before mutating liquidity."
                        ],
                        "findings": [
                            {
                                "title": "False positive: missing signer on deposit",
                                "severity": "critical",
                                "category": "Access Control",
                                "confidence": "medium",
                                "summary": "Claimed deposit lacks a signer check.",
                                "root_cause": "Misread PoolAction accounts struct.",
                                "attack_scenario": "Unauthenticated deposit.",
                                "recommendation": "Add Signer.",
                                "fv_recommendation": "patch_only",
                                "fv_rationale": "Anchor constraint.",
                                "evidence": [{"file": "src/lib.rs", "line": 7}],
                            },
                            {
                                "title": "Pending authority overwrite race before acceptance",
                                "severity": "medium",
                                "category": "Governance Lifecycle",
                                "confidence": "high",
                                "summary": "Repeated propose_authority calls overwrite pending_authority without cooldown.",
                                "root_cause": "propose_authority has no timelock or event emission.",
                                "attack_scenario": "Compromised multisig member races pending_authority updates.",
                                "recommendation": "Emit an authority-proposal event and optional timelock.",
                                "fv_recommendation": "verify_in_lean",
                                "fv_rationale": "Model two-step governance state machine in Lean 4.",
                                "evidence": [{"file": "src/lib.rs", "line": 39}],
                            },
                        ],
                    },
                )
            if '"specialist": "defi_economics_liveness"' in prompt:
                return ProviderResponse(
                    "openai",
                    "mock-auditor",
                    {
                        "inferred_spec": [
                            "Two-step authority transfer requires explicit accept_authority signature."
                        ],
                        "findings": [
                            {
                                "title": "Zero-amount deposit event spam",
                                "severity": "high",
                                "category": "Liveness / Griefing",
                                "confidence": "high",
                                "summary": "deposit allows amount == 0 no-op transactions.",
                                "root_cause": "No require!(amount > 0) guard.",
                                "attack_scenario": "Indexer log noise from zero-amount calls.",
                                "recommendation": "Add require!(amount > 0, PoolError::ZeroAmount).",
                                "fv_recommendation": "patch_only",
                                "fv_rationale": "Simple input guard.",
                                "evidence": [{"file": "src/lib.rs", "line": 10}],
                            }
                        ],
                    },
                )
            if '"specialist": "adversarial_skeptic"' in prompt:
                return ProviderResponse(
                    "openai",
                    "mock-auditor",
                    {
                        "reviews": [
                            {
                                "candidate_index": 0,
                                "verdict": "rejected",
                                "adjusted_severity": "info",
                                "skeptic_note": "PoolAction clearly declares `pub owner: Signer<'info>` with `has_one = owner`.",
                            },
                            {
                                "candidate_index": 1,
                                "verdict": "confirmed",
                                "adjusted_severity": "medium",
                                "skeptic_note": "Verified line 39 overwrites pending_authority immediately without event/timelock.",
                            },
                            {
                                "candidate_index": 2,
                                "verdict": "downgraded",
                                "adjusted_severity": "low",
                                "skeptic_note": "Zero-amount deposit cannot steal funds; downgraded from high to low.",
                            },
                        ]
                    },
                )
            raise AssertionError(f"Unexpected LLM prompt: {prompt[:160]}")

        with mock.patch("leancat.providers.call_structured_llm", side_effect=fake_llm):
            report, _ = run_security_audit(
                ws,
                allow_model_input=True,
                provider="openai",
                model="mock-auditor",
            )

        self.assertEqual(len(call_log), 3)
        self.assertTrue(report["llm"]["enabled"])
        self.assertEqual(report["llm"]["provider"], "openai")
        self.assertEqual(report["llm"]["model"], "mock-auditor")

        passes = report["llm"]["passes"]
        self.assertEqual(
            passes["specialists_run"],
            ["access_control_cpi", "defi_economics_liveness", "adversarial_skeptic"],
        )
        self.assertEqual(passes["candidates_proposed"], 3)
        self.assertEqual(passes["skeptic_confirmed"], 1)
        self.assertEqual(passes["skeptic_downgraded"], 1)
        self.assertEqual(passes["skeptic_rejected"], 1)

        titles = [f["title"] for f in report["findings"]]
        self.assertNotIn("False positive: missing signer on deposit", titles)
        self.assertIn("Pending authority overwrite race before acceptance", titles)
        self.assertIn("Zero-amount deposit event spam", titles)

        by_title = {f["title"]: f for f in report["findings"]}
        confirmed = by_title["Pending authority overwrite race before acceptance"]
        downgraded = by_title["Zero-amount deposit event spam"]
        self.assertEqual(confirmed["severity"], "medium")
        self.assertEqual(confirmed["skeptic_verdict"], "confirmed")
        self.assertIn("overwrites pending_authority", confirmed["skeptic_note"])
        self.assertEqual(downgraded["severity"], "low")
        self.assertEqual(downgraded["skeptic_verdict"], "downgraded")
        self.assertIn("cannot steal funds", downgraded["skeptic_note"])

        # Markdown and HTML renderers should include the Multi-Pass Skeptic summary
        md = render_markdown_report(report)
        self.assertIn("LLM Multi-Pass Adversarial Skeptic Summary", md)
        self.assertIn("Rejected (Pruned):** 1", md)
        html_doc = render_html_report(report)
        self.assertIn("adversarial_skeptic", html_doc)

    def test_html_xss_escaping_upgraded_markdown_sarif_and_cli_out_dir(self):
        ws = ingest_target([str(SOLANA_EVALS / "pause-gap-vuln")])
        report, ir = run_security_audit(ws, allow_model_input=False)
        proposal = build_fv_proposal(report, ir)
        verify_res = verify_proposal(proposal, make_fv_approval(proposal), ws.file_hashes)

        # Inject hostile XSS strings into untrusted repo-controlled fields
        xss_report = json.loads(json.dumps(report))
        xss_payload = '<script>alert("xss")</script>'
        img_payload = '<img src=x onerror=alert(2)>'
        xss_report["target"]["name"] = f"evil-repo-{xss_payload}"
        xss_report["findings"][0]["title"] = f"Injected {img_payload}"
        xss_report["findings"][0]["evidence"][0]["snippet"] = f"let x = {xss_payload};"

        html_doc = render_html_report(xss_report, proposal, verify_res)
        self.assertTrue(html_doc.startswith("<!DOCTYPE html>"))
        # Must NOT contain raw unescaped payloads or external CDNs
        self.assertNotIn(xss_payload, html_doc)
        self.assertNotIn(img_payload, html_doc)
        self.assertNotIn("https://cdn", html_doc)
        self.assertNotIn("<script src=", html_doc)
        self.assertNotIn('<link rel="stylesheet" href=', html_doc)
        # Escaped versions MUST appear safely
        self.assertIn("&lt;script&gt;alert(&quot;xss&quot;)&lt;/script&gt;", html_doc)
        self.assertIn("&lt;img src=x onerror=alert(2)&gt;", html_doc)
        # Required audit-firm sections MUST be present
        self.assertIn("NEEDS_REMEDIATION", html_doc)
        self.assertIn('data-readiness-grade="NEEDS_REMEDIATION"', html_doc)
        self.assertIn("Attack-Surface &amp; Privilege Matrix", html_doc)
        self.assertIn("Prioritized Remediation Roadmap", html_doc)
        self.assertIn("Proposed Lean 4 Verification Plan", html_doc)
        self.assertIn("Lean 4 Machine-Checked Verification Results", html_doc)
        self.assertIn("SOL-025", html_doc)

        # Upgraded Markdown report sections
        md = render_markdown_report(report, proposal, verify_res)
        self.assertIn("Audit Readiness:", md)
        self.assertIn("NEEDS_REMEDIATION", md)
        self.assertIn("Attack-Surface & Privilege Matrix", md)
        self.assertIn("Cross-Instruction State Mutations", md)
        self.assertIn("Prioritized Remediation Roadmap", md)
        self.assertIn("Lean 4 Verification Results", md)
        self.assertIn("SOL-025", md)

        # SARIF 2.1.0 output validation
        sarif = render_sarif_report(report)
        self.assertEqual(sarif["version"], "2.1.0")
        rule_ids = {r["id"] for r in sarif["runs"][0]["tool"]["driver"]["rules"]}
        result_rules = {r["ruleId"] for r in sarif["runs"][0]["results"]}
        self.assertTrue({"SOL-024", "SOL-025"}.issubset(rule_ids))
        self.assertTrue({"SOL-024", "SOL-025"}.issubset(result_rules))

        # CLI --out-dir generates report.html + --format html outputs HTML directly
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "dossier"
            res = self.cmd("audit", SOLANA_EVALS / "pause-gap-vuln", "--out-dir", out_dir, "--format", "html")
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("<!DOCTYPE html>", res.stdout)
            for fname in ("report.html", "REPORT.md", "report.sarif", "audit.json", "proposal.json"):
                self.assertTrue((out_dir / fname).is_file(), f"Missing {fname} in --out-dir")
            html_file = (out_dir / "report.html").read_text(encoding="utf-8")
            self.assertIn("Attack-Surface &amp; Privilege Matrix", html_file)

    def test_distinct_lean4_theorems_for_fv001_vs_fv002_lean_svm_boundary_zero_sorry(self):
        # 1. Clean Lean-SVM repo: FV-001 (lean_repo_audit) vs FV-002 (lean_svm_boundary)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (root / "lakefile.toml").write_text(
                'name = "clean_svm"\n[[require]]\nname = "lean-solana-kit"\n',
                encoding="utf-8",
            )
            (root / "Program.lean").write_text(
                "def step (x : Nat) : Nat := x + 1\n"
                "theorem step_increases (x : Nat) : step x = x + 1 := rfl\n"
                "#print axioms step_increases\n",
                encoding="utf-8",
            )
            ws = ingest_target([str(root)])
            report, ir = run_security_audit(ws, allow_model_input=False)
            self.assertEqual(report["summary"]["total_findings"], 0)
            self.assertTrue(report["lean_summary"]["uses_lean_svm"])

            proposal = build_fv_proposal(report, ir)
            by_id = {c["id"]: c for c in proposal["candidates"]}
            self.assertIn("FV-001", by_id)
            self.assertIn("FV-002", by_id)
            self.assertEqual(by_id["FV-001"]["model_spec"]["kind"], "lean_repo_audit")
            self.assertEqual(by_id["FV-002"]["model_spec"]["kind"], "lean_svm_boundary")

            v_res = verify_proposal(proposal, make_fv_approval(proposal), ws.file_hashes)
            fv1_theorems = {r["theorem"] for r in v_res["results"] if r["candidate_id"] == "FV-001"}
            fv2_theorems = {r["theorem"] for r in v_res["results"] if r["candidate_id"] == "FV-002"}
            self.assertTrue(fv1_theorems, "FV-001 emitted no theorems")
            self.assertTrue(fv2_theorems, "FV-002 emitted no theorems")
            self.assertTrue(
                fv1_theorems.isdisjoint(fv2_theorems),
                f"FV-001 and FV-002 emitted overlapping theorems: {fv1_theorems & fv2_theorems}",
            )
            for item in v_res["results"]:
                self.assertEqual(item["status"], "proved", f"Expected proved for {item}")
                self.assertNotIn("sorryAx", item["axioms"])

        # 2. Flawed Lean-SVM repo (partial def + missing #print axioms) -> FV-002 disproved_in_model, still zero sorryAx
        with tempfile.TemporaryDirectory() as tmp2:
            root2 = Path(tmp2)
            (root2 / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (root2 / "lakefile.toml").write_text(
                'name = "flawed_svm"\n[[require]]\nname = "lean-solana-kit"\n',
                encoding="utf-8",
            )
            (root2 / "Flawed.lean").write_text(
                "partial def spin (n : Nat) : Nat := spin (n + 1)\n"
                "theorem trivial_ok : 1 + 1 = 2 := rfl\n",
                encoding="utf-8",
            )
            ws2 = ingest_target([str(root2)])
            rep2, ir2 = run_security_audit(ws2, allow_model_input=False)
            prop2 = build_fv_proposal(rep2, ir2)
            v_res2 = verify_proposal(prop2, make_fv_approval(prop2), ws2.file_hashes)
            fv1_t2 = {r["theorem"] for r in v_res2["results"] if r["candidate_id"] == "FV-001"}
            fv2_t2 = {r["theorem"] for r in v_res2["results"] if r["candidate_id"] == "FV-002"}
            self.assertTrue(fv1_t2.isdisjoint(fv2_t2))
            fv2_results = [r for r in v_res2["results"] if r["candidate_id"] == "FV-002"]
            self.assertTrue(
                any(r["status"] == "disproved_in_model" for r in fv2_results),
                f"Expected disproved_in_model in FV-002 for partial def/hygiene gap, got {fv2_results}",
            )
            for item in v_res2["results"]:
                self.assertNotIn("sorryAx", item["axioms"])

    def test_new_defi_findings_emit_live_lean4_counterexamples_with_zero_sorry(self):
        defi_cases = [
            ("precision-div-vuln", "div_before_mul_precision"),
            ("share-inflation-vuln", "share_inflation_guard"),
            ("token2022-fee-vuln", "token2022_fee_conservation"),
            ("pause-gap-vuln", "cross_instruction_pause"),
        ]
        for case_name, expected_kind in defi_cases:
            with self.subTest(case=case_name, kind=expected_kind):
                ws = ingest_target([str(SOLANA_EVALS / case_name)])
                rep, ir = run_security_audit(ws, allow_model_input=False)
                prop = build_fv_proposal(rep, ir)
                kinds = {c["model_spec"]["kind"] for c in prop["candidates"]}
                self.assertIn(expected_kind, kinds, f"{case_name}: expected {expected_kind} in {kinds}")
                v_res = verify_proposal(prop, make_fv_approval(prop), ws.file_hashes)
                self.assertTrue(v_res["results"])
                self.assertTrue(
                    any(r["status"] == "disproved_in_model" for r in v_res["results"]),
                    f"{case_name}: expected disproved_in_model counterexample, got {v_res['results']}",
                )
                for r in v_res["results"]:
                    self.assertNotIn("sorryAx", r["axioms"])


if __name__ == "__main__":
    unittest.main()
