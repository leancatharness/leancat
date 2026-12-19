"""Comprehensive test suite for LEAN CAT Rattle-inspired inline contracts,
`.verdict.axioms` trust receipts, per-goal Lean 4 proof repair (`--only`),
and CLI/CI/report integration:

1. Inline `/// @leancat` contract parsing (`requires`, `ensures`, `invariant`, `total`),
   ignoring ordinary doc comments and returning `[]` on unannotated repos (`examples/anchor-limit`).
2. `CONTRACT-001` / `CONTRACT-002` / `CONTRACT-003` detection on `vault-contract-broken`
   (and `@leancat total` on vacuous / unbounded-loop handlers) plus 0 findings on `vault-contract-valid`.
3. Live Lean 4 verification of `vault-contract-valid` -> `VERIFIED_NO_SORRY` with 0 `sorryAx`,
   complete `.verdict.axioms` receipt (`FORMAT`, `[THEOREMS]`, `[EXTERNAL_TRUST_BOUNDARY]`,
   `[NOT_CLAIMED]`), `vault-contract-broken` -> `COUNTEREXAMPLE_PROVED`, and symlink rejection
   on `write_verdict_axioms`.
4. `parse_lean_goals(...)` unit test on real Lean 4 `unsolved goals` output + live Lean 4
   `run_lean_proof_repair(..., only_theorems=[...])` verifying attempt 1 goal extraction feeds
   structured goals into attempt 2 -> `status == "proved"`, `goal_trace` populated, `attempts == 2`,
   0 `sorryAx`, while rejecting `#eval` / `variable` / `sorry`.
5. CLI integration: `leancat contracts ... --json`, `leancat verify ... --verdict-out ... --only ...`,
   `leancat ci` writing `leancat.verdict.axioms`, `REPORT.md` / `report.html` inline contract
   rendering & XSS escaping, and SARIF `contract` tags.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, List, Optional
from unittest import mock

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.analyze.contracts import (  # noqa: E402
    check_contract_alignment,
    compile_contract_to_lean_spec,
    parse_leancat_contracts,
)
from leancat.analyze.rust_parser import parse_program_ir  # noqa: E402
from leancat.audit import run_security_audit  # noqa: E402
from leancat.config import BASE_URL_ENV_VARS, PROVIDER_ENV_VARS  # noqa: E402
from leancat.harness import parse_lean_goals, run_lean_proof_repair  # noqa: E402
from leancat.html_report import render_html_report  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402
from leancat.propose import build_fv_proposal, make_fv_approval  # noqa: E402
from leancat.providers import ProviderResponse  # noqa: E402
from leancat.reports import render_markdown_report, render_sarif_report  # noqa: E402
from leancat.verdict import (  # noqa: E402
    VERDICT_FORMAT,
    classify_verdict,
    render_verdict_axioms,
    write_verdict_axioms,
)
from leancat.verify import ALLOWED_AXIOMS, verify_proposal  # noqa: E402

CONTRACTS_EVALS = ROOT / "evals/solana/contracts"
VAULT_VALID = CONTRACTS_EVALS / "vault-contract-valid"
VAULT_BROKEN = CONTRACTS_EVALS / "vault-contract-broken"
ANCHOR_LIMIT = ROOT / "examples/anchor-limit"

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
    env = dict(os.environ)
    for key in _ALL_PROVIDER_ENV_KEYS:
        env.pop(key, None)
    env["LEANCAT_CONFIG"] = str(config_file)
    if extra:
        env.update(extra)
    return env


class RattleContractsTests(unittest.TestCase):
    def cmd(
        self,
        *parts: Any,
        input_text: Optional[str] = None,
        env: Optional[Dict[str, str]] = None,
    ) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(ROOT / "leancat_cli.py"), *map(str, parts)],
            input=input_text,
            text=True,
            capture_output=True,
            env=env,
        )

    # ------------------------------------------------------------------
    # 1. Inline `/// @leancat` Contract Parsing
    # ------------------------------------------------------------------
    def test_inline_contract_parsing_all_clauses_and_unannotated_empty(self) -> None:
        self.assertTrue(VAULT_VALID.is_dir(), f"missing benchmark dir: {VAULT_VALID}")
        ws = ingest_target([str(VAULT_VALID)])
        try:
            ir = parse_program_ir(ws.rust_files)
            contracts = parse_leancat_contracts(ir)
            specs = [compile_contract_to_lean_spec(c, ir) for c in contracts]
        finally:
            ws.cleanup()

        by_name = {c.target_name: c for c in contracts}
        self.assertEqual(set(by_name.keys()), {"withdraw", "set_max_limit", "Vault"})

        # withdraw: requires + ensures + total, regular doc comment ignored
        w = by_name["withdraw"]
        self.assertEqual(w.target_kind, "instruction")
        self.assertTrue(w.is_total)
        self.assertEqual([cl.expr for cl in w.requires], ["owner == vault.owner"])
        self.assertEqual(
            [cl.expr for cl in w.ensures],
            ["vault'.balance == vault.balance - amount"],
        )
        self.assertEqual(w.invariants, [])

        # set_max_limit: requires + ensures range + total
        sml = by_name["set_max_limit"]
        self.assertEqual(sml.target_kind, "instruction")
        self.assertTrue(sml.is_total)
        self.assertEqual([cl.expr for cl in sml.requires], ["owner == vault.owner"])
        self.assertEqual(
            [cl.expr for cl in sml.ensures],
            ["1 <= vault'.max_limit && vault'.max_limit <= 10000"],
        )

        # Vault state struct: invariant only, regular doc comment ignored
        v = by_name["Vault"]
        self.assertEqual(v.target_kind, "state_struct")
        self.assertFalse(v.is_total)
        self.assertEqual(v.requires, [])
        self.assertEqual(v.ensures, [])
        self.assertEqual(
            [cl.expr for cl in v.invariants],
            ["1 <= vault.max_limit && vault.max_limit <= 10000"],
        )

        # Verify compiled Lean specs have zero hallucinated defaults and sanitized identifiers
        specs_by_target = {s["target_name"]: s for s in specs}
        self.assertIsNone(specs_by_target["withdraw"]["bounds"])
        self.assertTrue(specs_by_target["withdraw"]["has_balance_sub"])
        self.assertTrue(specs_by_target["withdraw"]["uses_checked_math"])
        self.assertEqual(specs_by_target["set_max_limit"]["bounds"], (1, 10000))
        self.assertTrue(specs_by_target["set_max_limit"]["has_range_guard"])
        # Reserved Lean identifier `Vault` must be sanitized
        self.assertEqual(specs_by_target["Vault"]["fn_name"], "fn_Vault")
        self.assertIn("theorem fn_Vault_invariant", specs_by_target["Vault"]["lean_signature"])

        # Ordinary doc comments (`///`, `////`, `//`, `//!`) without `@leancat` return []
        plain_rs = """
        use anchor_lang::prelude::*;
        //! Module doc comment
        //// Not a doc comment @leancat total
        // Regular line comment @leancat requires { owner == vault.owner }
        #[program]
        pub mod plain {
            use super::*;
            /// Regular doc comment mentioning requirements without the directive.
            pub fn ping(_ctx: Context<Ping>) -> Result<()> {
                Ok(())
            }
        }
        #[derive(Accounts)]
        pub struct Ping<'info> {
            pub payer: Signer<'info>,
        }
        """
        plain_ir = parse_program_ir({"src/lib.rs": plain_rs})
        self.assertEqual(parse_leancat_contracts(plain_ir), [])

        # Unannotated real repo (`examples/anchor-limit`) returns [] contracts & 0 CONTRACT-* findings
        ws_limit = ingest_target([str(ANCHOR_LIMIT)])
        try:
            limit_ir = parse_program_ir(ws_limit.rust_files)
            self.assertEqual(parse_leancat_contracts(limit_ir), [])
            limit_rep, _ = run_security_audit(ws_limit, allow_model_input=False)
            self.assertEqual(limit_rep.get("contracts"), [])
            self.assertEqual(
                [f for f in limit_rep["findings"] if f["rule_id"].startswith("CONTRACT-")],
                [],
            )
        finally:
            ws_limit.cleanup()

    # ------------------------------------------------------------------
    # 2. CONTRACT-001 / CONTRACT-002 / CONTRACT-003 Detection & 0 FPs
    # ------------------------------------------------------------------
    def test_contract_alignment_rules_and_zero_false_positives(self) -> None:
        # Clean contract vault: 0 findings total (0 CONTRACT-* and 0 SOL-*)
        ws_valid = ingest_target([str(VAULT_VALID)])
        try:
            rep_valid, _ = run_security_audit(ws_valid, allow_model_input=False)
        finally:
            ws_valid.cleanup()
        self.assertEqual(
            rep_valid["findings"],
            [],
            f"vault-contract-valid should have 0 audit findings, got: {rep_valid['findings']}",
        )
        self.assertEqual(len(rep_valid.get("contracts", [])), 3)

        # Broken contract vault: triggers CONTRACT-001 + both CONTRACT-002 (sub + range)
        self.assertTrue(VAULT_BROKEN.is_dir(), f"missing benchmark dir: {VAULT_BROKEN}")
        ws_broken = ingest_target([str(VAULT_BROKEN)])
        try:
            rep_broken, _ = run_security_audit(ws_broken, allow_model_input=False)
        finally:
            ws_broken.cleanup()

        contract_findings = [
            f for f in rep_broken["findings"] if f["rule_id"].startswith("CONTRACT-")
        ]
        contract_rule_ids = {f["rule_id"] for f in contract_findings}
        self.assertIn("CONTRACT-001", contract_rule_ids)
        self.assertIn("CONTRACT-002", contract_rule_ids)
        c002_titles = [f["title"].lower() for f in contract_findings if f["rule_id"] == "CONTRACT-002"]
        self.assertTrue(
            any("subtraction" in t or "underflow" in t for t in c002_titles),
            f"expected subtraction CONTRACT-002 finding, got: {c002_titles}",
        )
        self.assertTrue(
            any("range" in t for t in c002_titles),
            f"expected range CONTRACT-002 finding, got: {c002_titles}",
        )

        # CONTRACT-003: `@leancat total` violated by a vacuous handler and an unbounded loop
        vacuous_and_loop_rs = """
        use anchor_lang::prelude::*;

        #[program]
        pub mod total_violations {
            use super::*;

            /// @leancat total
            pub fn always_fails(_ctx: Context<Touch>) -> Result<()> {
                require!(false, CustomErr::Deadlocked);
                Ok(())
            }

            /// @leancat total
            pub fn infinite_spin(_ctx: Context<Touch>, mut n: u64) -> Result<()> {
                while n > 0 {
                    n = n.saturating_sub(1);
                }
                Ok(())
            }
        }

        #[derive(Accounts)]
        pub struct Touch<'info> {
            pub payer: Signer<'info>,
        }

        #[error_code]
        pub enum CustomErr {
            Deadlocked,
        }
        """
        ir_c3 = parse_program_ir({"src/lib.rs": vacuous_and_loop_rs})
        contracts_c3 = parse_leancat_contracts(ir_c3)
        findings_c3 = check_contract_alignment(ir_c3, contracts_c3)
        c003 = [f for f in findings_c3 if f.rule_id == "CONTRACT-003"]
        self.assertEqual(len(c003), 2, f"expected 2 CONTRACT-003 findings, got: {findings_c3}")
        summaries = " ".join(f.summary.lower() for f in c003)
        self.assertIn("vacuous", summaries)
        self.assertIn("while", summaries)

    # ------------------------------------------------------------------
    # 3. Live Lean 4 Verification, `.verdict.axioms` Receipt & Symlink Rejection
    # ------------------------------------------------------------------
    def test_live_lean4_vault_contract_verdict_receipt_and_symlink_rejection(self) -> None:
        ws = ingest_target([str(VAULT_VALID)])
        try:
            rep, ir = run_security_audit(ws, allow_model_input=False)
            proposal = build_fv_proposal(rep, ir)
            inline_cands = [
                c for c in proposal["candidates"]
                if c.get("model_spec", {}).get("kind") == "inline_contract"
            ]
            self.assertEqual(len(inline_cands), 3)

            approval = make_fv_approval(proposal)
            with tempfile.TemporaryDirectory(prefix="leancat-verdict-test-") as td:
                out_path = Path(td) / "vault.verdict.axioms"
                vr = verify_proposal(
                    proposal,
                    approval,
                    ws.file_hashes,
                    verdict_out=out_path,
                )
                self.assertEqual(vr["verdict"], "VERIFIED_NO_SORRY")
                self.assertEqual(classify_verdict(vr), "VERIFIED_NO_SORRY")
                self.assertGreaterEqual(len(vr["results"]), 6)

                for entry in vr["results"]:
                    self.assertEqual(entry["status"], "proved", f"expected proved theorem: {entry}")
                    axioms = set(entry.get("axioms", []))
                    self.assertNotIn("sorryAx", axioms)
                    self.assertTrue(
                        axioms.issubset(ALLOWED_AXIOMS),
                        f"unapproved axiom in {entry['theorem']}: {axioms}",
                    )

                self.assertTrue(out_path.is_file())
                self.assertEqual(vr.get("verdict_axioms_path"), str(out_path))
                receipt = out_path.read_text(encoding="utf-8")
                self.assertEqual(receipt, vr["verdict_axioms_text"])

                # Verify required receipt sections & headers
                self.assertIn(f"FORMAT: {VERDICT_FORMAT}", receipt)
                self.assertIn("VERDICT: VERIFIED_NO_SORRY", receipt)
                self.assertIn("proposal_sha256:", receipt)
                self.assertIn("lean_model_sha256:", receipt)
                self.assertIn("lean_toolchain:", receipt)
                self.assertIn("implementation_link:", receipt)
                self.assertIn("source_sha256:", receipt)
                self.assertIn("[THEOREMS]", receipt)
                self.assertIn("[EXTERNAL_TRUST_BOUNDARY]", receipt)
                self.assertIn("[NOT_CLAIMED]", receipt)
                self.assertNotIn("sorryAx", receipt)

                # Deterministic rendering
                receipt_again = render_verdict_axioms(vr, audit_report=rep, proposal=proposal)
                self.assertEqual(
                    receipt_again,
                    render_verdict_axioms(vr, audit_report=rep, proposal=proposal),
                )

                # Symlink rejection on leaf symlink
                victim = Path(td) / "victim.txt"
                victim.write_text("DO_NOT_OVERWRITE", encoding="utf-8")
                leaf_link = Path(td) / "leaf.verdict.axioms"
                os.symlink(victim, leaf_link)
                with self.assertRaises(ValueError):
                    write_verdict_axioms(receipt, leaf_link, overwrite=True)
                self.assertEqual(victim.read_text(encoding="utf-8"), "DO_NOT_OVERWRITE")

                # Symlink rejection on ancestor directory symlink
                real_dir = Path(td) / "real_dir"
                real_dir.mkdir()
                dir_link = Path(td) / "link_dir"
                os.symlink(real_dir, dir_link)
                with self.assertRaises(ValueError):
                    write_verdict_axioms(receipt, dir_link / "nested.verdict.axioms", overwrite=True)
                self.assertFalse((real_dir / "nested.verdict.axioms").exists())

                # Non-overwrite protection on existing regular file
                with self.assertRaises(FileExistsError):
                    write_verdict_axioms(receipt, out_path, overwrite=False)
                write_verdict_axioms(receipt, out_path, overwrite=True)
        finally:
            ws.cleanup()

        # Broken contract vault proves counterexamples with 0 sorryAx -> COUNTEREXAMPLE_PROVED
        ws_b = ingest_target([str(VAULT_BROKEN)])
        try:
            rep_b, ir_b = run_security_audit(ws_b, allow_model_input=False)
            prop_b = build_fv_proposal(rep_b, ir_b)
            appr_b = make_fv_approval(prop_b)
            vr_b = verify_proposal(prop_b, appr_b, ws_b.file_hashes)
        finally:
            ws_b.cleanup()

        self.assertEqual(vr_b["verdict"], "COUNTEREXAMPLE_PROVED")
        self.assertTrue(any(r["status"] == "disproved_in_model" for r in vr_b["results"]))
        for entry in vr_b["results"]:
            self.assertNotIn("sorryAx", entry.get("axioms", []))
            self.assertTrue(set(entry.get("axioms", [])).issubset(ALLOWED_AXIOMS))

    # ------------------------------------------------------------------
    # 4. `parse_lean_goals` Unit Test & Live `--only` Goal-Guided Proof Repair
    # ------------------------------------------------------------------
    def test_parse_lean_goals_on_real_unsolved_goals_output(self) -> None:
        sample_lean_output = """ProofRepair.lean:16:2: error: unsolved goals
case isTrue
v v' : Vault
caller amt : Nat
h : some { owner := v.owner, balance := v.balance - amt } = some v'
h_1 : caller = v.owner ∧ amt ≤ v.balance
⊢ v'.owner = v.owner

case isFalse
v v' : Vault
caller amt : Nat
h : none = some v'
h_1 : ¬(caller = v.owner ∧ amt ≤ v.balance)
⊢ v'.owner = v.owner
"""
        goals = parse_lean_goals(sample_lean_output)
        self.assertEqual(len(goals), 2, f"expected 2 parsed subgoals, got: {goals}")

        first, second = goals[0], goals[1]
        self.assertEqual(first["line"], 16)
        self.assertEqual(first["column"], 2)
        self.assertEqual(first["severity"], "error")
        self.assertIn("isTrue", first["message"])
        self.assertEqual(first["target_goal"], "v'.owner = v.owner")
        self.assertTrue(
            any("v v' : Vault" in hyp for hyp in first["hypotheses"]),
            f"missing Vault hypothesis: {first['hypotheses']}",
        )
        self.assertTrue(
            any("caller = v.owner" in hyp for hyp in first["hypotheses"]),
            f"missing h_1 hypothesis: {first['hypotheses']}",
        )
        self.assertTrue(first["hint"])

        self.assertIn("isFalse", second["message"])
        self.assertEqual(second["target_goal"], "v'.owner = v.owner")
        self.assertTrue(
            any("none = some v'" in hyp for hyp in second["hypotheses"]),
            f"missing contradiction hypothesis: {second['hypotheses']}",
        )

    def test_live_lean4_proof_repair_only_theorems_goal_trace_and_security_locks(self) -> None:
        frozen_spec = """namespace LeanCat.GoalRepairTest
structure Vault where
  owner : Nat
  balance : Nat

def withdraw (v : Vault) (caller amt : Nat) : Option Vault :=
  if caller = v.owner ∧ amt ≤ v.balance then
    some { v with balance := v.balance - amt }
  else
    none

-- BEGIN_PROOFS
theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  sorry

theorem withdraw_non_increasing (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.balance ≤ v.balance := by
  sorry
end LeanCat.GoalRepairTest
"""
        prefix = frozen_spec.split("-- BEGIN_PROOFS")[0] + "-- BEGIN_PROOFS\n"

        # Attempt 1: partial tactic on target theorem triggers REAL Lean 4 `unsolved goals`!
        attempt_1_source = (
            prefix
            + """theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  unfold withdraw at h
  split at h

theorem withdraw_non_increasing (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.balance ≤ v.balance := by
  unfold withdraw at h
  split at h
  · cases h
    exact Nat.sub_le v.balance amt
  · cases h
end LeanCat.GoalRepairTest
"""
        )

        # Attempt 2: discharges the structured goals extracted from Attempt 1
        attempt_2_source = (
            prefix
            + """theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  unfold withdraw at h
  split at h
  · cases h
    rfl
  · cases h

theorem withdraw_non_increasing (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.balance ≤ v.balance := by
  unfold withdraw at h
  split at h
  · cases h
    exact Nat.sub_le v.balance amt
  · cases h
end LeanCat.GoalRepairTest
"""
        )

        captured_payloads: List[Dict[str, Any]] = []

        def fake_prover(
            prompt: str,
            schema: Dict[str, Any],
            *,
            provider: Optional[str] = None,
            model: Optional[str] = None,
        ) -> ProviderResponse:
            payload = json.loads(prompt[prompt.index("{"):])
            captured_payloads.append(payload)
            if len(captured_payloads) == 1:
                return ProviderResponse(
                    "gemini",
                    "gemini-2.5-pro",
                    {"lean_source": attempt_1_source, "notes": "partial split leaving open goals"},
                )
            return ProviderResponse(
                "gemini",
                "gemini-2.5-pro",
                {"lean_source": attempt_2_source, "notes": "discharge remaining cases"},
            )

        with mock.patch("leancat.harness.call_structured_llm", side_effect=fake_prover):
            res = run_lean_proof_repair(
                frozen_spec,
                [
                    "LeanCat.GoalRepairTest.withdraw_preserves_owner",
                    "LeanCat.GoalRepairTest.withdraw_non_increasing",
                ],
                only_theorems=["withdraw_preserves_owner"],
                provider="google",
                model="gemini-2.5-pro",
                max_attempts=3,
            )

        self.assertEqual(res["status"], "proved", f"unexpected repair failure: {res}")
        self.assertEqual(res["attempts"], 2)
        self.assertEqual(
            res["target_theorems"],
            ["LeanCat.GoalRepairTest.withdraw_preserves_owner"],
        )
        self.assertEqual(
            list(res["axioms"].keys()),
            ["LeanCat.GoalRepairTest.withdraw_preserves_owner"],
        )
        thm_axioms = set(res["axioms"]["LeanCat.GoalRepairTest.withdraw_preserves_owner"])
        self.assertNotIn("sorryAx", thm_axioms)
        self.assertTrue(thm_axioms.issubset(ALLOWED_AXIOMS))

        # Goal trace from attempt 1 must capture real Lean 4 unsolved goals with hypotheses + target_goal
        self.assertEqual(len(res["goal_trace"]), 1)
        trace_entry = res["goal_trace"][0]
        self.assertEqual(trace_entry["attempt"], 1)
        self.assertEqual(trace_entry["phase"], "lean_compile")
        self.assertGreaterEqual(len(trace_entry["open_goals"]), 1)
        self.assertTrue(
            any(
                g.get("target_goal") and "owner" in g["target_goal"] and g.get("hypotheses")
                for g in trace_entry["open_goals"]
            ),
            f"expected structured hypotheses + target_goal in goal_trace, got: {trace_entry}",
        )

        # Attempt 2 prompt payload must receive the structured open_goals & only_theorems filter
        self.assertEqual(len(captured_payloads), 2)
        p2 = captured_payloads[1]
        self.assertEqual(p2["attempt"], 2)
        self.assertEqual(p2["only_theorems"], ["withdraw_preserves_owner"])
        self.assertEqual(
            p2["required_theorems"],
            ["LeanCat.GoalRepairTest.withdraw_preserves_owner"],
        )
        self.assertGreaterEqual(len(p2["open_goals"]), 1)
        self.assertTrue(
            any(g.get("target_goal") and g.get("hypotheses") for g in p2["open_goals"]),
            f"expected structured open_goals in attempt 2 prompt, got: {p2['open_goals']}",
        )

        # Security locks still reject `#eval`, `variable`, and `sorry` under `only_theorems`
        forbidden_cases = [
            (
                "forbids_eval",
                attempt_2_source.replace(
                    "end LeanCat.GoalRepairTest",
                    "#eval 1 + 1\nend LeanCat.GoalRepairTest",
                ),
                "#eval",
            ),
            (
                "forbids_variable",
                prefix
                + "variable (x : Nat)\n"
                + attempt_2_source[len(prefix):],
                "variable",
            ),
            (
                "forbids_sorry",
                prefix
                + """theorem withdraw_preserves_owner (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.owner = v.owner := by
  sorry

theorem withdraw_non_increasing (v v' : Vault) (caller amt : Nat)
    (h : withdraw v caller amt = some v') : v'.balance ≤ v.balance := by
  unfold withdraw at h
  split at h
  · cases h
    exact Nat.sub_le v.balance amt
  · cases h
end LeanCat.GoalRepairTest
""",
                "sorry",
            ),
        ]
        for label, bad_src, expected_word in forbidden_cases:
            with self.subTest(security_case=label):
                def fake_malicious(
                    prompt: str,
                    schema: Dict[str, Any],
                    *,
                    provider: Optional[str] = None,
                    model: Optional[str] = None,
                    _src: str = bad_src,
                ) -> ProviderResponse:
                    return ProviderResponse("openai", "gpt-4.1", {"lean_source": _src, "notes": label})

                with mock.patch("leancat.harness.call_structured_llm", side_effect=fake_malicious):
                    bad_res = run_lean_proof_repair(
                        frozen_spec,
                        [
                            "LeanCat.GoalRepairTest.withdraw_preserves_owner",
                            "LeanCat.GoalRepairTest.withdraw_non_increasing",
                        ],
                        only_theorems=["withdraw_preserves_owner"],
                        provider="openai",
                        model="gpt-4.1",
                        max_attempts=1,
                    )
                self.assertEqual(bad_res["status"], "failed")
                self.assertIn(expected_word, (bad_res["last_error"] or "").lower())

    # ------------------------------------------------------------------
    # 5. CLI Integration (`contracts`, `verify --verdict-out --only`, `ci`),
    #    `REPORT.md` / `report.html` XSS Escaping, and SARIF `contract` Tags
    # ------------------------------------------------------------------
    def test_cli_contracts_verify_only_verdict_out_ci_reports_and_sarif(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leancat-contracts-cli-") as td:
            tmp = Path(td)
            env = _isolated_env(tmp / "cfg.json")

            # 5a. `leancat contracts evals/solana/contracts/vault-contract-valid --json`
            c_json_res = self.cmd("contracts", VAULT_VALID, "--json", env=env)
            self.assertEqual(
                c_json_res.returncode,
                0,
                f"contracts --json failed: {c_json_res.stderr}\n{c_json_res.stdout}",
            )
            payload = json.loads(c_json_res.stdout)
            self.assertEqual(payload["format"], "leancat.contracts.v1")
            self.assertEqual(payload["count"], 3)
            names = {item["target_name"] for item in payload["contracts"]}
            self.assertEqual(names, {"withdraw", "set_max_limit", "Vault"})
            for item in payload["contracts"]:
                self.assertIn("lean_signature", item)
                self.assertTrue(item["lean_signature"].startswith("theorem "))

            # Human-readable `leancat contracts`
            c_txt_res = self.cmd("contracts", VAULT_VALID, env=env)
            self.assertEqual(c_txt_res.returncode, 0, c_txt_res.stderr)
            self.assertIn("withdraw", c_txt_res.stdout)
            self.assertIn("set_max_limit", c_txt_res.stdout)

            # 5b. `audit` -> `approve-fv` -> `verify --verdict-out ... --only ...`
            audit_dir = tmp / "audit-out"
            a_res = self.cmd("audit", VAULT_VALID, "--offline", "--out-dir", audit_dir, env=env)
            self.assertEqual(a_res.returncode, 0, a_res.stderr)
            proposal_path = audit_dir / "proposal.json"
            self.assertTrue(proposal_path.is_file())
            proposal_data = json.loads(proposal_path.read_text(encoding="utf-8"))

            approval_path = audit_dir / "approval.json"
            ap_res = self.cmd(
                "approve-fv",
                proposal_path,
                VAULT_VALID,
                "--digest",
                proposal_data["proposal_sha256"],
                "--out",
                approval_path,
                env=env,
            )
            self.assertEqual(ap_res.returncode, 0, ap_res.stderr)

            verdict_out = tmp / "out.verdict.axioms"
            v_res = self.cmd(
                "verify",
                proposal_path,
                approval_path,
                VAULT_VALID,
                "--only",
                "withdraw_contract",
                "--verdict-out",
                verdict_out,
                "--json",
                env=env,
            )
            self.assertEqual(v_res.returncode, 0, f"verify failed: {v_res.stderr}\n{v_res.stdout}")
            v_json = json.loads(v_res.stdout)
            self.assertEqual(v_json["verdict"], "VERIFIED_NO_SORRY")
            self.assertTrue(verdict_out.is_file())
            self.assertGreaterEqual(len(v_json["results"]), 1)
            for r in v_json["results"]:
                self.assertIn("withdraw_contract", r["theorem"])
                self.assertNotIn("set_max_limit", r["theorem"])
                self.assertNotIn("fn_Vault", r["theorem"])
                self.assertEqual(r["status"], "proved")
                self.assertNotIn("sorryAx", r.get("axioms", []))

            v_receipt = verdict_out.read_text(encoding="utf-8")
            self.assertIn(f"FORMAT: {VERDICT_FORMAT}", v_receipt)
            self.assertIn("VERDICT: VERIFIED_NO_SORRY", v_receipt)
            self.assertIn("withdraw_contract", v_receipt)
            self.assertNotIn("set_max_limit_contract", v_receipt)

            # 5c. `leancat ci` writes `<out_dir>/leancat.verdict.axioms` & PR comment receipt line
            ci_dir = tmp / "ci-out"
            ci_res = self.cmd(
                "ci",
                VAULT_VALID,
                "--offline",
                "--out-dir",
                ci_dir,
                "--proposal",
                proposal_path,
                "--approval",
                approval_path,
                "--json",
                env=env,
            )
            self.assertEqual(ci_res.returncode, 0, f"ci failed: {ci_res.stderr}\n{ci_res.stdout}")
            ci_verdict = ci_dir / "leancat.verdict.axioms"
            self.assertTrue(ci_verdict.is_file(), f"missing CI verdict receipt: {list(ci_dir.iterdir())}")
            ci_receipt_text = ci_verdict.read_text(encoding="utf-8")
            self.assertIn(f"FORMAT: {VERDICT_FORMAT}", ci_receipt_text)
            self.assertIn("VERDICT: VERIFIED_NO_SORRY", ci_receipt_text)

            pr_comment = (ci_dir / "pr-comment.md").read_text(encoding="utf-8")
            self.assertIn("VERIFIED_NO_SORRY", pr_comment)
            self.assertIn("leancat.verdict.axioms.v1", pr_comment)

            # 5d. `REPORT.md` & `report.html` render inline contracts + strict XSS escaping
            report_md = (ci_dir / "REPORT.md").read_text(encoding="utf-8")
            report_html = (ci_dir / "report.html").read_text(encoding="utf-8")
            self.assertIn("@leancat", report_md)
            self.assertIn("withdraw", report_md)
            self.assertIn("owner == vault.owner", report_md)
            self.assertIn("Inline", report_html)
            self.assertIn("withdraw", report_html)
            self.assertIn("set_max_limit", report_html)

            # Adversarial XSS/Markdown injection inside a contract expression must be escaped
            xss_audit = json.loads((ci_dir / "audit.json").read_text(encoding="utf-8"))
            xss_payload = '<script>alert("xss")</script> & [bad](javascript:alert(1))'
            xss_audit["contracts"] = [
                {
                    "target_name": "evil_fn",
                    "target_kind": "instruction",
                    "file": "src/lib.rs",
                    "line": 9,
                    "is_total": True,
                    "requires": [
                        {
                            "kind": "requires",
                            "expr": xss_payload,
                            "file": "src/lib.rs",
                            "line": 8,
                            "raw": f"/// @leancat requires {{ {xss_payload} }}",
                        }
                    ],
                    "ensures": [],
                    "invariants": [],
                }
            ]
            rendered_html = render_html_report(xss_audit)
            self.assertNotIn("<script>alert", rendered_html)
            self.assertIn("&lt;script&gt;alert(&quot;xss&quot;)&lt;/script&gt;", rendered_html)

            rendered_md = render_markdown_report(xss_audit)
            self.assertNotIn("<script>alert", rendered_md)
            self.assertIn("evil_fn", rendered_md)

            # 5e. SARIF report on `vault-contract-broken` carries `contract` tags on `CONTRACT-*` rules
            ws_broken = ingest_target([str(VAULT_BROKEN)])
            try:
                rep_broken, _ = run_security_audit(ws_broken, allow_model_input=False)
            finally:
                ws_broken.cleanup()

            sarif = render_sarif_report(rep_broken)
            rules = sarif["runs"][0]["tool"]["driver"]["rules"]
            contract_rules = [r for r in rules if r["id"].startswith("CONTRACT-")]
            self.assertGreaterEqual(len(contract_rules), 2)
            for rule in contract_rules:
                tags = rule.get("properties", {}).get("tags", [])
                self.assertIn("contract", tags, f"SARIF rule {rule['id']} missing 'contract' tag: {tags}")
                self.assertIn("formal-verification", tags)
                self.assertIn("security", tags)


if __name__ == "__main__":
    unittest.main()
