"""Comprehensive end-to-end integration tests for Rootbit v2.5 support in LEAN CAT.

Covers:
1. Parser & Detector unit tests across all Rootbit v2.5 constructs and rules RB-001..RB-008
2. Real-world Rootbit v2.5 corpus checks (/tmp/rootbit-inspect when present)
3. Live Lean 4 kernel-checked verification (0 sorryAx, allowed axioms only) on -fixed & -vuln cases
4. CLI (audit, approve-fv, verify, doctor, bench, ci), Reports (MD/HTML/SARIF), XSS escaping,
   PTY Console (/open), and MCP server (leancat_audit, leancat_verify, leancat_exploits, leancat_doctor)
"""
from __future__ import annotations

import errno
import fcntl
import hashlib
import json
import os
import pty
import select
import struct
import subprocess
import sys
import tempfile
import termios
import time
import unittest
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.analyze.rootbit_detectors import (  # noqa: E402
    ROOTBIT_RULE_TAXONOMY,
    run_rootbit_detectors,
)
from leancat.analyze.rootbit_parser import (  # noqa: E402
    check_rootbit_toolchain,
    parse_rootbit_ir,
)
from leancat.audit import run_security_audit  # noqa: E402
from leancat.html_report import render_html_report  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402
from leancat.knowledge.retriever import search_exploits  # noqa: E402
from leancat.knowledge.rootbit_exploits import (  # noqa: E402
    ROOTBIT_EXPLOIT_PATTERNS,
    format_rootbit_knowledge_for_prompt,
)
from leancat.mcp import MCPServer  # noqa: E402
from leancat.propose import build_fv_proposal, make_fv_approval  # noqa: E402
from leancat.reports import render_markdown_report, render_sarif_report  # noqa: E402
from leancat.rootbit_verify import (  # noqa: E402
    ROOTBIT_TEMPLATES,
    build_rootbit_fv_candidates,
    synthesize_rootbit_lean_model,
)
from leancat.verify import (  # noqa: E402
    ALLOWED_AXIOMS,
    audit_lean_source_safety,
    verify_proposal,
)

CLI_SCRIPT = ROOT / "leancat_cli.py"
ROOTBIT_EVALS = ROOT / "evals/solana/rootbit"
REAL_CORPUS_DIR = Path("/tmp/rootbit-inspect")

ROOTBIT_PAIRED_CASES = [
    ("rb-missing-owned-vuln", {"RB-001"}),
    ("rb-missing-owned-fixed", set()),
    ("rb-kind-cosplay-vuln", {"RB-002"}),
    ("rb-kind-cosplay-fixed", set()),
    ("rb-close-drain-vuln", {"RB-003"}),
    ("rb-close-drain-fixed", set()),
    ("rb-pda-vault-vuln", {"RB-004"}),
    ("rb-pda-vault-fixed", set()),
    ("rb-token22-fee-vuln", {"RB-005"}),
    ("rb-token22-fee-fixed", set()),
    ("rb-oracle-stale-vuln", {"RB-006"}),
    ("rb-oracle-stale-fixed", set()),
]


def _run_cli(*args: str, env: Dict[str, str] | None = None, stdin_text: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(CLI_SCRIPT), *args],
        text=True,
        input=stdin_text,
        capture_output=True,
        env=env,
        cwd=str(ROOT),
    )


def _assert_zero_sorry_and_allowed_axioms(tc: unittest.TestCase, verify_result: Dict[str, Any]) -> None:
    results = verify_result.get("results", [])
    tc.assertGreaterEqual(len(results), 1, f"Expected at least 1 theorem result: {verify_result}")
    for item in results:
        axioms = set(item.get("axioms") or [])
        tc.assertNotIn("sorryAx", axioms, f"sorryAx leaked into {item}")
        tc.assertTrue(
            axioms.issubset(ALLOWED_AXIOMS),
            f"Disallowed axioms {axioms - ALLOWED_AXIOMS} in {item}",
        )
    receipt = verify_result.get("verdict_axioms_text", "")
    if receipt:
        tc.assertNotIn("sorryAx", receipt)


class TestRootbitParserAndDetectors(unittest.TestCase):
    """1. Parser & Detector unit tests across Rootbit v2.5 constructs and RB-001..RB-008."""

    def test_parse_all_rootbit_v25_constructs_and_lockfile(self):
        vendor_src = "fn clamp_fee(x) = x\n"
        good_sha = hashlib.sha256(vendor_src.encode("utf-8")).hexdigest()
        bad_sha = "0" * 64

        main_src = """
# Full Rootbit v2.5 construct showcase
use mathlib as m
program vault_v25
type Bps = u64 0..10000
error Unauthorized = 100
error StaleFeed = 101
enum LegacyState Idle Active
checked enum VaultKind Empty Vault Custody
struct Position kind:VaultKind fee:Bps balances:u64[4] authority:pubkey
input amount:u64
account user signer
account state mut owned :Position
account vault token2022 mut
account user_tok token2022 mut
account mint mint2022
account clock clockvar
account recipient mut
callee token22 "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
callee spl "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
pda state = ["vault", mint.key]
fn calc_fee(a, b) = muldiv(a, b, 10000)
fn helper_block(x)
  let doubled = x + x
  return doubled
end
invariant state.balances[0] >= 0
ensures signed(user) == 1
ensures derived(state) == 1
require state.kind == VaultKind.Vault else Unauthorized
require state.authority == user.key else Unauthorized
require has_extension(mint, TransferFeeConfig) == 0 else StaleFeed
require has_extension(mint, TransferHook) == 0 else StaleFeed
require clock.unix_timestamp > 0 else StaleFeed
require amount > 0 else 102
let fee_amt:u64 = calc_fee(amount, state.fee)
var net:u64 = amount - fee_amt
prove safe(amount - fee_amt) == 1
state.balances[0] = state.balances[0] + net
transfer_checked(token22, vault, mint, user_tok, sign(state), net, 6)
invoke(spl, [write(vault), write(user_tok), sign(state)], [u8(3), u64(net)])
close(state, recipient)
accept
""".strip() + "\n"

        files = {
            "src/main.root": main_src,
            f"vendor/{good_sha}.root": vendor_src,
        }
        manifests = {
            "Rootbit.lock": json.dumps({"mathlib": bad_sha}),
        }
        ir = parse_rootbit_ir(files, manifests)
        self.assertEqual(len(ir.programs), 2)  # main program + vendor library
        prog = [p for p in ir.programs if not p.is_library][0]
        self.assertEqual(prog.name, "vault_v25")
        self.assertEqual(prog.parse_errors, [])
        self.assertEqual(len(prog.imports), 1)
        self.assertEqual(prog.imports[0].module, "mathlib")
        self.assertEqual(prog.imports[0].alias, "m")

        # Struct, enums, range type, errors, pda, callees
        self.assertIn("Position", prog.struct_map())
        self.assertEqual(prog.struct_map()["Position"].fields["balances"], "u64[4]")
        enums = prog.enum_map()
        self.assertFalse(enums["LegacyState"].checked)
        self.assertTrue(enums["VaultKind"].checked)
        ranges = prog.range_map()
        self.assertIn("Bps", ranges)
        self.assertEqual((ranges["Bps"].base_type, ranges["Bps"].low, ranges["Bps"].high), ("u64", 0, 10000))
        errors = prog.error_map()
        self.assertEqual(errors["Unauthorized"].code, 100)
        self.assertIn("state", prog.pda_map())
        self.assertIn("token22", prog.callee_map())
        self.assertIn("spl", prog.callee_map())

        # Account flags
        accts = prog.account_map()
        self.assertTrue(accts["user"].is_signer)
        self.assertTrue(accts["state"].is_mut and accts["state"].is_owned)
        self.assertEqual(accts["state"].struct_ref, "Position")
        self.assertTrue(accts["vault"].is_token2022 and accts["vault"].is_mut)
        self.assertTrue(accts["mint"].is_mint2022)
        self.assertTrue(accts["clock"].is_clockvar)

        # Functions, contracts, invokes, close, lockfile
        self.assertEqual(len(prog.functions), 2)
        self.assertEqual(len(prog.invariants), 1)
        self.assertEqual(len(prog.ensures_list), 2)
        self.assertEqual(len(prog.proves), 1)
        inv_kinds = {inv.kind for inv in prog.invokes}
        self.assertIn("transfer_checked", inv_kinds)
        self.assertIn("invoke", inv_kinds)
        self.assertEqual(len(prog.closes), 1)
        self.assertEqual((prog.closes[0].state_account, prog.closes[0].recipient_account), ("state", "recipient"))
        self.assertTrue(prog.has_accept)
        self.assertIn("mathlib", ir.lockfile_entries)

        # Toolchain probe is read-only and returns expected schema
        tc_info = check_rootbit_toolchain()
        self.assertIn("rootbit_installed", tc_info)
        self.assertIn("z3_available", tc_info)

    def test_paired_benchmarks_rb001_through_rb006_recall_and_zero_fps(self):
        for case_name, expected_rules in ROOTBIT_PAIRED_CASES:
            with self.subTest(case=case_name):
                ws = ingest_target([str(ROOTBIT_EVALS / case_name)])
                self.assertIn("rootbit", ws.languages)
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
                        f"{case_name}: unexpected FP(s): {report['findings']}",
                    )

    def test_rb007_division_truncation_reserved_error_and_missing_specs(self):
        # Vulnerable: division-to-zero + reserved error code < 16 + missing specs
        vuln_src = """
program div_vuln
error BadCode = 5
input amount:u64
account user signer
account state mut owned authority:pubkey balance:u64
require state.authority == user.key else 7
require amount > 0 else BadCode
let payout = amount / 1000
state.balance = state.balance + payout
accept
""".strip() + "\n"
        ir_v = parse_rootbit_ir({"src/main.root": vuln_src})
        findings_v = run_rootbit_detectors(ir_v, {"src/main.root": vuln_src})
        rb007_v = [f for f in findings_v if f.rule_id == "RB-007"]
        titles_v = " | ".join(f.title for f in rb007_v)
        self.assertGreaterEqual(len(rb007_v), 3, f"Expected division + 2 error-code RB-007s: {titles_v}")
        self.assertTrue(any("truncate to zero" in f.title.lower() for f in rb007_v))
        self.assertTrue(any("error code" in f.title.lower() for f in rb007_v))

        # Fixed: require payout > 0 + valid error codes >= 16 + ensures
        fixed_src = """
program div_fixed
error Unauthorized = 100
error ZeroPayout = 101
input amount:u64
account user signer
account state mut owned authority:pubkey balance:u64
ensures signed(user) == 1
ensures state.balance >= old(state.balance)
require state.authority == user.key else Unauthorized
require amount > 0 else Unauthorized
let payout = amount / 1000
require payout > 0 else ZeroPayout
require state.balance <= 18446744073709551615 - payout else ZeroPayout
state.balance = state.balance + payout
accept
""".strip() + "\n"
        ir_f = parse_rootbit_ir({"src/main.root": fixed_src})
        findings_f = run_rootbit_detectors(ir_f, {"src/main.root": fixed_src})
        self.assertEqual(findings_f, [], f"Unexpected findings on fixed RB-007 program: {findings_f}")

    def test_rb008_lockfile_sha256_mismatch_and_valid_match(self):
        vendor_orig = "fn fee_bps(x) = x\n"
        orig_sha = hashlib.sha256(vendor_orig.encode("utf-8")).hexdigest()
        vendor_tampered = "fn fee_bps(x) = 9999\n"
        main_src = """
use fees
program lock_demo
input amount:u64
account user signer
account state mut owned authority:pubkey balance:u64
ensures signed(user) == 1
require state.authority == user.key
require amount > 0
require state.balance <= 18446744073709551615 - amount
state.balance = state.balance + amount
accept
""".strip() + "\n"

        # Tampered vendor file vs Rootbit.lock -> RB-008 MUST fire
        vuln_files = {
            "src/main.root": main_src,
            f"vendor/{orig_sha}.root": vendor_tampered,
        }
        manifests = {"Rootbit.lock": json.dumps({"fees": orig_sha})}
        ir_v = parse_rootbit_ir(vuln_files, manifests)
        findings_v = run_rootbit_detectors(ir_v, vuln_files, manifests)
        self.assertTrue(
            any(f.rule_id == "RB-008" and f.severity == "high" for f in findings_v),
            f"Expected RB-008 on tampered vendor file, got {findings_v}",
        )

        # Valid matching vendor file + Rootbit.lock -> 0 findings
        fixed_files = {
            "src/main.root": main_src,
            f"vendor/{orig_sha}.root": vendor_orig,
        }
        ir_f = parse_rootbit_ir(fixed_files, manifests)
        findings_f = run_rootbit_detectors(ir_f, fixed_files, manifests)
        self.assertEqual(findings_f, [], f"Unexpected findings on valid lockfile: {findings_f}")

        # Verify RB-008 also triggers on end-to-end ingest_target + run_security_audit
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            (tdp / "src").mkdir()
            (tdp / "vendor").mkdir()
            (tdp / "src/main.root").write_text(main_src, encoding="utf-8")
            (tdp / f"vendor/{orig_sha}.root").write_text(vendor_tampered, encoding="utf-8")
            (tdp / "Rootbit.lock").write_text(json.dumps({"fees": orig_sha}), encoding="utf-8")
            ws = ingest_target([str(tdp)])
            rep, _ = run_security_audit(ws, allow_model_input=False)
            self.assertIn("RB-008", {f["rule_id"] for f in rep["findings"]})

    def test_taxonomy_and_rootbit_exploit_knowledge_base(self):
        for i in range(1, 9):
            rule_id = f"RB-00{i}"
            self.assertIn(rule_id, ROOTBIT_RULE_TAXONOMY)
        self.assertEqual(len(ROOTBIT_EXPLOIT_PATTERNS), 8)
        prompt_block = format_rootbit_knowledge_for_prompt(["RB-001", "RB-003"])
        self.assertIn("RB-001", prompt_block)
        self.assertIn("RB-003", prompt_block)
        # Backward compatibility: search_exploits(None) remains 12 Solana playbooks,
        # while targeted queries surface Rootbit exploit patterns.
        self.assertEqual(len(search_exploits(None)), 12)
        rb_hits = search_exploits("rootbit")
        self.assertEqual(len(rb_hits), 8)
        rb3_hits = search_exploits("RB-003")
        self.assertTrue(any(e["id"] == "EXP-RB-003" for e in rb3_hits))


@unittest.skipUnless(REAL_CORPUS_DIR.is_dir(), "/tmp/rootbit-inspect not available")
class TestRootbitRealWorldCorpus(unittest.TestCase):
    """2. Real-world Rootbit v2.5 corpus precision, recall, and live Lean 4 proofs."""

    CLEAN_CORPUS_FILES = [
        "verified/transfer.root",
        "verified/swap.root",
        "verified/stake.root",
        "verified/repay.root",
        "verified/fill.root",
        "protocols/pyth.root",
        "examples/v25/fees.root",
        "examples/vault.root",
    ]

    def test_real_corpus_zero_chm_false_positives(self):
        for rel in self.CLEAN_CORPUS_FILES:
            target = REAL_CORPUS_DIR / rel
            self.assertTrue(target.is_file(), f"Missing real corpus file: {target}")
            with self.subTest(corpus_file=rel):
                ws = ingest_target([str(target)])
                self.assertIn("rootbit", ws.languages)
                report, _ = run_security_audit(ws, allow_model_input=False)
                chm = [
                    f for f in report["findings"]
                    if f["severity"] in ("critical", "high", "medium")
                ]
                self.assertEqual(
                    chm,
                    [],
                    f"Unexpected critical/high/medium FP on {rel}: {chm}",
                )

    def test_real_corpus_catches_custom_rb001_and_close_rb003(self):
        # examples/v15/custom.root -> RB-001 (missing owned on ledger)
        ws_custom = ingest_target([str(REAL_CORPUS_DIR / "examples/v15/custom.root")])
        rep_custom, _ = run_security_audit(ws_custom, allow_model_input=False)
        self.assertIn("RB-001", {f["rule_id"] for f in rep_custom["findings"]})

        # examples/v08/close.root -> RB-003 (unchecked close beneficiary)
        ws_close = ingest_target([str(REAL_CORPUS_DIR / "examples/v08/close.root")])
        rep_close, _ = run_security_audit(ws_close, allow_model_input=False)
        self.assertIn("RB-003", {f["rule_id"] for f in rep_close["findings"]})

    def test_real_corpus_live_lean4_proofs_and_counterexamples(self):
        expected_verdicts = [
            ("verified/transfer.root", "VERIFIED_NO_SORRY"),
            ("verified/swap.root", "VERIFIED_NO_SORRY"),
            ("examples/v25/fees.root", "VERIFIED_NO_SORRY"),
            ("examples/v15/custom.root", "COUNTEREXAMPLE_PROVED"),
            ("examples/v08/close.root", "COUNTEREXAMPLE_PROVED"),
        ]
        for rel, exp_verdict in expected_verdicts:
            with self.subTest(corpus_file=rel):
                ws = ingest_target([str(REAL_CORPUS_DIR / rel)])
                rep, ir = run_security_audit(ws, allow_model_input=False)
                prop = build_fv_proposal(rep, ir)
                self.assertGreaterEqual(len(prop["candidates"]), 1)
                appr = make_fv_approval(prop)
                res = verify_proposal(prop, appr, ws.file_hashes)
                self.assertEqual(res["verdict"], exp_verdict, res)
                _assert_zero_sorry_and_allowed_axioms(self, res)


class TestRootbitLiveLean4Verification(unittest.TestCase):
    """3. Live Lean 4 kernel-checked verification (0 sorryAx) & safety enforcement."""

    def test_live_lean4_full_pipeline_all_12_rootbit_benchmarks(self):
        for case_name, expected_rules in ROOTBIT_PAIRED_CASES:
            with self.subTest(case=case_name):
                ws = ingest_target([str(ROOTBIT_EVALS / case_name)])
                rep, ir = run_security_audit(ws, allow_model_input=False)
                prop = build_fv_proposal(rep, ir)
                self.assertEqual(prop["format"], "leancat.fv-plan.v1")
                self.assertGreaterEqual(len(prop["candidates"]), 1)
                for cand in prop["candidates"]:
                    self.assertIn(cand.get("template") or cand.get("model_spec", {}).get("kind"), ROOTBIT_TEMPLATES)

                appr = make_fv_approval(prop)
                res = verify_proposal(prop, appr, ws.file_hashes)
                self.assertEqual(res["format"], "leancat.verify-result.v1")
                _assert_zero_sorry_and_allowed_axioms(self, res)

                if expected_rules:
                    self.assertEqual(res["verdict"], "COUNTEREXAMPLE_PROVED", res)
                    self.assertTrue(
                        any(r["status"] == "disproved_in_model" for r in res["results"]),
                        res["results"],
                    )
                else:
                    self.assertEqual(res["verdict"], "VERIFIED_NO_SORRY", res)
                    self.assertTrue(
                        all(r["status"] == "proved" for r in res["results"]),
                        res["results"],
                    )

    def test_audit_lean_source_safety_enforcement_and_reserved_identifiers(self):
        # Malicious Lean snippets MUST be rejected by audit_lean_source_safety (raises ValueError)
        for bad_snippet in [
            "theorem t : True := by sorry",
            "axiom evil : False",
            "theorem t : True := by native_decide",
            "unsafe def boom : Nat := 0",
            "#eval 1 + 1",
        ]:
            with self.assertRaises(ValueError, msg=f"Safety audit missed: {bad_snippet}"):
                audit_lean_source_safety(bad_snippet)

        # Adversarial Rootbit identifiers (`program sorry`, `type axiom`) must synthesize
        # completely safe Lean 4 code that passes audit_lean_source_safety without error.
        tricky_src = """
program sorry
type axiom = u64 0..10000
input requested:u64
account config mut owned fee:axiom
let rate:axiom = axiom(requested)
config.fee = rate
accept
""".strip() + "\n"
        ir = parse_rootbit_ir({"src/main.root": tricky_src})
        findings = run_rootbit_detectors(ir, {"src/main.root": tricky_src})
        cands = build_rootbit_fv_candidates(ir, findings)
        self.assertGreaterEqual(len(cands), 1)
        lean_src, specs, meta = synthesize_rootbit_lean_model(cands[0], index=1)
        audit_lean_source_safety(lean_src)
        self.assertGreaterEqual(len(specs), 1)
        self.assertIn("namespace", meta)


class TestRootbitCliReportsCiConsoleDoctorMcp(unittest.TestCase):
    """4. CLI, Reports (MD/HTML/SARIF), XSS escaping, Console, CI, Doctor, & MCP."""

    def test_cli_audit_approve_verify_and_reports_on_rootbit(self):
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            for label, case_name, exp_verdict in [
                ("fixed", "rb-close-drain-fixed", "VERIFIED_NO_SORRY"),
                ("vuln", "rb-close-drain-vuln", "COUNTEREXAMPLE_PROVED"),
            ]:
                case_dir = str(ROOTBIT_EVALS / case_name)
                out_dir = tdp / f"out_{label}"
                r_audit = _run_cli("audit", case_dir, "--out-dir", str(out_dir), "--format", "json")
                self.assertEqual(r_audit.returncode, 0, r_audit.stderr)
                bundle = json.loads(r_audit.stdout)
                self.assertIn("rootbit", bundle["audit"])
                self.assertEqual(bundle["audit"]["rootbit"]["program_count"], 1)

                # Verify full dossier bundle written cleanly
                for fname in ("REPORT.md", "report.html", "report.sarif", "audit.json", "proposal.json"):
                    self.assertTrue((out_dir / fname).is_file(), f"Missing {fname} in {out_dir}")

                # Verify SARIF tags include "rootbit" for vulnerable case
                sarif = json.loads((out_dir / "report.sarif").read_text(encoding="utf-8"))
                self.assertEqual(sarif["version"], "2.1.0")
                if label == "vuln":
                    rules = sarif["runs"][0]["tool"]["driver"]["rules"]
                    self.assertTrue(
                        any("rootbit" in r.get("properties", {}).get("tags", []) for r in rules),
                        f"Missing 'rootbit' tag in SARIF rules: {rules}",
                    )

                # approve-fv + verify live Lean 4
                prop_path = out_dir / "proposal.json"
                prop_data = json.loads(prop_path.read_text(encoding="utf-8"))
                appr_path = out_dir / "approval.json"
                verdict_path = out_dir / "leancat.verdict.axioms"

                r_appr = _run_cli(
                    "approve-fv",
                    str(prop_path),
                    case_dir,
                    "--digest",
                    prop_data["proposal_sha256"],
                    "--out",
                    str(appr_path),
                )
                self.assertEqual(r_appr.returncode, 0, r_appr.stderr)

                r_ver = _run_cli(
                    "verify",
                    str(prop_path),
                    str(appr_path),
                    case_dir,
                    "--verdict-out",
                    str(verdict_path),
                    "--json",
                )
                self.assertEqual(r_ver.returncode, 0, f"{r_ver.stderr}\n{r_ver.stdout}")
                vres = json.loads(r_ver.stdout)
                self.assertEqual(vres["verdict"], exp_verdict)
                _assert_zero_sorry_and_allowed_axioms(self, vres)
                self.assertTrue(verdict_path.is_file())
                self.assertNotIn("sorryAx", verdict_path.read_text(encoding="utf-8"))

    def test_cli_doctor_bench_and_ci_on_rootbit(self):
        # doctor --json exposes rootbit toolchain info cleanly
        r_doc = _run_cli("doctor", "--json")
        self.assertEqual(r_doc.returncode, 0, r_doc.stderr)
        doc = json.loads(r_doc.stdout)
        self.assertIn("rootbit", doc)
        self.assertIn("rootbit_installed", doc["rootbit"])
        self.assertIn("z3_available", doc["rootbit"])

        # bench --suite rootbit --json -> 12/12, 100% P/R/F1, 0% FPR
        r_bench = _run_cli("bench", "--suite", "rootbit", "--json")
        self.assertEqual(r_bench.returncode, 0, r_bench.stderr)
        bench_data = json.loads(r_bench.stdout)
        summary = bench_data["summary"]
        self.assertEqual(summary["total_cases"], 12)
        self.assertEqual(summary["tp"], 6)
        self.assertEqual(summary["tn"], 6)
        self.assertEqual(summary["fp"], 0)
        self.assertEqual(summary["fn"], 0)
        self.assertEqual(summary["precision"], 1.0)
        self.assertEqual(summary["recall"], 1.0)
        self.assertEqual(summary["f1"], 1.0)
        self.assertEqual(summary["false_positive_rate"], 0.0)

        # ci gate: fixed -> exit 0, vuln -> exit 1
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            r_ci_fixed = _run_cli("ci", str(ROOTBIT_EVALS / "rb-close-drain-fixed"), "--out-dir", str(tdp / "fixed"))
            self.assertEqual(r_ci_fixed.returncode, 0, r_ci_fixed.stderr)
            self.assertTrue((tdp / "fixed/report.sarif").is_file())
            self.assertTrue((tdp / "fixed/pr-comment.md").is_file())

            r_ci_vuln = _run_cli("ci", str(ROOTBIT_EVALS / "rb-close-drain-vuln"), "--out-dir", str(tdp / "vuln"))
            self.assertEqual(r_ci_vuln.returncode, 1, f"{r_ci_vuln.stdout}\n{r_ci_vuln.stderr}")
            self.assertIn("RB-003", (tdp / "vuln/pr-comment.md").read_text(encoding="utf-8"))

    def test_mcp_stdio_and_inprocess_on_rootbit(self):
        # 1. In-process MCPServer checks
        srv = MCPServer(root=ROOT)
        for tool_name, args, check_fn in [
            (
                "leancat_audit",
                {"path": "evals/solana/rootbit/rb-missing-owned-vuln"},
                lambda d: self.assertIn("RB-001", {f["rule_id"] for f in d["findings"]})
                or self.assertEqual(d["rootbit"]["program_count"], 1),
            ),
            (
                "leancat_verify",
                {"path": "evals/solana/rootbit/rb-missing-owned-fixed"},
                lambda d: self.assertEqual(d["verdict"], "VERIFIED_NO_SORRY"),
            ),
            (
                "leancat_verify",
                {"path": "evals/solana/rootbit/rb-missing-owned-vuln"},
                lambda d: self.assertEqual(d["verdict"], "COUNTEREXAMPLE_PROVED"),
            ),
            (
                "leancat_exploits",
                {"query": "rootbit"},
                lambda d: self.assertEqual(d["count"], 8),
            ),
            (
                "leancat_doctor",
                {},
                lambda d: self.assertIn("rootbit", d),
            ),
        ]:
            resp = srv.handle_message({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {"name": tool_name, "arguments": args},
            })
            res_obj = resp["result"]
            self.assertFalse(res_obj.get("isError", False), f"{tool_name} errored: {res_obj}")
            payload = json.loads(res_obj["content"][0]["text"])
            check_fn(payload)

        # 2. Live stdio `leancat mcp` subprocess check
        messages = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2025-03-26",
                    "capabilities": {},
                    "clientInfo": {"name": "rootbit-test", "version": "1.0"},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "leancat_audit",
                    "arguments": {"path": "evals/solana/rootbit/rb-close-drain-vuln"},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "leancat_verify",
                    "arguments": {"path": "evals/solana/rootbit/rb-close-drain-fixed"},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "leancat_exploits",
                    "arguments": {"query": "RB-003"},
                },
            },
        ]
        stdin_ndjson = "\n".join(json.dumps(m) for m in messages) + "\n"
        proc = _run_cli("mcp", "--root", str(ROOT), stdin_text=stdin_ndjson)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        replies = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
        self.assertEqual(len(replies), 4)
        audit_payload = json.loads(replies[1]["result"]["content"][0]["text"])
        verify_payload = json.loads(replies[2]["result"]["content"][0]["text"])
        exploits_payload = json.loads(replies[3]["result"]["content"][0]["text"])
        self.assertIn("RB-003", {f["rule_id"] for f in audit_payload["findings"]})
        self.assertEqual(verify_payload["verdict"], "VERIFIED_NO_SORRY")
        self.assertEqual(exploits_payload["count"], 1)

    def test_console_pty_open_rootbit_dir_and_single_file(self):
        with tempfile.TemporaryDirectory() as td:
            master, slave = pty.openpty()
            fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 100, 0, 0))
            env = {
                **os.environ,
                "TERM": "xterm-256color",
                "NO_COLOR": "1",
                "LEANCAT_CONFIG": str(Path(td) / "missing.json"),
            }
            for k in (
                "ANTHROPIC_API_KEY", "OPENAI_API_KEY", "GEMINI_API_KEY",
                "GOOGLE_API_KEY", "VENICE_API_KEY", "NOUS_API_KEY",
                "OPENROUTER_API_KEY", "OLLAMA_BASE_URL",
            ):
                env.pop(k, None)
            proc = subprocess.Popen(
                [sys.executable, str(CLI_SCRIPT), "console", "--open", str(ROOTBIT_EVALS / "rb-close-drain-vuln")],
                stdin=slave,
                stdout=slave,
                stderr=slave,
                env=env,
                cwd=str(ROOT),
            )
            os.close(slave)

            def read_until(marker: bytes, timeout: float = 10.0) -> bytes:
                buf = b""
                deadline = time.monotonic() + timeout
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
                if marker not in buf:
                    raise AssertionError(f"Expected {marker!r} in PTY output:\n{buf.decode(errors='replace')}")
                return buf

            try:
                out1 = read_until("› ".encode()).decode("utf-8", errors="replace")
                self.assertIn("RB-003", out1)
                self.assertIn("rootbit", out1.lower())
                os.write(
                    master,
                    f"/open {ROOTBIT_EVALS / 'rb-missing-owned-fixed/src/main.root'}\n".encode(),
                )
                out2 = read_until("› ".encode()).decode("utf-8", errors="replace")
                self.assertTrue(
                    "0 finding" in out2.lower() or "pass" in out2.lower() or "clean" in out2.lower(),
                    f"Expected clean audit output after /open fixed .root:\n{out2}",
                )
                os.write(master, b"/quit\n")
                self.assertEqual(proc.wait(5), 0)
            finally:
                os.close(master)
                if proc.poll() is None:
                    proc.kill()

    def test_html_xss_escaping_on_malicious_rootbit_comments_and_names(self):
        with tempfile.TemporaryDirectory() as td:
            proj = Path(td) / "evil_<script>alert(1)</script>"
            src_path = proj / "src/main.root"
            src_path.parent.mkdir(parents=True)
            src_path.write_text(
                "# <script>alert('top')</script>\n"
                "program evil_xss\n"
                "input n:u64\n"
                "account state mut balance:u64  # <img src=x onerror=alert(2)>\n"
                "account recipient mut\n"
                "state.balance = state.balance + n\n"
                "close(state, recipient)  # <script>alert(3)</script>\n"
                "accept\n",
                encoding="utf-8",
            )
            ws = ingest_target([str(proj)])
            rep, _ = run_security_audit(ws, allow_model_input=False)
            self.assertGreaterEqual(len(rep["findings"]), 2)

            html = render_html_report(rep)
            md = render_markdown_report(rep)
            sarif = render_sarif_report(rep)

            # Raw unescaped XSS payloads MUST NOT appear in HTML
            self.assertNotIn("<script>alert(1)</script>", html)
            self.assertNotIn("<script>alert(3)</script>", html)
            self.assertNotIn("<img src=x onerror=alert(2)>", html)
            # Escaped payloads MUST be present in HTML
            self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", html)
            self.assertIn("&lt;script&gt;alert(3)&lt;/script&gt;", html)
            self.assertIn("&lt;img src=x onerror=alert(2)&gt;", html)
            # Markdown and SARIF also render cleanly
            self.assertIn("RB-001", md)
            self.assertIn("RB-003", md)
            self.assertEqual(sarif["version"], "2.1.0")


if __name__ == "__main__":
    unittest.main()
