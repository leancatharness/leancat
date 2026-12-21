"""Comprehensive end-to-end integration tests for Solana Rattle (.rt) & Cross-Language Equivalence in LEAN CAT.

Covers:
1. Parser & Detectors (`RAT-001`–`RAT-008`):
   - All 8 real Solana `.rt` files in `/tmp/rootbit-inspect/compare/rattle/*.rt` (gracefully skipped if absent)
   - Both active Solana Rattle dialects (`lean-rattle` kernels & `rattlec` `#![dialect(Rust)]` / `#[entrypoint]` / `#[total]` / Unicode contracts)
   - Every rule `RAT-001`..`RAT-008` fires on its vulnerable pattern with 0 FPs on its fixed pattern
   - All 12 paired benchmarks in `evals/solana/rattle/` (dir + single-file sibling `.axioms` ingestion)
   - Exploit KB (`RATTLE_EXPLOIT_PATTERNS`, `EXP-RAT-001`..`EXP-RAT-008`) & backward-compat `search_exploits(None) == 12`
   - Fuzz/crash safety: malformed `.rt`, surrogate UTF-8, 2000-deep JSON in `antt-project.json` & `.axioms`, spaces in `.rt` paths
2. Live Lean 4 Verification (`0 sorryAx`, allowed axioms only):
   - Full `audit` -> `build_fv_proposal` -> `make_fv_approval` -> `verify_proposal` on all 12 Rattle benchmarks
     (6 `VERIFIED_NO_SORRY`, 6 `COUNTEREXAMPLE_PROVED`, `rattle_direct_lean_translation`, `[EXTERNAL_TRUST_BOUNDARY]`)
   - Adversarial reserved Lean keywords & injection strings in `.rt` names/contracts pass `audit_lean_source_safety`
     and verify cleanly in Lean 4 (`0 sorryAx`); negative `model_spec` ints rejected cleanly
   - Real Solana `.rt` corpus live Lean 4 verification (`0 sorryAx`) when `/tmp/rootbit-inspect` is present
3. Live Cross-Language Lean 4 Equivalence (`leancat equiv` + MCP `leancat_equiv`):
   - Matching `.rt` vs `.root` and `.rt` vs `.rs` kernels -> `EQUIVALENT_NO_SORRY` (`0 sorryAx`, live Lean 4)
   - Diverging kernels (floor vs ceil rounding, 30 bps vs 25 bps fee, div-before-mul vs mul-before-div) ->
     `DIVERGENCE_PROVED` with concrete counterexample (`0 sorryAx`, live Lean 4)
   - Adversarial reserved Lean keywords in equivalence function names (`0 sorryAx`)
   - Strict `--root` jail & symlink escape blocking on BOTH `left` and `right` paths (direct API + MCP)
4. CLI, Console PTY, Reports (MD/HTML/SARIF + XSS/ANSI/bidi), CI, Doctor, & MCP:
   - `leancat audit` -> `approve-fv` -> `verify`, `leancat equiv` (JSON + terminal), `leancat ci`,
     `leancat doctor --json`, `leancat bench --suite rattle --verify-lean --json`,
     `leancat mcp --print-skill rattle`, `leancat poc` skipping `RAT-*`
   - PTY console `/open` + `/propose` + `/approve` + `/verify` on `.rt`
   - Live MCP stdio subprocess + in-process `MCPServer` (`leancat_audit`, `leancat_verify`, `leancat_equiv`,
     `leancat_exploits`, `leancat_doctor`, `leancat_poc`, `resources/read("leancat://exploits/EXP-RAT-001")`)
   - HTML XSS / ANSI / bidi escaping & language-aware `Rattle` labels (no hardcoded `Rust` on pure-Rattle reports)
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

from leancat.analyze.rattle_detectors import (  # noqa: E402
    RATTLE_RULE_TAXONOMY,
    run_rattle_detectors,
)
from leancat.analyze.rattle_parser import (  # noqa: E402
    check_rattle_toolchain,
    parse_rattle_ir,
)
from leancat.audit import run_security_audit  # noqa: E402
from leancat.ci import render_pr_comment  # noqa: E402
from leancat.equivalence import (  # noqa: E402
    EQUIV_FORMAT,
    run_equivalence_check,
)
from leancat.html_report import _e as html_escape_clean, render_html_report  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402
from leancat.knowledge.rattle_exploits import (  # noqa: E402
    RATTLE_EXPLOIT_PATTERNS,
    format_rattle_knowledge_for_prompt,
    search_rattle_exploits,
)
from leancat.knowledge.retriever import search_exploits  # noqa: E402
from leancat.mcp import MCPServer  # noqa: E402
from leancat.propose import build_fv_proposal, make_fv_approval  # noqa: E402
from leancat.rattle_verify import (  # noqa: E402
    RATTLE_TEMPLATES,
    build_rattle_fv_candidates,
    synthesize_rattle_lean_model,
)
from leancat.reports import render_markdown_report, render_sarif_report  # noqa: E402
from leancat.verify import (  # noqa: E402
    ALLOWED_AXIOMS,
    audit_lean_source_safety,
    verify_proposal,
)

CLI_SCRIPT = ROOT / "leancat_cli.py"
RATTLE_EVALS = ROOT / "evals/solana/rattle"
REAL_RATTLE_CORPUS_DIR = Path("/tmp/rootbit-inspect/compare/rattle")
RATTLE_LAUNCHPAD_CORPUS_DIR = Path("/tmp/rattle-launchpad-inspect")

RATTLE_PAIRED_CASES = [
    ("rat-dropped-contract-vuln", {"RAT-001"}),
    ("rat-dropped-contract-fixed", set()),
    ("rat-extern-boundary-vuln", {"RAT-002"}),
    ("rat-extern-boundary-fixed", set()),
    ("rat-sentinel-zero-vuln", {"RAT-003"}),
    ("rat-sentinel-zero-fixed", set()),
    ("rat-arith-underflow-vuln", {"RAT-004"}),
    ("rat-arith-underflow-fixed", set()),
    ("rat-antt-escape-vuln", {"RAT-005"}),
    ("rat-antt-escape-fixed", set()),
    ("rat-vacuous-precond-vuln", {"RAT-008"}),
    ("rat-vacuous-precond-fixed", set()),
]

REAL_RATTLE_FILES = [
    "allocation.rt",
    "arithmetic.rt",
    "flags.rt",
    "ledger.rt",
    "order.rt",
    "pricing.rt",
    "risk.rt",
    "statistics.rt",
]


def _run_cli(
    *args: str,
    env: Dict[str, str] | None = None,
    stdin_text: str | None = None,
) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(CLI_SCRIPT), *args],
        text=True,
        input=stdin_text,
        capture_output=True,
        env=env,
        cwd=str(ROOT),
    )


def _clean_receipt_json(src_rel: str, src_text: str) -> str:
    sha = hashlib.sha256(src_text.encode("utf-8")).hexdigest()
    return json.dumps(
        {
            "verdict": ":verified",
            "source": src_rel,
            "sha256": sha,
            "source_hashes": {src_rel: sha},
            "holes": 0,
            "axioms": [],
        },
        indent=2,
    )


def _assert_zero_sorry_and_allowed_axioms(
    tc: unittest.TestCase, verify_result: Dict[str, Any]
) -> None:
    results = verify_result.get("results", [])
    tc.assertGreaterEqual(len(results), 1, f"Expected >= 1 theorem result: {verify_result}")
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


class TestRattleParserAndDetectors(unittest.TestCase):
    """1. Parser, detectors (`RAT-001`–`RAT-008`), real corpus, KB, and fuzz/crash safety."""

    @unittest.skipUnless(
        REAL_RATTLE_CORPUS_DIR.is_dir(),
        "/tmp/rootbit-inspect/compare/rattle not available",
    )
    def test_real_solana_rattle_corpus_parses_with_zero_errors(self):
        rt_files = sorted(REAL_RATTLE_CORPUS_DIR.glob("*.rt"))
        self.assertEqual(len(rt_files), 8, f"Expected 8 real .rt files, found {rt_files}")
        file_map = {p.name: p.read_text(encoding="utf-8") for p in rt_files}
        for expected in REAL_RATTLE_FILES:
            self.assertIn(expected, file_map)

        ir = parse_rattle_ir(file_map)
        self.assertEqual(len(ir.programs), 8)
        for prog in ir.programs:
            with self.subTest(file=prog.file):
                self.assertEqual(prog.parse_errors, [], f"Parse errors in {prog.file}: {prog.parse_errors}")
                self.assertGreaterEqual(len(prog.functions), 1, f"No functions parsed in {prog.file}")
                self.assertTrue(
                    any(fn.name == "run" for fn in prog.functions),
                    f"Expected `run` kernel in {prog.file}",
                )
        # Ensure detectors run cleanly with 0 crashes and no bogus RAT-004 FPs on bounded arithmetic
        findings = run_rattle_detectors(ir, file_map)
        rat004 = [f for f in findings if f.rule_id == "RAT-004"]
        self.assertEqual(rat004, [], f"Unexpected RAT-004 FPs on bounded real corpus: {rat004}")

    def test_parse_rattlec_dialect_constructs_and_toolchain_probe(self):
        src = (
            "#![dialect(Rust)]\n"
            "use sol::{AccountInfo, Pubkey, ProgramResult, sol_invoke_signed};\n"
            "\n"
            "extern \"sol\" {\n"
            "    fn sol_transfer(from: &mut AccountInfo, to: &mut AccountInfo, amt: u64) -> u64;\n"
            "}\n"
            "\n"
            "#[entrypoint]\n"
            "#[total]\n"
            "pub fn settle(authority: &AccountInfo, vault: &mut AccountInfo, dest: &mut AccountInfo, program_id: &Pubkey, amount: u64) -> ProgramResult\n"
            "requires { amount >= 1 ∧ amount <= 1000000 }\n"
            "ensures [vault_preserved] { vault.balance.new ≡ vault.balance.old - amount }\n"
            "{\n"
            "    if !authority.is_signer { return Err(1); }\n"
            "    if vault.owner != program_id { return Err(2); }\n"
            "    if !vault.is_writable { return Err(3); }\n"
            "    let (pda, _bump) = find_program_address(&[b\"vault\"], program_id);\n"
            "    if vault.key != pda { return Err(4); }\n"
            "    if vault.balance < amount { return Err(5); }\n"
            "    sol_transfer(vault, dest, amount);\n"
            "    Ok(())\n"
            "}\n"
        )
        receipt = _clean_receipt_json("src/main.rt", src)
        ir = parse_rattle_ir({"src/main.rt": src}, {"src/main.axioms": receipt})
        self.assertEqual(len(ir.programs), 1)
        prog = ir.programs[0]
        self.assertEqual(prog.parse_errors, [])
        self.assertIn(prog.dialect, ("rattlec", "hybrid"))
        self.assertEqual(len(prog.imports), 1)
        self.assertTrue(prog.imports[0].is_sol)
        self.assertEqual(len(prog.externs), 1)
        self.assertEqual(len(prog.functions), 1)
        fn = prog.functions[0]
        self.assertTrue(fn.is_pub and fn.is_entrypoint and fn.is_total)
        self.assertEqual(len(fn.contracts), 2)
        self.assertEqual(len(ir.receipts), 1)
        self.assertEqual(ir.receipts[0].verdict, "verified")
        self.assertFalse(ir.receipts[0].has_holes)
        self.assertFalse(ir.receipts[0].has_custom_axioms)

        summary = ir.summary_dict()
        for key in ("files", "functions", "contracts", "externs", "unsafe_blocks", "receipts", "languages"):
            self.assertIn(key, summary)
        self.assertEqual(summary["languages"], ["rattle"])

        tc = check_rattle_toolchain()
        for key in ("rattlec_installed", "rattlec_path", "rattler_installed", "antt_installed"):
            self.assertIn(key, tc)

    def test_all_12_paired_rattle_benchmarks_recall_and_zero_fps(self):
        for case_name, expected_rules in RATTLE_PAIRED_CASES:
            with self.subTest(case=case_name):
                case_dir = RATTLE_EVALS / case_name
                ws = ingest_target([str(case_dir)])
                self.assertIn("rattle", ws.languages)
                report, _ = run_security_audit(ws, allow_model_input=False)
                self.assertEqual(report["target"]["framework"], "rattle")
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

        # Single-file `.rt` ingestion must automatically load sibling `src/main.axioms` (0 FPs)
        single_rt = RATTLE_EVALS / "rat-dropped-contract-fixed/src/main.rt"
        ws_single = ingest_target([str(single_rt)])
        self.assertIn("rattle", ws_single.languages)
        self.assertGreaterEqual(len(ws_single.rattle_manifests), 1)
        rep_single, _ = run_security_audit(ws_single, allow_model_input=False)
        self.assertEqual(rep_single["findings"], [], f"Sibling receipt not loaded on single .rt: {rep_single['findings']}")

    def test_rat001_and_rat005_receipt_sha256_tamper_vs_match_and_escapes(self):
        clean_rt = (
            "#![dialect(Rust)]\n"
            "#[total]\n"
            "pub fn calc_fee(amount: u64, fee_bps: u64) -> u64\n"
            "requires { amount >= 1 ∧ amount <= 1000000 ∧ fee_bps <= 1000 }\n"
            "ensures [bounded] { result <= amount }\n"
            "{\n"
            "    (amount * fee_bps) / 10000\n"
            "}\n"
        )
        # 1. No receipt -> RAT-001 fires
        ir_no = parse_rattle_ir({"src/main.rt": clean_rt})
        f_no = run_rattle_detectors(ir_no, {"src/main.rt": clean_rt})
        self.assertIn("RAT-001", {f.rule_id for f in f_no})

        # 2. Matching clean JSON receipt -> 0 FPs
        good_receipt = _clean_receipt_json("src/main.rt", clean_rt)
        ir_ok = parse_rattle_ir({"src/main.rt": clean_rt}, {"src/main.axioms": good_receipt})
        f_ok = run_rattle_detectors(ir_ok, {"src/main.rt": clean_rt}, {"src/main.axioms": good_receipt})
        self.assertEqual(f_ok, [], f"Unexpected FPs on hash-matched clean receipt: {f_ok}")

        # 3. Tampered `.rt` against stale `.axioms` SHA-256 -> RAT-005 fires
        tampered_rt = clean_rt.replace("/ 10000", "/ 1000")
        ir_tamper = parse_rattle_ir({"src/main.rt": tampered_rt}, {"src/main.axioms": good_receipt})
        f_tamper = run_rattle_detectors(ir_tamper, {"src/main.rt": tampered_rt}, {"src/main.axioms": good_receipt})
        self.assertIn("RAT-005", {f.rule_id for f in f_tamper})

        # 4. `admit` and `postulate` escapes in `.rt` / `.antt` -> RAT-005 fires
        admit_rt = clean_rt.replace("(amount * fee_bps) / 10000", "admit(); (amount * fee_bps) / 10000")
        ir_admit = parse_rattle_ir(
            {"src/main.rt": admit_rt},
            {"src/main.axioms": _clean_receipt_json("src/main.rt", admit_rt), "src/proof.antt": "postulate fake_lemma : True\n"},
        )
        f_admit = run_rattle_detectors(ir_admit, {"src/main.rt": admit_rt})
        self.assertIn("RAT-005", {f.rule_id for f in f_admit})

        # 5. Text `.verdict` receipt with `:with-axioms` and `--allow-holes` -> RAT-005 fires
        bad_verdict = f":with-axioms\n--allow-holes\nsha256: {hashlib.sha256(clean_rt.encode()).hexdigest()}\n"
        ir_v = parse_rattle_ir({"src/main.rt": clean_rt}, {"src/main.verdict": bad_verdict})
        f_v = run_rattle_detectors(ir_v, {"src/main.rt": clean_rt}, {"src/main.verdict": bad_verdict})
        self.assertIn("RAT-005", {f.rule_id for f in f_v})

    def test_rat006_unsafe_unbounded_loop_and_4kb_stack_vs_fixed(self):
        vuln_src = (
            "#![dialect(Rust)]\n"
            "pub fn parse_accounts(raw_ptr: *const u8, n: u64) -> u64 {\n"
            "    let mut scratch: [u64; 600] = [0u64; 600];\n"
            "    let mut acc: u64 = 0;\n"
            "    unsafe {\n"
            "        let ptr = raw_ptr as *const u64;\n"
            "        acc = *ptr;\n"
            "    }\n"
            "    let mut i: u64 = 0;\n"
            "    while i < n {\n"
            "        scratch[0] = acc;\n"
            "        i = i + 1;\n"
            "    }\n"
            "    scratch[0]\n"
            "}\n"
        )
        ir_v = parse_rattle_ir({"src/main.rt": vuln_src})
        f_v = run_rattle_detectors(ir_v, {"src/main.rt": vuln_src})
        rat006 = [f for f in f_v if f.rule_id == "RAT-006"]
        self.assertGreaterEqual(len(rat006), 2, f"Expected unsafe/stack/loop RAT-006 findings, got: {f_v}")

        fixed_src = (
            "#![dialect(Rust)]\n"
            "#[total]\n"
            "pub fn sum_small(input: [u64; 4]) -> u64\n"
            "requires { input[0] <= 1000 ∧ input[1] <= 1000 ∧ input[2] <= 1000 ∧ input[3] <= 1000 }\n"
            "ensures [bounded] { result <= 4000 }\n"
            "{\n"
            "    let mut acc: u64 = 0;\n"
            "    for i in 0..4 {\n"
            "        acc = acc + input[i];\n"
            "    }\n"
            "    acc\n"
            "}\n"
        )
        rec = _clean_receipt_json("src/main.rt", fixed_src)
        ir_f = parse_rattle_ir({"src/main.rt": fixed_src}, {"src/main.axioms": rec})
        f_f = run_rattle_detectors(ir_f, {"src/main.rt": fixed_src}, {"src/main.axioms": rec})
        self.assertEqual(f_f, [], f"Unexpected FPs on fixed RAT-006 program: {f_f}")

    def test_rat007_oracle_slippage_and_token2022_economic_checks_vs_fixed(self):
        # 1. Vulnerable oracle (no staleness/confidence/positive check) + AMM swap (no min_out slippage)
        vuln_src = (
            "#![dialect(Rust)]\n"
            "pub fn swap_with_oracle(oracle_price: u64, amount_in: u64, reserve_in: u64, reserve_out: u64) -> u64 {\n"
            "    if amount_in == 0 || amount_in > 1000000 { return 0; }\n"
            "    if reserve_in == 0 || reserve_in > 1000000 || reserve_out > 1000000 { return 0; }\n"
            "    let amount_out = (amount_in * reserve_out) / (reserve_in + amount_in);\n"
            "    amount_out\n"
            "}\n"
        )
        ir_v = parse_rattle_ir({"src/main.rt": vuln_src})
        f_v = run_rattle_detectors(ir_v, {"src/main.rt": vuln_src})
        self.assertIn("RAT-007", {f.rule_id for f in f_v}, f"Expected RAT-007 on unguarded oracle/swap, got: {f_v}")

        # 2. Vulnerable Token-2022 transfer without extension/fee guard
        t22_vuln = (
            "#![dialect(Rust)]\n"
            "pub fn transfer_token2022(mint_info: u64, amount: u64) -> u64 {\n"
            "    if amount == 0 || amount > 1000000 { return 0; }\n"
            "    token_2022_transfer(mint_info, amount)\n"
            "}\n"
        )
        ir_t22 = parse_rattle_ir({"src/main.rt": t22_vuln})
        f_t22 = run_rattle_detectors(ir_t22, {"src/main.rt": t22_vuln})
        self.assertIn("RAT-007", {f.rule_id for f in f_t22}, f"Expected RAT-007 on unguarded Token-2022, got: {f_t22}")

        # 3. Fixed oracle + AMM swap with staleness, confidence, positive price, and min_out slippage check
        fixed_src = (
            "#![dialect(Rust)]\n"
            "#[total]\n"
            "pub fn swap_with_oracle(\n"
            "    oracle_price: u64,\n"
            "    oracle_conf: u64,\n"
            "    oracle_publish_time: u64,\n"
            "    clock_unix_timestamp: u64,\n"
            "    amount_in: u64,\n"
            "    min_amount_out: u64,\n"
            "    reserve_in: u64,\n"
            "    reserve_out: u64,\n"
            ") -> Result<u64, u64>\n"
            "requires { oracle_price > 0 ∧ amount_in >= 1 ∧ amount_in <= 1000000 ∧ reserve_in >= 1 ∧ reserve_in <= 1000000 ∧ reserve_out >= 1 ∧ reserve_out <= 1000000 }\n"
            "ensures [slippage_safe] { result == Err(1) || result == Err(2) || result == Err(3) || result >= Ok(min_amount_out) }\n"
            "{\n"
            "    if clock_unix_timestamp < oracle_publish_time || (clock_unix_timestamp - oracle_publish_time) > 30 { return Err(1); }\n"
            "    if oracle_conf * 100 > oracle_price { return Err(2); }\n"
            "    let amount_out = (amount_in * reserve_out) / (reserve_in + amount_in);\n"
            "    if amount_out < min_amount_out || amount_out == 0 { return Err(3); }\n"
            "    Ok(amount_out)\n"
            "}\n"
        )
        rec = _clean_receipt_json("src/main.rt", fixed_src)
        ir_f = parse_rattle_ir({"src/main.rt": fixed_src}, {"src/main.axioms": rec})
        f_f = run_rattle_detectors(ir_f, {"src/main.rt": fixed_src}, {"src/main.axioms": rec})
        self.assertFalse(
            any(f.rule_id == "RAT-007" for f in f_f),
            f"Unexpected RAT-007 FP on guarded oracle/swap: {f_f}",
        )

    def test_rat008_vacuous_preconditions_variants_vs_fixed(self):
        for label, req_clause in [
            ("contradictory_bounds", "x > 100 ∧ x < 50"),
            ("literal_false", "false"),
            ("eq_zero_and_gt_zero", "x == 0 && x > 0"),
        ]:
            with self.subTest(variant=label):
                src = (
                    "#![dialect(Rust)]\n"
                    "#[total]\n"
                    "pub fn deadlocked(x: u64) -> u64\n"
                    f"requires {{ {req_clause} }}\n"
                    "ensures [always] { result >= 1 }\n"
                    "{ x }\n"
                )
                rec = _clean_receipt_json("src/main.rt", src)
                ir = parse_rattle_ir({"src/main.rt": src}, {"src/main.axioms": rec})
                findings = run_rattle_detectors(ir, {"src/main.rt": src}, {"src/main.axioms": rec})
                self.assertIn("RAT-008", {f.rule_id for f in findings}, f"Missed RAT-008 for {label}: {findings}")

    def test_taxonomy_and_rattle_exploit_kb_backward_compat(self):
        for i in range(1, 9):
            self.assertIn(f"RAT-00{i}", RATTLE_RULE_TAXONOMY)
        self.assertEqual(len(RATTLE_EXPLOIT_PATTERNS), 8)
        ids = [p["id"] for p in RATTLE_EXPLOIT_PATTERNS]
        self.assertEqual(ids, [f"EXP-RAT-00{i}" for i in range(1, 9)])
        prompt_block = format_rattle_knowledge_for_prompt(["RAT-001", "RAT-005"])
        self.assertIn("RAT-001", prompt_block)
        self.assertIn("RAT-005", prompt_block)
        # Backward compat: search_exploits(None) remains 12 core Solana playbooks
        self.assertEqual(len(search_exploits(None)), 12)
        self.assertEqual(len(search_rattle_exploits(None)), 8)
        rat_hits = search_exploits("rattle")
        self.assertGreaterEqual(len(rat_hits), 8)
        rat5_hits = search_exploits("RAT-005")
        self.assertTrue(any(e["id"] == "EXP-RAT-005" for e in rat5_hits))

    def test_fuzz_and_crash_safety_malformed_surrogate_deep_json_and_spaced_paths(self):
        # 1. Malformed `.rt` (unclosed braces, unterminated string/comment, weird tokens)
        malformed = (
            "/* unterminated block comment\n"
            "pub fn broken(a: [u64; 9999999999999999999999999999999999]) -> {{{{\n"
            "requires { (((((((\n"
            "let s = \"unclosed string\n"
        )
        ir_mal = parse_rattle_ir({"src/bad.rt": malformed})
        f_mal = run_rattle_detectors(ir_mal, {"src/bad.rt": malformed})
        self.assertIsInstance(f_mal, list)

        # 2. Lone surrogate UTF-8 in `.rt` and `.axioms` (must NOT raise UnicodeEncodeError)
        surr_rt = "pub fn surr(x: u64) -> u64 { // bad byte \udcff\n x }\n"
        surr_ax = '{"verdict": ":verified", "source": "src/main.rt", "sha256": "' + ("0" * 64) + '", "note": "\udcff"}\n'
        ir_surr = parse_rattle_ir({"src/main.rt": surr_rt}, {"src/main.axioms": surr_ax})
        f_surr = run_rattle_detectors(ir_surr, {"src/main.rt": surr_rt}, {"src/main.axioms": surr_ax})
        self.assertIsInstance(f_surr, list)

        # 3. 2000-deep JSON in `antt-project.json` and `.axioms` (must NOT raise RecursionError)
        deep_json = '{"a":' * 2000 + "1" + "}" * 2000
        simple_rt = "pub fn ok(x: u64) -> u64 { x }\n"
        ir_deep = parse_rattle_ir(
            {"src/main.rt": simple_rt},
            {"antt-project.json": deep_json, "src/main.axioms": deep_json},
        )
        f_deep = run_rattle_detectors(
            ir_deep,
            {"src/main.rt": simple_rt},
            {"antt-project.json": deep_json, "src/main.axioms": deep_json},
        )
        self.assertIsInstance(f_deep, list)
        self.assertTrue(ir_deep.manifest_errors or any(r.parse_error for r in ir_deep.receipts))

        # 4. Spaces in `.rt` directory & filename paths (both dir and single-file ingestion + sibling receipt)
        fixed_rt = (RATTLE_EVALS / "rat-dropped-contract-fixed/src/main.rt").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            spaced_file = tdp / "my dir" / "my contract.rt"
            spaced_file.parent.mkdir(parents=True)
            spaced_file.write_text(fixed_rt, encoding="utf-8")
            (spaced_file.parent / "my contract.axioms").write_text(
                _clean_receipt_json("my dir/my contract.rt", fixed_rt),
                encoding="utf-8",
            )
            ws_dir = ingest_target([str(tdp)])
            self.assertIn("my dir/my contract.rt", ws_dir.rattle_files)
            rep_dir, _ = run_security_audit(ws_dir, allow_model_input=False)
            self.assertEqual(rep_dir["findings"], [], f"Unexpected FPs on spaced dir path: {rep_dir['findings']}")

            # Single-file spaced `.rt` path
            ws_file = ingest_target([str(spaced_file)])
            self.assertIn("my contract.rt", ws_file.rattle_files)
            rep_file, _ = run_security_audit(ws_file, allow_model_input=False)
            self.assertEqual(rep_file["findings"], [], f"Unexpected FPs on single spaced .rt: {rep_file['findings']}")


class TestRattleLiveLean4Verification(unittest.TestCase):
    """2. Live Lean 4 verification (`0 sorryAx`, allowed axioms, adversarial sanitization)."""

    def test_live_lean4_full_pipeline_all_12_rattle_benchmarks(self):
        verified_count = 0
        counterexample_count = 0
        for case_name, expected_rules in RATTLE_PAIRED_CASES:
            with self.subTest(case=case_name):
                ws = ingest_target([str(RATTLE_EVALS / case_name)])
                rep, ir = run_security_audit(ws, allow_model_input=False)
                prop = build_fv_proposal(rep, ir)
                self.assertEqual(prop["format"], "leancat.fv-plan.v1")
                self.assertGreaterEqual(len(prop["candidates"]), 1)
                for cand in prop["candidates"]:
                    self.assertIn(cand.get("template"), RATTLE_TEMPLATES)

                appr = make_fv_approval(prop)
                res = verify_proposal(prop, appr, ws.file_hashes)
                self.assertEqual(res["format"], "leancat.verify-result.v1")
                self.assertEqual(res.get("implementation_link"), "rattle_direct_lean_translation")
                _assert_zero_sorry_and_allowed_axioms(self, res)

                # External trust boundary notes for MIR->sBPF lowering & extern sol::*
                verdict_text = res.get("verdict_axioms_text", "")
                self.assertIn("EXTERNAL_TRUST_BOUNDARY", verdict_text)
                self.assertIn("MIR-to-sBPF", verdict_text)
                self.assertIn("extern sol::*", verdict_text)

                if expected_rules:
                    counterexample_count += 1
                    self.assertEqual(res["verdict"], "COUNTEREXAMPLE_PROVED", res)
                    self.assertTrue(
                        any(r["status"] == "disproved_in_model" for r in res["results"]),
                        res["results"],
                    )
                else:
                    verified_count += 1
                    self.assertEqual(res["verdict"], "VERIFIED_NO_SORRY", res)
                    self.assertTrue(
                        all(r["status"] == "proved" for r in res["results"]),
                        res["results"],
                    )

        self.assertEqual(verified_count, 6)
        self.assertEqual(counterexample_count, 6)

    def test_adversarial_reserved_lean_keywords_and_injections_safe_in_lean4(self):
        # 1. Reserved Lean keywords (`theorem`, `match`, `native_decide`) in clean `.rt`
        #    must synthesize safe Lean 4 and verify live as VERIFIED_NO_SORRY (0 sorryAx).
        tricky_clean_rt = (
            "#![dialect(Rust)]\n"
            "// /- sorry axiom unsafe native_decide -/\n"
            "#[total]\n"
            "pub fn theorem(match: u64, native_decide: u64) -> u64\n"
            "requires { match >= 1 ∧ match <= 1000000 ∧ native_decide <= 1000 }\n"
            "ensures [unsafe_theorem] { result <= match }\n"
            "{\n"
            "    (match * native_decide) / 10000\n"
            "}\n"
        )
        rec_clean = _clean_receipt_json("src/main.rt", tricky_clean_rt)
        ir = parse_rattle_ir({"src/main.rt": tricky_clean_rt}, {"src/main.axioms": rec_clean})
        findings = run_rattle_detectors(ir, {"src/main.rt": tricky_clean_rt}, {"src/main.axioms": rec_clean})
        self.assertEqual(findings, [], f"Unexpected FPs on reserved-keyword clean .rt: {findings}")
        cands = build_rattle_fv_candidates(ir, findings)
        self.assertGreaterEqual(len(cands), 1)
        lean_src, specs, meta = synthesize_rattle_lean_model(cands[0], index=1)
        audit_lean_source_safety(lean_src)
        self.assertGreaterEqual(len(specs), 1)
        self.assertIn("namespace", meta)

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            (tdp / "src").mkdir()
            (tdp / "src/main.rt").write_text(tricky_clean_rt, encoding="utf-8")
            (tdp / "src/main.axioms").write_text(rec_clean, encoding="utf-8")
            ws = ingest_target([str(tdp)])
            rep, pir = run_security_audit(ws, allow_model_input=False)
            prop = build_fv_proposal(rep, pir)
            appr = make_fv_approval(prop)
            res = verify_proposal(prop, appr, ws.file_hashes)
            self.assertEqual(res["verdict"], "VERIFIED_NO_SORRY", res)
            _assert_zero_sorry_and_allowed_axioms(self, res)

        # 2. Function literally named `sorry` triggers RAT-005 and still compiles safely
        #    in Lean 4 as COUNTEREXAMPLE_PROVED with 0 sorryAx (never leaks `sorry`).
        tricky_sorry_rt = (
            "#![dialect(Rust)]\n"
            "#[total]\n"
            "pub fn sorry(axiom: u64, fee_bps: u64) -> u64\n"
            "requires { axiom >= 1 ∧ axiom <= 1000000 ∧ fee_bps <= 1000 }\n"
            "ensures [bounded] { result <= axiom }\n"
            "{ (axiom * fee_bps) / 10000 }\n"
        )
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            (tdp / "src").mkdir()
            (tdp / "src/main.rt").write_text(tricky_sorry_rt, encoding="utf-8")
            (tdp / "src/main.axioms").write_text(_clean_receipt_json("src/main.rt", tricky_sorry_rt), encoding="utf-8")
            ws = ingest_target([str(tdp)])
            rep, pir = run_security_audit(ws, allow_model_input=False)
            prop = build_fv_proposal(rep, pir)
            appr = make_fv_approval(prop)
            res = verify_proposal(prop, appr, ws.file_hashes)
            self.assertEqual(res["verdict"], "COUNTEREXAMPLE_PROVED", res)
            _assert_zero_sorry_and_allowed_axioms(self, res)

        # Injection attempt directly in candidate target_symbol + negative model_spec ints
        inj_cand = {
            "id": "FV-RAT-INJ",
            "template": "rattle_contract_proof",
            "title": "Injection test",
            "target_symbol": 'sorry\naxiom evil : False\n-- s!"{(sorry : Nat)}"',
            "model_spec": {
                "profile": "rattle_fee_bps",
                "min_amount": 1,
                "max_amount": 10000,
                "max_fee_bps": 500,
                "scale": 10000,
            },
        }
        lean_inj, _, _ = synthesize_rattle_lean_model(inj_cand, index=2)
        audit_lean_source_safety(lean_inj)

        neg_cand = {
            "id": "FV-RAT-NEG",
            "template": "rattle_contract_proof",
            "title": "Negative spec test",
            "target_symbol": "neg_fee",
            "model_spec": {
                "profile": "rattle_fee_bps",
                "min_amount": -5,
                "max_amount": 1000,
                "max_fee_bps": 100,
                "scale": 10000,
            },
        }
        with self.assertRaises(ValueError):
            synthesize_rattle_lean_model(neg_cand, index=3)

    @unittest.skipUnless(
        REAL_RATTLE_CORPUS_DIR.is_dir(),
        "/tmp/rootbit-inspect/compare/rattle not available",
    )
    def test_real_rattle_corpus_live_lean4_zero_sorry(self):
        for fname in ("pricing.rt", "arithmetic.rt", "ledger.rt"):
            with self.subTest(file=fname):
                ws = ingest_target([str(REAL_RATTLE_CORPUS_DIR / fname)])
                rep, ir = run_security_audit(ws, allow_model_input=False)
                prop = build_fv_proposal(rep, ir)
                self.assertGreaterEqual(len(prop["candidates"]), 1)
                appr = make_fv_approval(prop)
                res = verify_proposal(prop, appr, ws.file_hashes)
                self.assertIn(res["verdict"], ("VERIFIED_NO_SORRY", "COUNTEREXAMPLE_PROVED"), res)
                _assert_zero_sorry_and_allowed_axioms(self, res)


class TestCrossLanguageLean4Equivalence(unittest.TestCase):
    """3. Live Cross-Language Lean 4 Equivalence (`leancat equiv` + MCP `leancat_equiv` + `--root` jail)."""

    def test_live_lean4_equivalent_rattle_vs_rootbit_and_rattle_vs_rust(self):
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)

            # Pair A: Rattle (.rt) 30/10000 vs Rootbit (.root) 3/1000 bps fee -> EQUIVALENT_NO_SORRY
            rt_fee = tdp / "fee.rt"
            root_fee = tdp / "fee.root"
            rs_fee = tdp / "fee.rs"
            rt_fee.write_text(
                "pub fn calc_fee(amount: u64) -> u64 {\n"
                "    if amount == 0 || amount > 1000000 { return 0; }\n"
                "    (amount * 30) / 10000\n"
                "}\n",
                encoding="utf-8",
            )
            root_fee.write_text(
                "program fee_demo\n"
                "input amount:u64\n"
                "fn calc_fee(amount) = muldiv(amount, 3, 1000)\n"
                "accept\n",
                encoding="utf-8",
            )
            rs_fee.write_text(
                "pub fn calc_fee(amount: u64) -> u64 {\n"
                "    (amount * 30) / 10000\n"
                "}\n",
                encoding="utf-8",
            )

            res_rt_root = run_equivalence_check(str(rt_fee), str(root_fee))
            self.assertEqual(res_rt_root["format"], EQUIV_FORMAT)
            self.assertEqual(res_rt_root["verdict"], "EQUIVALENT_NO_SORRY", res_rt_root)
            self.assertTrue(res_rt_root["equivalent"])
            self.assertTrue(res_rt_root["lean_verified"])
            _assert_zero_sorry_and_allowed_axioms(self, res_rt_root)

            res_rt_rs = run_equivalence_check(str(rt_fee), str(rs_fee))
            self.assertEqual(res_rt_rs["verdict"], "EQUIVALENT_NO_SORRY", res_rt_rs)
            self.assertTrue(res_rt_rs["equivalent"])
            _assert_zero_sorry_and_allowed_axioms(self, res_rt_rs)

            # Pair B: Rattle (.rt) AMM 997/1000 vs Rootbit (.root) AMM 9970/10000 -> EQUIVALENT_NO_SORRY
            rt_amm = tdp / "amm.rt"
            root_amm = tdp / "amm.root"
            rt_amm.write_text(
                "pub fn swap_out(dx: u64, rx: u64, ry: u64) -> u64 {\n"
                "    (dx * 997 * ry) / (rx * 1000 + dx * 997)\n"
                "}\n",
                encoding="utf-8",
            )
            root_amm.write_text(
                "program amm_demo\n"
                "input dx:u64\n"
                "fn swap_out(dx, rx, ry) = (dx * 9970 * ry) / (rx * 10000 + dx * 9970)\n"
                "accept\n",
                encoding="utf-8",
            )
            res_amm = run_equivalence_check(str(rt_amm), str(root_amm))
            self.assertEqual(res_amm["verdict"], "EQUIVALENT_NO_SORRY", res_amm)
            _assert_zero_sorry_and_allowed_axioms(self, res_amm)

    def test_live_lean4_divergence_proved_fee_rounding_and_div_mul(self):
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)

            # 1. Fee divergence: 30 bps (.rt) vs 25 bps (.rs) -> DIVERGENCE_PROVED
            rt_30 = tdp / "fee30.rt"
            rs_25 = tdp / "fee25.rs"
            rt_30.write_text("pub fn fee(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")
            rs_25.write_text("pub fn fee(x: u64) -> u64 { (x * 25) / 10000 }\n", encoding="utf-8")
            res_fee = run_equivalence_check(str(rt_30), str(rs_25))
            self.assertEqual(res_fee["verdict"], "DIVERGENCE_PROVED", res_fee)
            self.assertFalse(res_fee["equivalent"])
            self.assertIsNotNone(res_fee["comparison"]["witness"])
            _assert_zero_sorry_and_allowed_axioms(self, res_fee)

            # 2. Rounding divergence: floor muldiv (.rt) vs ceil muldiv (.rs) -> DIVERGENCE_PROVED
            rt_floor = tdp / "floor.rt"
            rs_ceil = tdp / "ceil.rs"
            rt_floor.write_text(
                "pub fn ratio(a: u64, b: u64, d: u64) -> u64 { (a * b) / d }\n",
                encoding="utf-8",
            )
            rs_ceil.write_text(
                "pub fn ratio(a: u64, b: u64, d: u64) -> u64 { (a * b + d - 1) / d }\n",
                encoding="utf-8",
            )
            res_round = run_equivalence_check(str(rt_floor), str(rs_ceil))
            self.assertEqual(res_round["verdict"], "DIVERGENCE_PROVED", res_round)
            self.assertFalse(res_round["equivalent"])
            self.assertIsNotNone(res_round["comparison"]["witness"])
            _assert_zero_sorry_and_allowed_axioms(self, res_round)

            # 3. Operation order divergence: div-before-mul (.rt) vs mul-before-div (.root) -> DIVERGENCE_PROVED
            rt_divmul = tdp / "divmul.rt"
            root_muldiv = tdp / "muldiv.root"
            rt_divmul.write_text(
                "pub fn share(a: u64, b: u64, c: u64) -> u64 { (a / b) * c }\n",
                encoding="utf-8",
            )
            root_muldiv.write_text(
                "program share_demo\n"
                "fn share(a, b, c) = muldiv(a, c, b)\n"
                "accept\n",
                encoding="utf-8",
            )
            res_order = run_equivalence_check(str(rt_divmul), str(root_muldiv))
            self.assertEqual(res_order["verdict"], "DIVERGENCE_PROVED", res_order)
            self.assertFalse(res_order["equivalent"])
            _assert_zero_sorry_and_allowed_axioms(self, res_order)

    def test_equiv_reserved_lean_keywords_in_function_name_safe(self):
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            left = tdp / "sorry.rt"
            right = tdp / "axiom.rs"
            left.write_text("pub fn sorry(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")
            right.write_text("pub fn axiom(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")
            res = run_equivalence_check(str(left), str(right))
            self.assertEqual(res["verdict"], "EQUIVALENT_NO_SORRY", res)
            _assert_zero_sorry_and_allowed_axioms(self, res)

    def test_mcp_and_engine_root_jail_blocks_traversal_and_symlinks_on_both_sides(self):
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            jail = base / "workspace"
            outside = base / "outside"
            jail.mkdir()
            outside.mkdir()

            in_rt = jail / "left.rt"
            in_rs = jail / "right.rs"
            out_secret = outside / "secret.rs"
            in_rt.write_text("pub fn fee(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")
            in_rs.write_text("pub fn fee(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")
            out_secret.write_text("pub fn fee(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")

            sym_left = jail / "sym_left.rt"
            sym_right = jail / "sym_right.rs"
            sym_dir = jail / "sym_dir"
            os.symlink(out_secret, sym_left)
            os.symlink(out_secret, sym_right)
            os.symlink(outside, sym_dir)

            srv = MCPServer(root=jail)

            # Sanity: inside-jail equivalence works cleanly
            ok_resp = srv.handle_message({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {
                    "name": "leancat_equiv",
                    "arguments": {"left": "left.rt", "right": "right.rs", "verify_lean": False},
                },
            })
            self.assertFalse(ok_resp["result"].get("isError", False), ok_resp)

            blocked_pairs = [
                ("../outside/secret.rs", "right.rs"),
                ("left.rt", "../outside/secret.rs"),
                ("sym_left.rt", "right.rs"),
                ("left.rt", "sym_right.rs"),
                ("sym_dir/secret.rs", "right.rs"),
                ("left.rt", "sym_dir/secret.rs"),
                (str(out_secret), "right.rs"),
                ("left.rt", str(out_secret)),
            ]
            for left_arg, right_arg in blocked_pairs:
                with self.subTest(left=left_arg, right=right_arg):
                    # 1. MCP tool must reject with isError=True
                    resp = srv.handle_message({
                        "jsonrpc": "2.0",
                        "id": 2,
                        "method": "tools/call",
                        "params": {
                            "name": "leancat_equiv",
                            "arguments": {"left": left_arg, "right": right_arg, "verify_lean": False},
                        },
                    })
                    self.assertTrue(
                        resp["result"].get("isError", False),
                        f"MCP leancat_equiv failed to block ({left_arg}, {right_arg}): {resp}",
                    )
                    # 2. Direct engine with allowed_root must raise ValueError
                    with self.assertRaises(ValueError, msg=f"Engine failed to block ({left_arg}, {right_arg})"):
                        run_equivalence_check(left_arg, right_arg, verify_lean=False, allowed_root=jail)


class TestRattleCliReportsCiConsoleDoctorMcp(unittest.TestCase):
    """4. CLI, Console PTY, Reports (MD/HTML/SARIF + XSS/ANSI/bidi), CI, Doctor, & MCP."""

    def test_cli_audit_approve_verify_reports_and_poc_skip_on_rattle(self):
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            for label, case_name, exp_verdict in [
                ("fixed", "rat-dropped-contract-fixed", "VERIFIED_NO_SORRY"),
                ("vuln", "rat-dropped-contract-vuln", "COUNTEREXAMPLE_PROVED"),
            ]:
                case_dir = str(RATTLE_EVALS / case_name)
                out_dir = tdp / f"out_{label}"
                r_audit = _run_cli("audit", case_dir, "--out-dir", str(out_dir), "--format", "json")
                self.assertEqual(r_audit.returncode, 0, r_audit.stderr)
                bundle = json.loads(r_audit.stdout)
                self.assertIn("rattle", bundle["audit"])
                self.assertEqual(bundle["audit"]["target"]["framework"], "rattle")

                for fname in ("REPORT.md", "report.html", "report.sarif", "audit.json", "proposal.json"):
                    self.assertTrue((out_dir / fname).is_file(), f"Missing {fname} in {out_dir}")

                # Check pure-Rattle reports use Rattle labels and do NOT say "PATCH IN RUST"
                html_txt = (out_dir / "report.html").read_text(encoding="utf-8")
                md_txt = (out_dir / "REPORT.md").read_text(encoding="utf-8")
                self.assertIn("Rattle", html_txt)
                self.assertIn("Rattle", md_txt)
                self.assertNotIn("PATCH IN RUST", html_txt)
                self.assertNotIn("Rust-only", html_txt)

                sarif = json.loads((out_dir / "report.sarif").read_text(encoding="utf-8"))
                self.assertEqual(sarif["version"], "2.1.0")
                if label == "vuln":
                    rules = sarif["runs"][0]["tool"]["driver"]["rules"]
                    self.assertTrue(
                        any("rattle" in r.get("properties", {}).get("tags", []) for r in rules),
                        f"Missing 'rattle' tag in SARIF rules: {rules}",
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
                verdict_body = verdict_path.read_text(encoding="utf-8")
                self.assertNotIn("sorryAx", verdict_body)
                self.assertIn("EXTERNAL_TRUST_BOUNDARY", verdict_body)

            # `leancat poc` skips RAT-* cleanly on pure-Rattle targets
            r_poc = _run_cli("poc", str(RATTLE_EVALS / "rat-dropped-contract-vuln"), "--json")
            self.assertEqual(r_poc.returncode, 0, r_poc.stderr)
            poc_data = json.loads(r_poc.stdout)
            self.assertEqual(poc_data.get("poc_count", 0), 0)

    def test_cli_equiv_doctor_bench_ci_and_print_skill_rattle(self):
        # 1. `leancat doctor --json` exposes `rattle` toolchain info
        r_doc = _run_cli("doctor", "--json")
        self.assertEqual(r_doc.returncode, 0, r_doc.stderr)
        doc = json.loads(r_doc.stdout)
        self.assertIn("rattle", doc)
        for key in ("rattlec_installed", "rattler_installed", "antt_installed"):
            self.assertIn(key, doc["rattle"])

        # 2. `leancat mcp --print-skill rattle` serves integrations/rattle/SKILL.md
        r_skill = _run_cli("mcp", "--print-skill", "rattle")
        self.assertEqual(r_skill.returncode, 0, r_skill.stderr)
        self.assertIn("name: leancat-rattle", r_skill.stdout)
        self.assertIn("leancat_audit", r_skill.stdout)
        self.assertIn("leancat_verify", r_skill.stdout)
        self.assertIn("leancat_equiv", r_skill.stdout)

        # 3. `leancat bench --suite rattle --verify-lean --json`
        r_bench = _run_cli("bench", "--suite", "rattle", "--verify-lean", "--json")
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
        lean_sum = bench_data.get("lean_verification") or {}
        self.assertEqual(lean_sum.get("verified_no_sorry"), 6)
        self.assertEqual(lean_sum.get("counterexample_proved"), 6)
        self.assertEqual(lean_sum.get("failed"), 0)
        self.assertTrue(lean_sum.get("zero_sorry_all"))

        # 4. `leancat equiv --json` (equivalent + diverging + terminal output)
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            f_rt = tdp / "fee.rt"
            f_root = tdp / "fee.root"
            f_rs_div = tdp / "fee_div.rs"
            f_rt.write_text("pub fn calc_fee(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")
            f_root.write_text("program p\nfn calc_fee(x) = muldiv(x, 3, 1000)\naccept\n", encoding="utf-8")
            f_rs_div.write_text("pub fn calc_fee(x: u64) -> u64 { (x * 25) / 10000 }\n", encoding="utf-8")

            r_eq = _run_cli("equiv", str(f_rt), str(f_root), "--json")
            self.assertEqual(r_eq.returncode, 0, r_eq.stderr)
            eq_data = json.loads(r_eq.stdout)
            self.assertEqual(eq_data["verdict"], "EQUIVALENT_NO_SORRY")
            _assert_zero_sorry_and_allowed_axioms(self, eq_data)

            r_div = _run_cli("equiv", str(f_rt), str(f_rs_div), "--json")
            self.assertEqual(r_div.returncode, 0, r_div.stderr)
            div_data = json.loads(r_div.stdout)
            self.assertEqual(div_data["verdict"], "DIVERGENCE_PROVED")
            _assert_zero_sorry_and_allowed_axioms(self, div_data)

            # Terminal rendering must show real function name, kernel family, and witness (not `? [unknown]`)
            r_div_term = _run_cli("equiv", str(f_rt), str(f_rs_div))
            self.assertEqual(r_div_term.returncode, 0, r_div_term.stderr)
            self.assertIn("DIVERGENCE_PROVED", r_div_term.stdout)
            self.assertIn("calc_fee", r_div_term.stdout)
            self.assertIn("bps_fee", r_div_term.stdout)
            self.assertNotIn("? [unknown]", r_div_term.stdout)

            # 5. `leancat ci`: fixed -> exit 0, vuln -> exit 1
            r_ci_fixed = _run_cli("ci", str(RATTLE_EVALS / "rat-dropped-contract-fixed"), "--out-dir", str(tdp / "ci_fixed"))
            self.assertEqual(r_ci_fixed.returncode, 0, r_ci_fixed.stderr)
            self.assertTrue((tdp / "ci_fixed/report.sarif").is_file())
            self.assertTrue((tdp / "ci_fixed/pr-comment.md").is_file())

            r_ci_vuln = _run_cli("ci", str(RATTLE_EVALS / "rat-dropped-contract-vuln"), "--out-dir", str(tdp / "ci_vuln"))
            self.assertEqual(r_ci_vuln.returncode, 1, f"{r_ci_vuln.stdout}\n{r_ci_vuln.stderr}")
            self.assertIn("RAT-001", (tdp / "ci_vuln/pr-comment.md").read_text(encoding="utf-8"))

            # 6. Polyglot CI PR comment (.rs + .root + .rt + .lean) includes Rattle
            poly = tdp / "polyglot"
            (poly / "programs/demo/src").mkdir(parents=True)
            (poly / "programs/demo/src/lib.rs").write_text(
                "use anchor_lang::prelude::*;\n"
                "#[program]\npub mod demo {\n  use super::*;\n  pub fn noop(_ctx: Context<Noop>) -> Result<()> { Ok(()) }\n}\n"
                "#[derive(Accounts)]\npub struct Noop<'info> { pub user: Signer<'info> }\n",
                encoding="utf-8",
            )
            (poly / "proofs").mkdir(parents=True)
            (poly / "proofs/Spec.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (poly / "rattle").mkdir(parents=True)
            (poly / "rattle/main.rt").write_text(
                (RATTLE_EVALS / "rat-dropped-contract-vuln/src/main.rt").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            ws_poly = ingest_target([str(poly)])
            rep_poly, ir_poly = run_security_audit(ws_poly, allow_model_input=False)
            prop_poly = build_fv_proposal(rep_poly, ir_poly)
            pr_md = render_pr_comment(rep_poly, prop_poly, fail_on="high", failed=True)
            self.assertIn("Rattle", pr_md)
            self.assertIn("Lean 4", pr_md)

    def test_mcp_live_subprocess_and_inprocess_on_rattle_and_equiv(self):
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            (tdp / "left.rt").write_text("pub fn fee(x: u64) -> u64 { (x * 30) / 10000 }\n", encoding="utf-8")
            (tdp / "right.root").write_text("program p\nfn fee(x) = muldiv(x, 3, 1000)\naccept\n", encoding="utf-8")
            (tdp / "div.rs").write_text("pub fn fee(x: u64) -> u64 { (x * 25) / 10000 }\n", encoding="utf-8")

            # 1. In-process MCPServer checks on repo ROOT
            srv = MCPServer(root=ROOT)
            tools_resp = srv.handle_message({"jsonrpc": "2.0", "id": 1, "method": "tools/list", "params": {}})
            tool_names = [t["name"] for t in tools_resp["result"]["tools"]]
            self.assertEqual(len(tool_names), 9)
            self.assertIn("leancat_equiv", tool_names)

            # resources/list remains 12 while resources/read supports EXP-RAT-001..008
            res_list = srv.handle_message({"jsonrpc": "2.0", "id": 2, "method": "resources/list", "params": {}})
            self.assertEqual(len(res_list["result"]["resources"]), 12)

            res_read = srv.handle_message({
                "jsonrpc": "2.0",
                "id": 3,
                "method": "resources/read",
                "params": {"uri": "leancat://exploits/EXP-RAT-001"},
            })
            self.assertNotIn("error", res_read, res_read)
            self.assertIn("EXP-RAT-001", res_read["result"]["contents"][0]["text"])

            # leancat_poc skips RAT-* cleanly
            poc_resp = srv.handle_message({
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "leancat_poc",
                    "arguments": {"path": "evals/solana/rattle/rat-dropped-contract-vuln"},
                },
            })
            self.assertFalse(poc_resp["result"].get("isError", False), poc_resp)
            poc_payload = json.loads(poc_resp["result"]["content"][0]["text"])
            self.assertEqual(poc_payload["poc_count"], 0)
            self.assertIn("RAT-*", poc_payload.get("note", ""))

            # 2. Live stdio `leancat mcp --root <ROOT>` subprocess
            messages = [
                {
                    "jsonrpc": "2.0",
                    "id": 1,
                    "method": "initialize",
                    "params": {
                        "protocolVersion": "2025-03-26",
                        "capabilities": {},
                        "clientInfo": {"name": "rattle-verifier", "version": "1.0"},
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "tools/call",
                    "params": {
                        "name": "leancat_audit",
                        "arguments": {"path": "evals/solana/rattle/rat-extern-boundary-vuln"},
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 3,
                    "method": "tools/call",
                    "params": {
                        "name": "leancat_verify",
                        "arguments": {"path": "evals/solana/rattle/rat-extern-boundary-fixed"},
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 4,
                    "method": "tools/call",
                    "params": {
                        "name": "leancat_exploits",
                        "arguments": {"query": "RAT-002"},
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 5,
                    "method": "resources/read",
                    "params": {"uri": "leancat://exploits/EXP-RAT-001"},
                },
                {
                    "jsonrpc": "2.0",
                    "id": 6,
                    "method": "tools/call",
                    "params": {"name": "leancat_doctor", "arguments": {}},
                },
            ]
            stdin_ndjson = "\n".join(json.dumps(m) for m in messages) + "\n"
            proc = _run_cli("mcp", "--root", str(ROOT), stdin_text=stdin_ndjson)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            replies = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
            self.assertEqual(len(replies), 6)

            audit_payload = json.loads(replies[1]["result"]["content"][0]["text"])
            verify_payload = json.loads(replies[2]["result"]["content"][0]["text"])
            exploits_payload = json.loads(replies[3]["result"]["content"][0]["text"])
            res_payload = replies[4]["result"]["contents"][0]["text"]
            doc_payload = json.loads(replies[5]["result"]["content"][0]["text"])

            self.assertIn("RAT-002", {f["rule_id"] for f in audit_payload["findings"]})
            self.assertIn("rattle", audit_payload)
            self.assertEqual(verify_payload["verdict"], "VERIFIED_NO_SORRY")
            self.assertTrue(any(e["id"] == "EXP-RAT-002" for e in exploits_payload["exploits"]))
            self.assertIn("EXP-RAT-001", res_payload)
            self.assertIn("rattle", doc_payload)

            # 3. Live stdio `leancat mcp --root <tdp>` subprocess for `leancat_equiv` (equiv + diverge + jail)
            equiv_msgs = [
                {
                    "jsonrpc": "2.0",
                    "id": 10,
                    "method": "tools/call",
                    "params": {
                        "name": "leancat_equiv",
                        "arguments": {"left": "left.rt", "right": "right.root"},
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 11,
                    "method": "tools/call",
                    "params": {
                        "name": "leancat_equiv",
                        "arguments": {"left": "left.rt", "right": "div.rs"},
                    },
                },
                {
                    "jsonrpc": "2.0",
                    "id": 12,
                    "method": "tools/call",
                    "params": {
                        "name": "leancat_equiv",
                        "arguments": {"left": "../outside.rt", "right": "right.root"},
                    },
                },
            ]
            proc_eq = _run_cli(
                "mcp", "--root", str(tdp), stdin_text="\n".join(json.dumps(m) for m in equiv_msgs) + "\n"
            )
            self.assertEqual(proc_eq.returncode, 0, proc_eq.stderr)
            eq_replies = [json.loads(line) for line in proc_eq.stdout.splitlines() if line.strip()]
            self.assertEqual(len(eq_replies), 3)
            eq_ok = json.loads(eq_replies[0]["result"]["content"][0]["text"])
            eq_div = json.loads(eq_replies[1]["result"]["content"][0]["text"])
            self.assertEqual(eq_ok["verdict"], "EQUIVALENT_NO_SORRY")
            self.assertEqual(eq_div["verdict"], "DIVERGENCE_PROVED")
            self.assertTrue(eq_replies[2]["result"].get("isError", False))

    def test_console_pty_open_and_verify_on_rattle(self):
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
                [sys.executable, str(CLI_SCRIPT), "console", "--open", str(RATTLE_EVALS / "rat-dropped-contract-vuln")],
                stdin=slave,
                stdout=slave,
                stderr=slave,
                env=env,
                cwd=str(ROOT),
            )
            os.close(slave)

            def read_until(marker: bytes, timeout: float = 20.0) -> bytes:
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
                self.assertIn("RAT-001", out1)
                self.assertIn("rattle", out1.lower())

                os.write(
                    master,
                    f"/open {RATTLE_EVALS / 'rat-dropped-contract-fixed/src/main.rt'}\n".encode(),
                )
                out2 = read_until("› ".encode()).decode("utf-8", errors="replace")
                self.assertTrue(
                    "0 finding" in out2.lower() or "pass" in out2.lower() or "clean" in out2.lower(),
                    f"Expected clean audit after /open fixed .rt:\n{out2}",
                )

                os.write(master, b"/propose\n")
                read_until("› ".encode())
                os.write(master, b"/approve\n")
                read_until(b"APPROVE")
                os.write(master, b"APPROVE\n")
                read_until("› ".encode())
                os.write(master, b"/verify\n")
                out_ver = read_until("› ".encode(), timeout=30.0).decode("utf-8", errors="replace")
                self.assertNotIn("Command not recognized", out_ver)
                self.assertTrue(
                    "VERIFIED_NO_SORRY" in out_ver or "verified" in out_ver.lower(),
                    f"Expected VERIFIED_NO_SORRY from /verify on .rt:\n{out_ver}",
                )
                os.write(master, b"/quit\n")
                self.assertEqual(proc.wait(5), 0)
            finally:
                os.close(master)
                if proc.poll() is None:
                    proc.kill()

    def test_html_xss_ansi_and_bidi_escaping_on_malicious_rattle_source(self):
        with tempfile.TemporaryDirectory() as td:
            proj = Path(td) / "evil_<script>alert(1)</script>"
            src_path = proj / "src/main.rt"
            src_path.parent.mkdir(parents=True)
            src_path.write_text(
                "#![dialect(Rust)]\n"
                "// \x1b[31mred\x1b[0m\x07\u202e<script>alert('top')</script>\n"
                "#[total]\n"
                "pub fn evil_fn(x: u64) -> u64\n"
                "requires { x > 100 ∧ x < 50 } // <img src=x onerror=alert(2)>\n"
                "ensures [bad] { result > 0 }\n"
                "{\n"
                "    admit(); // <script>alert(3)</script>\n"
                "    0\n"
                "}\n",
                encoding="utf-8",
            )
            ws = ingest_target([str(proj)])
            rep, _ = run_security_audit(ws, allow_model_input=False)
            self.assertGreaterEqual(len(rep["findings"]), 2)

            html = render_html_report(rep)
            md = render_markdown_report(rep)
            sarif = render_sarif_report(rep)

            # Raw unescaped XSS payloads and ANSI/BEL/bidi control chars MUST NOT appear in HTML
            self.assertNotIn("<script>alert(1)</script>", html)
            self.assertNotIn("<script>alert(3)</script>", html)
            self.assertNotIn("<img src=x onerror=alert(2)>", html)
            self.assertNotIn("\x1b", html)
            self.assertNotIn("\x07", html)
            self.assertNotIn("\u202e", html)
            # Escaped XSS payload MUST appear safely
            self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", html)
            # Direct `_e()` check
            self.assertEqual(
                html_escape_clean("\x1b[31mred\x1b[0m\x07\u202e<b>x</b>"),
                "red&lt;b&gt;x&lt;/b&gt;",
            )
            self.assertIn("RAT-005", md)
            self.assertEqual(sarif["version"], "2.1.0")


class TestRattleSvmRealWorldCalibration(unittest.TestCase):
    """5. Paired real-world `rattle-svm` idioms (safe vs vulnerable) calibrated on Rattle-Launchpad."""

    @staticmethod
    def _rules_for(src: str, relpath: str = "src/main.rt") -> set:
        ir = parse_rattle_ir({relpath: src})
        findings = run_rattle_detectors(ir, {relpath: src})
        return {f.rule_id for f in findings}

    @staticmethod
    def _findings_for(src: str, relpath: str = "src/main.rt") -> List[Any]:
        ir = parse_rattle_ir({relpath: src})
        return run_rattle_detectors(ir, {relpath: src})

    def test_rat008_allowlist_inequality_chain_safe_vs_contradiction_vuln(self):
        # SAFE: chained `!=` allowlist (`count ∉ {9, 10, 11}`) + nested branch allowlist guard
        safe_allowlist = (
            "use sol::*;\n"
            "const WRONG_ACCOUNT_COUNT: u64 = 2;\n"
            "const REFERRER_NOT_ALLOWED: u64 = 31;\n"
            "fn trade_counts(count: u64, referrer: u64, allowlist: bool) -> u64 {\n"
            "    if count != 9 && count != 10 && count != 11 {\n"
            "        return WRONG_ACCOUNT_COUNT;\n"
            "    }\n"
            "    if referrer != 0 && allowlist {\n"
            "        if count != 11 {\n"
            "            return REFERRER_NOT_ALLOWED;\n"
            "        }\n"
            "    } else if count == 11 {\n"
            "        return WRONG_ACCOUNT_COUNT;\n"
            "    }\n"
            "    0\n"
            "}\n"
        )
        safe_findings = self._findings_for(safe_allowlist)
        self.assertNotIn(
            "RAT-008",
            {f.rule_id for f in safe_findings},
            f"Unexpected RAT-008 FP on safe `!=` allowlist chain: {safe_findings}",
        )

        # SAFE: `requires` with chained `!=` exclusions is satisfiable
        safe_req = (
            "#![dialect(Rust)]\n"
            "pub fn allow_nonzero(count: u64) -> u64\n"
            "requires { count != 9 && count != 10 && count != 11 }\n"
            "{ count }\n"
        )
        self.assertNotIn("RAT-008", self._rules_for(safe_req))

        # VULN: contradictory equalities & contradictory range bounds MUST still trigger RAT-008
        vuln_variants = [
            (
                "contradictory_if_eq",
                (
                    "fn bad_counts(count: u64) -> u64 {\n"
                    "    if count == 9 && count == 10 {\n"
                    "        return 1;\n"
                    "    }\n"
                    "    0\n"
                    "}\n"
                ),
            ),
            (
                "contradictory_requires_eq",
                (
                    "#![dialect(Rust)]\n"
                    "pub fn bad_req_eq(count: u64) -> u64\n"
                    "requires { count == 9 && count == 10 }\n"
                    "{ count }\n"
                ),
            ),
            (
                "contradictory_requires_bounds",
                (
                    "#![dialect(Rust)]\n"
                    "pub fn bad_req_bounds(x: u64) -> u64\n"
                    "requires { x > 10 && x < 5 }\n"
                    "{ x }\n"
                ),
            ),
        ]
        for label, src in vuln_variants:
            with self.subTest(variant=label):
                findings = self._findings_for(src)
                self.assertIn(
                    "RAT-008",
                    {f.rule_id for f in findings},
                    f"Expected RAT-008 on {label}, got: {findings}",
                )

    def test_rat007_slippage_error_return_guard_safe_vs_unguarded_swap_vuln(self):
        # SAFE: `rattle-svm` `trade_core` enforcing slippage via `return SLIPPAGE;`
        safe_trade = (
            "use sol::*;\n"
            "const SLIPPAGE: u64 = 13;\n"
            "const CALL_FAILED: u64 = 23;\n"
            "fn trade_core(a: u64, b: u64, reserve_in: u64, reserve_out: u64, token: u64, vault: u64, trader: u64) -> u64 {\n"
            "    if a == 0 || reserve_in == 0 || reserve_out == 0 { return 1; }\n"
            "    let tokens = ((a as u128 * reserve_out as u128) / (reserve_in as u128 + a as u128)) as u64;\n"
            "    if tokens < b {\n"
            "        return SLIPPAGE;\n"
            "    }\n"
            "    if token_transfer(token, vault, trader, tokens) != 0 {\n"
            "        return CALL_FAILED;\n"
            "    }\n"
            "    0\n"
            "}\n"
        )
        safe_findings = self._findings_for(safe_trade)
        self.assertNotIn(
            "RAT-007",
            {f.rule_id for f in safe_findings},
            f"Unexpected RAT-007 FP on SLIPPAGE error-return guard: {safe_findings}",
        )

        # VULN: `swap_exact_in` performing a transfer/swap with NO slippage check MUST still trigger RAT-007
        vuln_swap = (
            "use sol::*;\n"
            "pub fn swap_exact_in(amount_in: u64, reserve_in: u64, reserve_out: u64, pool_vault: &mut AccountInfo) -> u64 {\n"
            "    if amount_in == 0 || amount_in > 1000000 { return 0; }\n"
            "    if reserve_in == 0 || reserve_in > 1000000 || reserve_out > 1000000 { return 0; }\n"
            "    let out = (amount_in * reserve_out) / (reserve_in + amount_in);\n"
            "    sol_transfer(pool_vault, out);\n"
            "    out\n"
            "}\n"
        )
        vuln_findings = self._findings_for(vuln_swap)
        self.assertIn(
            "RAT-007",
            {f.rule_id for f in vuln_findings},
            f"Expected RAT-007 on unguarded swap_exact_in, got: {vuln_findings}",
        )

    def test_rat004_rattle_svm_arithmetic_idioms_safe_vs_real_bugs_vuln(self):
        safe_cases = [
            (
                "left_associative_pointer_len",
                (
                    "use sol::*;\n"
                    "const META_DATA: u64 = 0x3_0000_0800;\n"
                    "fn metadata_len(at: u64) -> u64 {\n"
                    "    let len = at + 7 - META_DATA;\n"
                    "    len\n"
                    "}\n"
                ),
            ),
            (
                "masked_32bit_mul_hi",
                (
                    "const LOW_32: u64 = 0xffff_ffff;\n"
                    "fn mul_hi(a: u64, b: u64) -> u64 {\n"
                    "    let a0 = a & LOW_32;\n"
                    "    let a1 = a >> 32;\n"
                    "    let b0 = b & LOW_32;\n"
                    "    let b1 = b >> 32;\n"
                    "    let p00 = a0 * b0;\n"
                    "    let p01 = a0 * b1;\n"
                    "    let p10 = a1 * b0;\n"
                    "    let p11 = a1 * b1;\n"
                    "    let mid = (p00 >> 32) + (p01 & LOW_32) + (p10 & LOW_32);\n"
                    "    p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32)\n"
                    "}\n"
                ),
            ),
            (
                "quotient_remainder_bps_math",
                (
                    "const BPS: u64 = 10_000;\n"
                    "fn bps_up(amount: u64, bps: u64) -> u64\n"
                    "    requires { bps <= 10000 }\n"
                    "{\n"
                    "    amount / BPS * bps + (amount % BPS * bps + BPS - 1) / BPS\n"
                    "}\n"
                    "fn bps_down(amount: u64, bps: u64) -> u64\n"
                    "    requires { bps <= 10000 }\n"
                    "{\n"
                    "    amount / BPS * bps + amount % BPS * bps / BPS\n"
                    "}\n"
                ),
            ),
            (
                "c_abi_heap_stride_and_pointer_offset",
                (
                    "use sol::*;\n"
                    "const HEAP: u64 = 0x3_0000_0000;\n"
                    "const CPI_INFOS: u64 = HEAP + 448;\n"
                    "const ACC_KEY: u64 = 8;\n"
                    "fn cpi_info(slot: u64, acc: u64) {\n"
                    "    let at = CPI_INFOS + slot * 56;\n"
                    "    store_u64(at, acc + ACC_KEY);\n"
                    "    store_u64(at + 40, load_u64(next_account(acc) - 8));\n"
                    "}\n"
                ),
            ),
            (
                "guarded_subtraction",
                (
                    "const BAD_PARAMS: u64 = 18;\n"
                    "fn sell_tokens(sold: u64, a: u64) -> u64 {\n"
                    "    if a > sold {\n"
                    "        return BAD_PARAMS;\n"
                    "    }\n"
                    "    let new_sold = sold - a;\n"
                    "    new_sold\n"
                    "}\n"
                ),
            ),
        ]
        for label, src in safe_cases:
            with self.subTest(safe_case=label):
                findings = self._findings_for(src)
                rat004 = [f for f in findings if f.rule_id == "RAT-004"]
                self.assertEqual(rat004, [], f"Unexpected RAT-004 FP on {label}: {rat004}")

        vuln_cases = [
            (
                "plain_div_before_mul",
                (
                    "pub fn reward_share(amount: u64, total: u64, reward: u64) -> u64 {\n"
                    "    if total == 0 { return 0; }\n"
                    "    (amount / total) * reward\n"
                    "}\n"
                ),
            ),
            (
                "unchecked_accounting_mul",
                (
                    "pub fn calc_notional(amount: u64, price: u64) -> u64 {\n"
                    "    amount * price\n"
                    "}\n"
                ),
            ),
            (
                "unguarded_balance_sub",
                (
                    "pub fn withdraw_balance(balance: u64, withdraw: u64) -> u64 {\n"
                    "    balance - withdraw\n"
                    "}\n"
                ),
            ),
        ]
        for label, src in vuln_cases:
            with self.subTest(vuln_case=label):
                findings = self._findings_for(src)
                self.assertIn(
                    "RAT-004",
                    {f.rule_id for f in findings},
                    f"Expected RAT-004 on {label}, got: {findings}",
                )

    def test_rat002_rattle_svm_helpers_and_dispatched_entrypoint_safe_vs_unguarded_vuln(self):
        # SAFE: pure math helper (`mul_div` calling `sol::abort`), low-level `cpi_call` helper,
        # and `#[entrypoint]` checking accounts & dispatching to a handler checking `signer` + `owner`
        safe_program = (
            "use sol::*;\n"
            "const HEAP: u64 = 0x3_0000_0000;\n"
            "const CPI_IX: u64 = HEAP;\n"
            "const CPI_METAS: u64 = HEAP + 64;\n"
            "const CPI_INFOS: u64 = HEAP + 448;\n"
            "const CPI_DATA: u64 = HEAP + 1792;\n"
            "const CPI_SEEDS: u64 = HEAP + 2304;\n"
            "const CPI_SIGNERS: u64 = HEAP + 2432;\n"
            "const ACC_IS_SIGNER: u64 = 1;\n"
            "const ACC_OWNER: u64 = 40;\n"
            "const WRONG_ACCOUNT_COUNT: u64 = 2;\n"
            "const NOT_OWNED: u64 = 4;\n"
            "const NOT_SIGNER: u64 = 5;\n"
            "\n"
            "fn signer(at: u64) -> bool { load_u8(at + ACC_IS_SIGNER) != 0 }\n"
            "fn mul_div(a: u64, b: u64, c: u64) -> u64 {\n"
            "    if c == 0 {\n"
            "        sol::abort();\n"
            "    }\n"
            "    ((a as u128 * b as u128) / c as u128) as u64\n"
            "}\n"
            "fn cpi_call(program: u64, n_metas: u64, data_len: u64, n_infos: u64, n_seeds: u64) -> u64 {\n"
            "    store_u64(CPI_IX, program);\n"
            "    store_u64(CPI_IX + 8, CPI_METAS);\n"
            "    store_u64(CPI_IX + 16, n_metas);\n"
            "    store_u64(CPI_IX + 24, CPI_DATA);\n"
            "    store_u64(CPI_IX + 32, data_len);\n"
            "    if n_seeds == 0 {\n"
            "        return invoke_signed(CPI_IX, CPI_INFOS, n_infos, 0, 0);\n"
            "    }\n"
            "    store_u64(CPI_SIGNERS, CPI_SEEDS);\n"
            "    store_u64(CPI_SIGNERS + 8, n_seeds);\n"
            "    invoke_signed(CPI_IX, CPI_INFOS, n_infos, CPI_SIGNERS, 1)\n"
            "}\n"
            "fn handle_buy(input: u64, program_id: u64) -> u64 {\n"
            "    let curve = account(input, 0);\n"
            "    let trader = account(input, 1);\n"
            "    if !key_eq(curve + ACC_OWNER, program_id) { return NOT_OWNED; }\n"
            "    if !signer(trader) { return NOT_SIGNER; }\n"
            "    0\n"
            "}\n"
            "#[entrypoint]\n"
            "fn entrypoint(input: u64) -> u64 {\n"
            "    let n = load_u64(input);\n"
            "    if n == 0 || n > 9 { return WRONG_ACCOUNT_COUNT; }\n"
            "    let e = check_accounts(input, n);\n"
            "    if e != 0 { return e; }\n"
            "    let program_id = program_id_at(input);\n"
            "    handle_buy(input, program_id)\n"
            "}\n"
        )
        safe_findings = self._findings_for(safe_program)
        rat002_safe = [f for f in safe_findings if f.rule_id == "RAT-002"]
        self.assertEqual(
            rat002_safe,
            [],
            f"Unexpected RAT-002 FP on rattle-svm helpers / dispatched entrypoint: {rat002_safe}",
        )

        # VULN 1: unguarded `#[entrypoint]` touching accounts / CPI without signer or owner checks
        vuln_entrypoint = (
            "#![dialect(Rust)]\n"
            "use sol::{AccountInfo, Pubkey, ProgramResult, sol_invoke_signed};\n"
            "#[entrypoint]\n"
            "pub fn process_instruction(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {\n"
            "    sol_invoke_signed(accounts[0], accounts[1], data);\n"
            "    Ok(())\n"
            "}\n"
        )
        self.assertIn(
            "RAT-002",
            self._rules_for(vuln_entrypoint),
            "Expected RAT-002 on unguarded #[entrypoint]",
        )

        # VULN 2: unguarded instruction handler invoking `extern "sol"` syscall without signer/owner checks
        vuln_extern = (
            "#![dialect(Rust)]\n"
            "use sol::{AccountInfo, ProgramResult};\n"
            "extern \"sol\" {\n"
            "    fn sol_transfer(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64) -> u64;\n"
            "}\n"
            "pub fn drain_vault(vault: &mut AccountInfo, dest: &mut AccountInfo, amount: u64) -> ProgramResult {\n"
            "    sol_transfer(vault, dest, amount);\n"
            "    Ok(())\n"
            "}\n"
        )
        self.assertIn(
            "RAT-002",
            self._rules_for(vuln_extern),
            "Expected RAT-002 on unguarded extern \"sol\" handler",
        )

    def test_rat006_bounded_account_walkers_and_clamped_loops_safe_vs_unbounded_vuln(self):
        # SAFE: Solana serialized account walkers (`account`, `accounts_ok`) + explicitly clamped loop
        safe_loops = (
            "use sol::*;\n"
            "const ACC_ORIGINAL_LEN: u64 = 4;\n"
            "const ACC_DATA_LEN: u64 = 80;\n"
            "const ACC_DATA: u64 = 88;\n"
            "const ACC_GROWTH_ROOM: u64 = 10240;\n"
            "const BPS: u64 = 10_000;\n"
            "fn next_account(at: u64) -> u64 {\n"
            "    let end = at + ACC_DATA + load_u32(at + ACC_ORIGINAL_LEN) as u64 + ACC_GROWTH_ROOM;\n"
            "    ((end + 7) & !7) + 8\n"
            "}\n"
            "fn account(input: u64, index: u64) -> u64 {\n"
            "    let mut at = input + 8;\n"
            "    let mut i: u64 = 0;\n"
            "    while i < index {\n"
            "        at = next_account(at);\n"
            "        i += 1;\n"
            "    }\n"
            "    at\n"
            "}\n"
            "fn accounts_ok(input: u64, count: u64) -> bool {\n"
            "    if load_u64(input) != count { return false; }\n"
            "    let mut at = input + 8;\n"
            "    let mut i: u64 = 0;\n"
            "    while i < count {\n"
            "        if load_u8(at) != 0xff { return false; }\n"
            "        store_u32(at + ACC_ORIGINAL_LEN, load_u64(at + ACC_DATA_LEN) as u32);\n"
            "        at = next_account(at);\n"
            "        i += 1;\n"
            "    }\n"
            "    true\n"
            "}\n"
            "fn decay_rate(e: u64, period: u64, start: u64, end: u64, red: u64) -> u64 {\n"
            "    if period == 0 || red >= BPS { return start; }\n"
            "    let mut steps = e / period;\n"
            "    if steps > 64 {\n"
            "        steps = 64;\n"
            "    }\n"
            "    let keep = (BPS - red) as u128;\n"
            "    let mut rate = start;\n"
            "    let mut k: u64 = 0;\n"
            "    while k < steps && rate > end {\n"
            "        rate = ((rate as u128 * keep + 9_999) / 10_000) as u64;\n"
            "        k += 1;\n"
            "    }\n"
            "    rate\n"
            "}\n"
        )
        safe_findings = self._findings_for(safe_loops)
        rat006_safe = [f for f in safe_findings if f.rule_id == "RAT-006"]
        self.assertEqual(
            rat006_safe,
            [],
            f"Unexpected RAT-006 FP on bounded account walkers / clamped loop: {rat006_safe}",
        )

        # VULN: truly unbounded loop over attacker-controlled `user_len` MUST still trigger RAT-006
        vuln_loop = (
            "pub fn sum_user_items(user_len: u64) -> u64 {\n"
            "    let mut i: u64 = 0;\n"
            "    let mut acc: u64 = 0;\n"
            "    while i < user_len {\n"
            "        acc = acc + 1;\n"
            "        i += 1;\n"
            "    }\n"
            "    acc\n"
            "}\n"
        )
        vuln_findings = self._findings_for(vuln_loop)
        self.assertIn(
            "RAT-006",
            {f.rule_id for f in vuln_findings},
            f"Expected RAT-006 on unbounded user_len loop, got: {vuln_findings}",
        )

    def test_over_suppression_regression_guards_mut_rebind_store_val_and_transitive_cpi(self):
        # 1. Reassigned `let mut` locals must NOT keep stale initial literal bounds (`RAT-004`)
        mut_rebind_cases = [
            (
                "mut_div_reassigned_to_user_divisor",
                (
                    "pub fn bad_div(a: u64, user_divisor: u64) -> u64 {\n"
                    "    let mut d: u64 = 1;\n"
                    "    d = user_divisor;\n"
                    "    a / d\n"
                    "}\n"
                ),
            ),
            (
                "mut_sub_reassigned_to_user_bal",
                (
                    "pub fn bad_sub(user_bal: u64) -> u64 {\n"
                    "    let mut b: u64 = 1000000;\n"
                    "    b = user_bal;\n"
                    "    b - 500\n"
                    "}\n"
                ),
            ),
            (
                "mut_mul_reassigned_to_user_inputs",
                (
                    "pub fn bad_mul(user_a: u64, user_b: u64) -> u64 {\n"
                    "    let mut x: u64 = 0;\n"
                    "    let mut y: u64 = 0;\n"
                    "    x = user_a;\n"
                    "    y = user_b;\n"
                    "    x * y\n"
                    "}\n"
                ),
            ),
        ]
        for label, src in mut_rebind_cases:
            with self.subTest(case=label):
                findings = self._findings_for(src)
                self.assertIn(
                    "RAT-004",
                    {f.rule_id for f in findings},
                    f"Over-suppression on {label}: expected RAT-004, got {findings}",
                )

        # 2. Value multiplication in `store_u64(addr + OFFSET, amount * 100)` must NOT be treated as pointer stride
        store_val_mul = (
            "use sol::*;\n"
            "const ACC_DATA: u64 = 88;\n"
            "pub fn bad_store_mul(vault: u64, amount: u64) {\n"
            "    store_u64(vault + ACC_DATA, amount * 100);\n"
            "}\n"
        )
        store_findings = self._findings_for(store_val_mul)
        self.assertIn(
            "RAT-004",
            {f.rule_id for f in store_findings},
            f"Over-suppression on store_u64 value mul: expected RAT-004, got {store_findings}",
        )

        # 3. Unguarded dispatched handler doing transitive CPI via `cpi_call` alongside a guarded sibling MUST trigger RAT-002
        transitive_cpi_bypass = (
            "use sol::*;\n"
            "const HEAP: u64 = 0x3_0000_0000;\n"
            "const CPI_IX: u64 = HEAP;\n"
            "const CPI_METAS: u64 = HEAP + 64;\n"
            "const CPI_INFOS: u64 = HEAP + 448;\n"
            "const CPI_DATA: u64 = HEAP + 1792;\n"
            "const ACC_IS_SIGNER: u64 = 1;\n"
            "const ACC_OWNER: u64 = 40;\n"
            "const WRONG_ACCOUNT_COUNT: u64 = 2;\n"
            "const NOT_OWNED: u64 = 4;\n"
            "const NOT_SIGNER: u64 = 5;\n"
            "fn signer(at: u64) -> bool { load_u8(at + ACC_IS_SIGNER) != 0 }\n"
            "fn cpi_call(program: u64, n_metas: u64, data_len: u64, n_infos: u64) -> u64 {\n"
            "    store_u64(CPI_IX, program);\n"
            "    store_u64(CPI_IX + 8, CPI_METAS);\n"
            "    store_u64(CPI_IX + 16, n_metas);\n"
            "    store_u64(CPI_IX + 24, CPI_DATA);\n"
            "    store_u64(CPI_IX + 32, data_len);\n"
            "    invoke_signed(CPI_IX, CPI_INFOS, n_infos, 0, 0)\n"
            "}\n"
            "fn good_handler(input: u64, program_id: u64) -> u64 {\n"
            "    let curve = account(input, 0);\n"
            "    let trader = account(input, 1);\n"
            "    if !key_eq(curve + ACC_OWNER, program_id) { return NOT_OWNED; }\n"
            "    if !signer(trader) { return NOT_SIGNER; }\n"
            "    0\n"
            "}\n"
            "fn bad_drain_handler(input: u64) -> u64 {\n"
            "    let target = account(input, 0);\n"
            "    cpi_call(target, 2, 16, 2)\n"
            "}\n"
            "#[entrypoint]\n"
            "fn entrypoint(input: u64) -> u64 {\n"
            "    let n = load_u64(input);\n"
            "    if n == 0 || n > 4 { return WRONG_ACCOUNT_COUNT; }\n"
            "    let e = check_accounts(input, n);\n"
            "    if e != 0 { return e; }\n"
            "    let tag = load_u64(input + 8);\n"
            "    let program_id = program_id_at(input);\n"
            "    if tag == 0 { return good_handler(input, program_id); }\n"
            "    bad_drain_handler(input)\n"
            "}\n"
        )
        cpi_findings = self._findings_for(transitive_cpi_bypass)
        self.assertIn(
            "RAT-002",
            {f.rule_id for f in cpi_findings},
            f"Over-suppression on unguarded sibling handler doing transitive CPI: expected RAT-002, got {cpi_findings}",
        )

    @unittest.skipUnless(
        RATTLE_LAUNCHPAD_CORPUS_DIR.is_dir(),
        "/tmp/rattle-launchpad-inspect not available",
    )
    def test_real_rattle_launchpad_corpus_zero_fp_and_preserves_rat001(self):
        ws = ingest_target([str(RATTLE_LAUNCHPAD_CORPUS_DIR)])
        self.assertIn("rattle", ws.languages)
        report, _ = run_security_audit(ws, allow_model_input=False)
        findings = report["findings"]

        by_rule: Dict[str, List[Dict[str, Any]]] = {}
        for f in findings:
            by_rule.setdefault(f["rule_id"], []).append(f)

        for fp_rule in ("RAT-008", "RAT-007", "RAT-006", "RAT-002"):
            self.assertEqual(
                by_rule.get(fp_rule, []),
                [],
                f"Expected 0 {fp_rule} FPs on Rattle-Launchpad, got: {by_rule.get(fp_rule, [])}",
            )

        rat001 = by_rule.get("RAT-001", [])
        self.assertGreaterEqual(
            len(rat001),
            2,
            f"Expected genuine RAT-001 unproven contract findings on Rattle-Launchpad, got: {rat001}",
        )
        rat001_files = {
            ev.get("file", "")
            for f in rat001
            for ev in (f.get("evidence") or [])
        }
        self.assertTrue(
            any("launchpad.rt" in p for p in rat001_files),
            f"Expected RAT-001 on launchpad.rt, got files: {rat001_files}",
        )
        self.assertTrue(
            any("launchpad_v1.rt" in p for p in rat001_files),
            f"Expected RAT-001 on launchpad_v1.rt, got files: {rat001_files}",
        )


if __name__ == "__main__":
    unittest.main()
