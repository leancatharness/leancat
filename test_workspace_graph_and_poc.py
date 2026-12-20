"""Comprehensive test suite for LEAN CAT Cross-File Workspace Graph & Exploit PoC Generator:
- Cross-file workspace call graph, module/helper resolution, PDA namespaces, shared state writers
- 100% recall + 0 false positives across all 4 paired SOL-042..SOL-045 multi-file benchmarks
- 0 false positives on cross-file-helper-auth-safe (cross-file helper auth/signer/owner/pause suppression)
- Zero regressions on examples/anchor-limit and all 29 baseline evals/solana/* programs
- generate_poc_suite(...) across litesvm, anchor, and program-test on Anchor, Native, Pinocchio, and cross-file findings
- Rust identifier/comment/string sanitization and write_poc_files(...) symlink/traversal/overwrite security
- CLI integration (leancat graph, leancat poc, leancat ci), HTML/Markdown/SARIF rendering, and XSS/pipe escaping
"""
from __future__ import annotations

import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from html.parser import HTMLParser
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.analyze import (  # noqa: E402
    build_workspace_graph,
    enrich_ir_with_cross_file_guards,
    run_cross_file_detectors,
)
from leancat.analyze.rust_parser import parse_program_ir  # noqa: E402
from leancat.audit import run_security_audit  # noqa: E402
from leancat.ci import render_pr_comment, run_ci_gate  # noqa: E402
from leancat.html_report import render_html_report  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402
from leancat.poc import (  # noqa: E402
    POC_FORMAT,
    SAFETY_BANNER,
    SUPPORTED_HARNESSES,
    VERIFICATION_STATUS,
    generate_poc_suite,
    render_poc_markdown,
    write_poc_files,
)
from leancat.reports import (  # noqa: E402
    render_markdown_report,
    render_sarif_report,
    render_terminal_poc,
    render_terminal_workspace_graph,
)
from leancat.terminal_ui import View  # noqa: E402

SOLANA_EVALS = ROOT / "evals/solana"
MULTIFILE_EVALS = SOLANA_EVALS / "multifile"

MULTIFILE_PAIRED_CASES: List[Tuple[str, str, str]] = [
    ("cross-file-pda-collision", "SOL-042", "CWE-330"),
    ("cross-file-write-asymmetry", "SOL-043", "CWE-863"),
    ("cross-file-cpi-helper", "SOL-044", "CWE-470"),
    ("cross-file-revival", "SOL-045", "CWE-672"),
]

_SAFE_RS_FILENAME_RE = re.compile(r"^[a-z0-9_]+\.rs$")

_HTML_VOID_TAGS = frozenset({
    "area", "base", "br", "col", "embed", "hr", "img", "input",
    "link", "meta", "param", "source", "track", "wbr",
})


class _TagBalanceParser(HTMLParser):
    """Verify HTML tags are properly balanced without unclosed or mismatched elements."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=False)
        self.stack: List[str] = []
        self.errors: List[str] = []

    def handle_starttag(self, tag: str, attrs: List[Tuple[str, Optional[str]]]) -> None:
        if tag.lower() not in _HTML_VOID_TAGS:
            self.stack.append(tag.lower())

    def handle_endtag(self, tag: str) -> None:
        t = tag.lower()
        if t in _HTML_VOID_TAGS:
            return
        if not self.stack or self.stack[-1] != t:
            self.errors.append(f"Mismatched closing </{t}> (stack={self.stack[-5:]})")
            return
        self.stack.pop()


def _audit_dir(target_dir: Path) -> Tuple[Dict[str, Any], Any]:
    ws = ingest_target([str(target_dir)])
    try:
        return run_security_audit(ws, allow_model_input=False)
    finally:
        ws.cleanup()


def _braces_balanced(rust_code: str) -> bool:
    depth = 0
    in_str = False
    escape = False
    i = 0
    n = len(rust_code)
    while i < n:
        ch = rust_code[i]
        nxt = rust_code[i + 1] if i + 1 < n else ""
        if in_str:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == '"':
                in_str = False
            i += 1
            continue
        if ch == "/" and nxt == "/":
            nl = rust_code.find("\n", i)
            if nl == -1:
                break
            i = nl + 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                return False
        i += 1
    return depth == 0 and not in_str


class WorkspaceGraphAndPocTests(unittest.TestCase):
    def cmd(self, *parts: Any, env: Optional[Dict[str, str]] = None) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(ROOT / "leancat_cli.py"), *map(str, parts)],
            text=True,
            capture_output=True,
            env=env,
        )

    # ------------------------------------------------------------------
    # 1. Cross-File Workspace Graph, Helper Resolution, PDA & State Matrix
    # ------------------------------------------------------------------
    def test_workspace_graph_call_edges_helpers_pda_and_shared_state(self) -> None:
        # 1a. Helper auth benchmark: call graph + module resolution + helper guards
        ws_safe = ingest_target([str(MULTIFILE_EVALS / "cross-file-helper-auth-safe")])
        try:
            ir_safe = parse_program_ir(ws_safe.rust_files, ws_safe.cargo_manifests)
            graph_safe = build_workspace_graph(ir_safe, ws_safe.rust_files)
            graph_safe_repeat = build_workspace_graph(ir_safe, ws_safe.rust_files)
            enrich_info = enrich_ir_with_cross_file_guards(ir_safe, graph_safe, ws_safe.rust_files)
        finally:
            ws_safe.cleanup()

        # Determinism & JSON serializability
        self.assertEqual(json.dumps(graph_safe, sort_keys=True), json.dumps(graph_safe_repeat, sort_keys=True))
        self.assertEqual(graph_safe["format"], "leancat.workspace-graph.v1")
        self.assertTrue(graph_safe["multi_file"])
        self.assertGreaterEqual(graph_safe["files_indexed"], 6)
        self.assertGreaterEqual(len(graph_safe["modules"]), 5)

        helpers = {h["name"]: h for h in graph_safe["helper_functions"]}
        self.assertIn("assert_vault_authority", helpers)
        auth_helper = helpers["assert_vault_authority"]
        self.assertTrue(auth_helper["file"].endswith("utils/access.rs"))
        for expected_guard in ("signer_check", "owner_check", "authority_check", "pause_check"):
            self.assertIn(expected_guard, auth_helper["guards"])

        edges_to_access = [
            e for e in graph_safe["cross_file_edges"]
            if e["callee_fn"] == "assert_vault_authority" and e["callee_file"].endswith("utils/access.rs")
        ]
        self.assertGreaterEqual(len(edges_to_access), 2)
        for edge in edges_to_access:
            self.assertIn("signer_check", edge["propagated_guards"])
            self.assertIn("authority_check", edge["propagated_guards"])
        self.assertGreater(enrich_info["propagated_count"], 0)

        # Shared state account matrix on TreasuryVault
        states = {s["state"]: s for s in graph_safe["shared_state_accounts"]}
        self.assertIn("TreasuryVault", states)
        tv = states["TreasuryVault"]
        self.assertTrue(tv["cross_file_access"])
        self.assertGreaterEqual(len(tv["writer_files"]), 2)

        # 1b. PDA namespace indexing across distinct instruction files (Anchor + native)
        ws_pda = ingest_target([str(MULTIFILE_EVALS / "cross-file-pda-collision-vuln")])
        try:
            ir_pda = parse_program_ir(ws_pda.rust_files, ws_pda.cargo_manifests)
            graph_pda = build_workspace_graph(ir_pda, ws_pda.rust_files)
            cross_findings = run_cross_file_detectors(ir_pda, graph_pda, ws_pda.rust_files)
        finally:
            ws_pda.cleanup()

        self.assertGreaterEqual(len(graph_pda["pda_namespaces"]), 2)
        pda_files = {p["file"] for p in graph_pda["pda_namespaces"]}
        self.assertGreaterEqual(len(pda_files), 2)
        self.assertTrue(any(f.rule_id == "SOL-042" for f in cross_findings))

        # Native find_program_address indexing across two files
        native_sources = {
            "src/lib.rs": "pub mod a;\npub mod b;\n",
            "src/a.rs": (
                "use solana_program::pubkey::Pubkey;\n"
                "pub fn derive_vault(user: &Pubkey, program_id: &Pubkey) -> (Pubkey, u8) {\n"
                "    let (vault_pda, bump) = Pubkey::find_program_address(&[b\"shared\", user.as_ref()], program_id);\n"
                "    (vault_pda, bump)\n"
                "}\n"
            ),
            "src/b.rs": (
                "use solana_program::pubkey::Pubkey;\n"
                "pub fn derive_escrow(user: &Pubkey, program_id: &Pubkey) -> (Pubkey, u8) {\n"
                "    let (escrow_pda, bump) = Pubkey::find_program_address(&[b\"shared\", user.as_ref()], program_id);\n"
                "    (escrow_pda, bump)\n"
                "}\n"
            ),
        }
        ir_native = parse_program_ir(native_sources)
        graph_native = build_workspace_graph(ir_native, native_sources)
        self.assertEqual(len(graph_native["pda_namespaces"]), 2)
        native_findings = run_cross_file_detectors(ir_native, graph_native, native_sources)
        self.assertIn("SOL-042", {f.rule_id for f in native_findings})

        # Single-file repo reports multi_file=False and 0 cross-file findings
        rep_single, _ = _audit_dir(SOLANA_EVALS / "vault-auth-fixed")
        self.assertIn("workspace_graph", rep_single)
        self.assertFalse(rep_single["workspace_graph"]["multi_file"])
        self.assertEqual(rep_single["workspace_graph"]["cross_file_edges"], [])

    # ------------------------------------------------------------------
    # 2. 100% Recall & 0 FPs on Paired SOL-042..SOL-045 + Helper-Auth-Safe
    # ------------------------------------------------------------------
    def test_multifile_benchmarks_100pct_recall_and_zero_fps(self) -> None:
        all_multifile_dirs = sorted(d.name for d in MULTIFILE_EVALS.iterdir() if d.is_dir())
        self.assertEqual(len(all_multifile_dirs), 9, f"Expected 9 multifile benchmarks, got {all_multifile_dirs}")

        for slug, expected_rule, expected_cwe in MULTIFILE_PAIRED_CASES:
            vuln_dir = MULTIFILE_EVALS / f"{slug}-vuln"
            fixed_dir = MULTIFILE_EVALS / f"{slug}-fixed"
            self.assertTrue(vuln_dir.is_dir(), f"Missing {vuln_dir}")
            self.assertTrue(fixed_dir.is_dir(), f"Missing {fixed_dir}")

            with self.subTest(case=f"{slug}-vuln"):
                rep_v, _ = _audit_dir(vuln_dir)
                rules_v = {f["rule_id"] for f in rep_v["findings"]}
                self.assertIn(
                    expected_rule,
                    rules_v,
                    f"{slug}-vuln: expected {expected_rule}, got {rules_v}",
                )
                matched = [f for f in rep_v["findings"] if f["rule_id"] == expected_rule]
                for mf in matched:
                    self.assertEqual(mf.get("cwe"), expected_cwe, f"Unexpected CWE on {mf}")
                    self.assertTrue(bool(mf.get("taxonomy")), f"Missing taxonomy on {mf}")
                    ev_files = {ev["file"] for ev in mf.get("evidence", [])}
                    self.assertGreaterEqual(
                        len(ev_files),
                        2,
                        f"{expected_rule} evidence should span >=2 files, got {ev_files}",
                    )
                self.assertTrue(rep_v["workspace_graph"]["multi_file"])

            with self.subTest(case=f"{slug}-fixed"):
                rep_f, _ = _audit_dir(fixed_dir)
                self.assertEqual(
                    rep_f["findings"],
                    [],
                    f"{slug}-fixed produced unexpected false positive(s): {rep_f['findings']}",
                )
                self.assertTrue(rep_f["workspace_graph"]["multi_file"])

        # Cross-file helper auth delegation MUST produce 0 FPs (especially no SOL-001 / SOL-003)
        with self.subTest(case="cross-file-helper-auth-safe"):
            rep_safe, _ = _audit_dir(MULTIFILE_EVALS / "cross-file-helper-auth-safe")
            self.assertEqual(
                rep_safe["findings"],
                [],
                f"cross-file-helper-auth-safe produced false positive(s): {rep_safe['findings']}",
            )
            self.assertGreater(rep_safe["workspace_graph"]["helper_checks_propagated"], 0)
            self.assertGreaterEqual(len(rep_safe["workspace_graph"]["cross_file_edges"]), 2)

    # ------------------------------------------------------------------
    # 3. Zero Regressions on examples/anchor-limit & All 29 Single-File Evals
    # ------------------------------------------------------------------
    def test_zero_regressions_anchor_limit_and_baseline_evals(self) -> None:
        rep_anchor, _ = _audit_dir(ROOT / "examples/anchor-limit")
        self.assertEqual(
            rep_anchor["findings"],
            [],
            f"Unexpected FP on examples/anchor-limit: {rep_anchor['findings']}",
        )

        baseline_dirs = sorted(
            d for d in SOLANA_EVALS.iterdir()
            if d.is_dir() and d.name not in ("postmortems", "contracts", "multifile", "rootbit", "rattle", "aeneas-impl-verified")
        )
        self.assertEqual(len(baseline_dirs), 29)
        cross_rules = {"SOL-042", "SOL-043", "SOL-044", "SOL-045"}

        for case_dir in baseline_dirs:
            with self.subTest(case=case_dir.name):
                rep, _ = _audit_dir(case_dir)
                found_rules = {f["rule_id"] for f in rep["findings"]}
                self.assertEqual(
                    found_rules & cross_rules,
                    set(),
                    f"Single-file {case_dir.name} should not emit cross-file rules: {found_rules & cross_rules}",
                )
                if case_dir.name.endswith("-fixed") or case_dir.name == "aeneas-core-math":
                    self.assertEqual(
                        found_rules,
                        set(),
                        f"Regression FP on {case_dir.name}: {rep['findings']}",
                    )
                elif case_dir.name.endswith("-vuln"):
                    self.assertGreaterEqual(
                        len(found_rules),
                        1,
                        f"Regression miss on {case_dir.name}",
                    )

    # ------------------------------------------------------------------
    # 4. Exploit PoC Generator Across Harnesses, Frameworks & Sanitization
    # ------------------------------------------------------------------
    def test_generate_poc_suite_harnesses_frameworks_and_cross_file(self) -> None:
        # Invalid harness raises ValueError
        rep_auth, _ = _audit_dir(SOLANA_EVALS / "vault-auth-vuln")
        with self.assertRaises(ValueError):
            generate_poc_suite(rep_auth, harness="unsupported-harness")

        targets = [
            ("anchor-aliasing", SOLANA_EVALS / "vault-aliasing-vuln", "anchor"),
            ("native-solana", SOLANA_EVALS / "native-signer-owner-vuln", "native_solana"),
            ("pinocchio", SOLANA_EVALS / "pinocchio-unchecked-vuln", "pinocchio"),
            ("cross-pda", MULTIFILE_EVALS / "cross-file-pda-collision-vuln", "anchor"),
            ("cross-write", MULTIFILE_EVALS / "cross-file-write-asymmetry-vuln", "anchor"),
            ("cross-cpi", MULTIFILE_EVALS / "cross-file-cpi-helper-vuln", "anchor"),
            ("cross-revival", MULTIFILE_EVALS / "cross-file-revival-vuln", "anchor"),
        ]

        harness_markers = {
            "litesvm": "LiteSVM",
            "anchor": "anchor",
            "program-test": "ProgramTest",
        }

        for label, target_path, expected_fw in targets:
            rep, _ = _audit_dir(target_path)
            for harness in SUPPORTED_HARNESSES:
                with self.subTest(target=label, harness=harness):
                    suite = generate_poc_suite(rep, harness=harness)
                    suite_again = generate_poc_suite(rep, harness=harness)
                    # Deterministic output
                    self.assertEqual(
                        json.dumps(suite, sort_keys=True),
                        json.dumps(suite_again, sort_keys=True),
                    )
                    self.assertEqual(suite["format"], POC_FORMAT)
                    self.assertEqual(suite["harness"], harness)
                    self.assertEqual(suite["framework"], expected_fw)
                    self.assertEqual(suite["poc_count"], len(suite["pocs"]))
                    self.assertGreaterEqual(suite["poc_count"], 1)

                    for poc in suite["pocs"]:
                        self.assertRegex(poc["filename"], _SAFE_RS_FILENAME_RE)
                        self.assertEqual(poc["harness"], harness)
                        self.assertEqual(poc["verification_status"], VERIFICATION_STATUS)
                        self.assertGreaterEqual(len(poc["attack_steps"]), 3)
                        self.assertTrue(bool(poc["expected_assertion"]))

                        code = poc["rust_code"]
                        self.assertIn(SAFETY_BANNER, code)
                        self.assertIn("// EXPLOIT STEP 1", code)
                        self.assertIn("assert!", code)
                        self.assertIn(harness_markers[harness], code)
                        self.assertTrue(
                            _braces_balanced(code),
                            f"Unbalanced braces in {label}/{harness}/{poc['filename']}",
                        )

        # finding_ids filtering + LEAN-* skipped by default unless explicitly requested
        synthetic_report = {
            "target": {"name": "mixed_repo", "root": "."},
            "audit_sha256": "deadbeef" * 8,
            "workspace_summary": {"solana_framework": "anchor"},
            "findings": [
                {
                    "id": "LC-001",
                    "rule_id": "LEAN-001",
                    "severity": "critical",
                    "title": "Sorry axiom in Lean proof",
                    "summary": "Proof uses sorry.",
                    "evidence": [{"file": "Proofs.lean", "line": 12}],
                },
                {
                    "id": "LC-002",
                    "rule_id": "SOL-004",
                    "severity": "high",
                    "title": "Duplicate mutable accounts `from_vault` and `to_vault` in `transfer`",
                    "summary": "Self-transfer aliases mutable accounts.",
                    "evidence": [{"file": "src/lib.rs", "line": 42}],
                },
            ],
        }
        default_suite = generate_poc_suite(synthetic_report, harness="litesvm")
        self.assertEqual([p["finding_id"] for p in default_suite["pocs"]], ["LC-002"])

        explicit_lean = generate_poc_suite(synthetic_report, finding_ids=["LC-001"], harness="litesvm")
        self.assertEqual([p["finding_id"] for p in explicit_lean["pocs"]], ["LC-001"])

        # Adversarial Rust identifier / comment / string sanitization
        malicious_report = {
            "target": {"name": '99-evil"; fn hacked() {} /* */', "root": "."},
            "audit_sha256": "cafebabe" * 8,
            "workspace_summary": {"solana_framework": "anchor"},
            "findings": [
                {
                    "id": "LC-999",
                    "rule_id": "SOL-044",
                    "severity": "critical",
                    "title": 'Arbitrary CPI in `match` /* break */ "\npanic!()\x00\u202e',
                    "summary": 'Summary with "quotes" and */ comment break\nlet x = 1;',
                    "evidence": [{"file": 'src/bad"\n*/file.rs', "line": 7}],
                }
            ],
        }
        for harness in SUPPORTED_HARNESSES:
            mal_suite = generate_poc_suite(malicious_report, harness=harness)
            self.assertEqual(mal_suite["poc_count"], 1)
            poc = mal_suite["pocs"][0]
            self.assertRegex(poc["filename"], _SAFE_RS_FILENAME_RE)
            code = poc["rust_code"]
            self.assertIn(SAFETY_BANNER, code)
            self.assertNotIn("*/", code)
            self.assertNotIn("\x00", code)
            self.assertNotIn("\u202e", code)
            self.assertNotIn("\npanic!()", code)
            self.assertTrue(_braces_balanced(code), f"Sanitized PoC broke Rust brace balance ({harness})")

    # ------------------------------------------------------------------
    # 5. write_poc_files(...) Security: Symlinks, Traversal & Overwrite
    # ------------------------------------------------------------------
    def test_write_poc_files_security_symlinks_traversal_and_overwrite(self) -> None:
        rep, _ = _audit_dir(SOLANA_EVALS / "vault-auth-vuln")
        suite = generate_poc_suite(rep, harness="litesvm")
        self.assertGreaterEqual(suite["poc_count"], 1)
        poc_filename = suite["pocs"][0]["filename"]

        with tempfile.TemporaryDirectory(prefix="leancat-poc-sec-") as tmp:
            base = Path(tmp)

            # 5a. Clean write + overwrite=False rejection + overwrite=True replacement
            clean_dir = base / "clean_out"
            written = write_poc_files(suite, clean_dir, overwrite=False)
            self.assertTrue((clean_dir / poc_filename).is_file())
            self.assertTrue((clean_dir / "README_POCS.md").is_file())
            self.assertEqual(len(written), suite["poc_count"] + 1)

            with self.assertRaises(FileExistsError):
                write_poc_files(suite, clean_dir, overwrite=False)

            written_overwrite = write_poc_files(suite, clean_dir, overwrite=True)
            self.assertEqual(len(written_overwrite), suite["poc_count"] + 1)

            # 5b. Leaf symlink rejection on .rs target
            leaf_dir = base / "leaf_sym"
            leaf_dir.mkdir()
            victim_file = base / "victim.txt"
            victim_file.write_text("UNTOUCHED", encoding="utf-8")
            os.symlink(victim_file, leaf_dir / poc_filename)
            with self.assertRaises(ValueError):
                write_poc_files(suite, leaf_dir, overwrite=True)
            self.assertEqual(victim_file.read_text(encoding="utf-8"), "UNTOUCHED")

            # 5c. Leaf symlink rejection on README_POCS.md
            readme_dir = base / "readme_sym"
            readme_dir.mkdir()
            os.symlink(victim_file, readme_dir / "README_POCS.md")
            with self.assertRaises(ValueError):
                write_poc_files(suite, readme_dir, overwrite=True)
            self.assertEqual(victim_file.read_text(encoding="utf-8"), "UNTOUCHED")

            # 5d. Direct out_dir symlink rejection
            real_target = base / "real_target"
            real_target.mkdir()
            dir_symlink = base / "dir_sym"
            os.symlink(real_target, dir_symlink)
            with self.assertRaises(ValueError):
                write_poc_files(suite, dir_symlink, overwrite=True)

            # 5e. Ancestor symlink rejection (symlink/nested/out)
            ancestor_target = dir_symlink / "nested" / "out"
            with self.assertRaises(ValueError):
                write_poc_files(suite, ancestor_target, overwrite=True)
            self.assertFalse((real_target / "nested").exists())

            # 5f. Path traversal & bad filename rejection
            bad_names = [
                "../escape.rs",
                "sub/dir.rs",
                "BadCase.rs",
                "poc.txt",
                "poc-dash.rs",
                "",
            ]
            for bad_name in bad_names:
                bad_suite = json.loads(json.dumps(suite))
                bad_suite["pocs"][0]["filename"] = bad_name
                with self.subTest(bad_filename=bad_name):
                    with self.assertRaises(ValueError):
                        write_poc_files(bad_suite, base / "bad_names", overwrite=True)

    # ------------------------------------------------------------------
    # 6. CLI Integration (graph, poc, ci) + HTML/Markdown/SARIF + XSS
    # ------------------------------------------------------------------
    def test_cli_graph_poc_ci_and_reports_sarif_xss(self) -> None:
        # 6a. `leancat graph --json` & terminal output
        res_graph_json = self.cmd(
            "graph",
            MULTIFILE_EVALS / "cross-file-write-asymmetry-vuln",
            "--json",
        )
        self.assertEqual(res_graph_json.returncode, 0, res_graph_json.stderr)
        graph_payload = json.loads(res_graph_json.stdout)
        self.assertEqual(graph_payload["format"], "leancat.workspace-graph.v1")
        self.assertTrue(graph_payload["multi_file"])
        self.assertGreaterEqual(len(graph_payload["cross_file_edges"]), 2)

        res_graph_term = self.cmd(
            "graph",
            MULTIFILE_EVALS / "cross-file-helper-auth-safe",
        )
        self.assertEqual(res_graph_term.returncode, 0, res_graph_term.stderr)
        self.assertIn("assert_vault_authority", res_graph_term.stdout)

        # 6b. `leancat poc --harness litesvm --out-dir ... --json` + overwrite protection + --force
        with tempfile.TemporaryDirectory(prefix="leancat-cli-poc-") as tmp:
            poc_out = Path(tmp) / "pocs"
            res_poc = self.cmd(
                "poc",
                MULTIFILE_EVALS / "cross-file-cpi-helper-vuln",
                "--harness",
                "litesvm",
                "--out-dir",
                poc_out,
                "--json",
            )
            self.assertEqual(res_poc.returncode, 0, res_poc.stderr)
            poc_payload = json.loads(res_poc.stdout)
            self.assertEqual(poc_payload["format"], POC_FORMAT)
            self.assertEqual(poc_payload["harness"], "litesvm")
            self.assertGreaterEqual(poc_payload["poc_count"], 1)
            self.assertTrue((poc_out / "README_POCS.md").is_file())
            self.assertTrue((poc_out / poc_payload["pocs"][0]["filename"]).is_file())

            # Second write without --force must fail cleanly
            res_poc_conflict = self.cmd(
                "poc",
                MULTIFILE_EVALS / "cross-file-cpi-helper-vuln",
                "--harness",
                "litesvm",
                "--out-dir",
                poc_out,
            )
            self.assertNotEqual(res_poc_conflict.returncode, 0)

            # With --force succeeds
            res_poc_force = self.cmd(
                "poc",
                MULTIFILE_EVALS / "cross-file-cpi-helper-vuln",
                "--harness",
                "litesvm",
                "--out-dir",
                poc_out,
                "--force",
                "--json",
            )
            self.assertEqual(res_poc_force.returncode, 0, res_poc_force.stderr)

            # 6c. `leancat ci` on clean multi-file repo & vulnerable multi-file repo + PR comment
            ci_safe_out = Path(tmp) / "ci-safe"
            res_ci_safe = self.cmd(
                "ci",
                MULTIFILE_EVALS / "cross-file-helper-auth-safe",
                "--out-dir",
                ci_safe_out,
                "--fail-on",
                "high",
            )
            self.assertEqual(res_ci_safe.returncode, 0, res_ci_safe.stderr)
            pr_comment_safe = (ci_safe_out / "pr-comment.md").read_text(encoding="utf-8")
            self.assertIn("Cross-File Graph", pr_comment_safe)

            ci_vuln_out = Path(tmp) / "ci-vuln"
            ci_exit, ci_summary = run_ci_gate(
                [str(MULTIFILE_EVALS / "cross-file-write-asymmetry-vuln")],
                out_dir=ci_vuln_out,
                fail_on="high",
            )
            self.assertEqual(ci_exit, 1)
            self.assertFalse(ci_summary["passed"])
            pr_comment_vuln = (ci_vuln_out / "pr-comment.md").read_text(encoding="utf-8")
            self.assertIn("Cross-File Graph", pr_comment_vuln)
            rep_vuln, _ = _audit_dir(MULTIFILE_EVALS / "cross-file-write-asymmetry-vuln")
            direct_comment = render_pr_comment(rep_vuln, {"candidates": []}, fail_on="high", failed=True)
            self.assertIn("Cross-File Graph", direct_comment)

        # 6d. Terminal view renderers
        rep_pda, _ = _audit_dir(MULTIFILE_EVALS / "cross-file-pda-collision-vuln")
        poc_pda = generate_poc_suite(rep_pda, harness="anchor")
        buf = io.StringIO()
        v = View(out=buf, color=False)
        render_terminal_workspace_graph(v, rep_pda["workspace_graph"])
        render_terminal_poc(v, poc_pda)
        term_out = buf.getvalue()
        self.assertIn("create_vault", term_out)
        self.assertIn("domain=user_data", term_out)
        self.assertIn("SOL-042", term_out)

        # 6e. Markdown, HTML (balanced DOM), and SARIF for SOL-042..SOL-045
        md_clean = render_markdown_report(rep_pda, poc_suite=poc_pda)
        html_clean = render_html_report(rep_pda, poc_suite=poc_pda)
        self.assertIn("Cross-File Workspace Graph", md_clean)
        self.assertIn("Exploit PoC Harnesses", md_clean)
        self.assertIn("Cross-File Workspace Graph", html_clean)
        self.assertIn("Exploit PoC Harnesses", html_clean)
        self.assertIn("<!DOCTYPE html>", html_clean)

        parser = _TagBalanceParser()
        parser.feed(html_clean)
        self.assertEqual(parser.errors, [], f"Unbalanced HTML tags: {parser.errors}")
        self.assertEqual(parser.stack, [], f"Unclosed HTML tags: {parser.stack}")

        sarif_all = render_sarif_report(
            {
                "target": {"name": "cross-file-check", "root": "."},
                "findings": [
                    {
                        "id": f"LC-0{i}",
                        "rule_id": f"SOL-{i:03d}",
                        "title": f"Cross-file rule {i}",
                        "severity": "high",
                        "confidence": "high",
                        "source": "static_analyzer",
                        "fv_recommendation": "patch_only",
                        "category": "Cross-File Analysis",
                        "summary": "summary",
                        "root_cause": "root",
                        "recommendation": "fix",
                        "evidence": [{"file": "src/instructions/a.rs", "line": 10}],
                    }
                    for i in range(42, 46)
                ],
            }
        )
        rules_by_id = {
            r["id"]: r["properties"]["tags"]
            for r in sarif_all["runs"][0]["tool"]["driver"]["rules"]
        }
        for i in range(42, 46):
            self.assertEqual(
                rules_by_id[f"SOL-{i:03d}"],
                ["solana", "rust", "cross-file", "security"],
            )

        # 6f. XSS & Markdown pipe/backtick injection escaping across Graph + PoC rendering
        poisoned_report = json.loads(json.dumps(rep_pda))
        poisoned_report["workspace_graph"] = {
            "format": "leancat.workspace-graph.v1",
            "files_indexed": 3,
            "multi_file": True,
            "modules": [],
            "helper_functions": [],
            "cross_file_edges": [
                {
                    "caller_file": 'src/<script>alert("cf")</script>|a.rs',
                    "caller_fn": "swap|<img src=x onerror=alert(1)>",
                    "caller_line": 12,
                    "callee_file": "src/utils/`bt`cpi.rs",
                    "callee_fn": "<svg onload=alert(2)>",
                    "propagated_guards": ["signer_check|<script>x</script>"],
                }
            ],
            "shared_state_accounts": [
                {
                    "state": "Vault|<script>alert('st')</script>",
                    "file": "src/state.rs",
                    "line": 4,
                    "authority_fields": ["authority"],
                    "pause_fields": ["paused"],
                    "closed_fields": [],
                    "writers": [
                        {
                            "instruction": "withdraw|<img src=x onerror=1>",
                            "file": "src/instructions/withdraw.rs",
                            "line": 10,
                            "struct": "Withdraw",
                            "account_field": "vault",
                            "is_init": False,
                            "is_close": False,
                            "safe_close": False,
                            "sets_closed_flag": False,
                            "checks_closed": False,
                            "any_peer_bound": False,
                            "mutated_fields": ["balance"],
                            "guards": ["authority_check"],
                        }
                    ],
                    "readers": [],
                    "writer_files": ["src/instructions/withdraw.rs"],
                    "cross_file_access": True,
                }
            ],
            "pda_namespaces": [
                {
                    "file": "src/instructions/a.rs",
                    "line": 15,
                    "source_kind": "anchor_attr",
                    "struct": "CreateVault",
                    "instruction": "create_vault",
                    "account_name": "vault|<script>alert('pda')</script>",
                    "account_type": "Vault",
                    "seeds_raw": ['b"seed|<img src=x onerror=3>"'],
                    "domain_tag": "seed|<script>d</script>",
                    "seed_signature": "seed|<script>s</script>",
                    "has_bump": True,
                    "seeds_program": "",
                }
            ],
            "helper_checks_propagated": 2,
        }
        poisoned_poc = {
            "format": POC_FORMAT,
            "harness": "litesvm",
            "target": 'evil|<script>alert("t")</script>',
            "framework": "anchor",
            "audit_digest": "abcd1234",
            "poc_count": 1,
            "pocs": [
                {
                    "finding_id": "LC-001",
                    "rule_id": "SOL-042",
                    "severity": "high",
                    "title": 'Collision | <script>alert("title")</script>',
                    "handler": "handler|<img src=x onerror=alert(4)>",
                    "file": "src/`bt`<svg onload=alert(5)>.rs",
                    "line": 10,
                    "harness": "litesvm",
                    "filename": "leancat_poc_lc_001_sol_042.rs",
                    "attack_steps": ["Step 1 <script>alert('step')</script> | pipe"],
                    "expected_assertion": "assert! <img src=x onerror=alert(6)>",
                    "rust_code": "// safe rust\nfn test() { assert!(true); }\n",
                    "verification_status": VERIFICATION_STATUS,
                }
            ],
        }

        html_xss = render_html_report(poisoned_report, poc_suite=poisoned_poc)
        for forbidden_raw in (
            '<script>alert("cf")</script>',
            "<img src=x onerror=alert(1)>",
            "<svg onload=alert(2)>",
            "<script>alert('st')</script>",
            "<script>alert('pda')</script>",
            '<script>alert("title")</script>',
            "<img src=x onerror=alert(4)>",
            "<svg onload=alert(5)>",
            "<script>alert('step')</script>",
        ):
            self.assertNotIn(forbidden_raw, html_xss, f"Raw XSS payload leaked in HTML: {forbidden_raw}")
        self.assertIn("&lt;script&gt;", html_xss)

        xss_parser = _TagBalanceParser()
        xss_parser.feed(html_xss)
        self.assertEqual(xss_parser.errors, [], f"Poisoned HTML broke tag balance: {xss_parser.errors}")
        self.assertEqual(xss_parser.stack, [], f"Poisoned HTML left unclosed tags: {xss_parser.stack}")

        md_xss = render_markdown_report(poisoned_report, poc_suite=poisoned_poc)
        poc_md_xss = render_poc_markdown(poisoned_poc)
        for md_blob in (md_xss, poc_md_xss):
            self.assertNotIn('<script>alert("title")</script>', md_blob)
            self.assertNotIn("<script>alert('step')</script>", md_blob)
            self.assertNotIn("<img src=x onerror=alert(6)>", md_blob)
            self.assertIn("&lt;script&gt;", md_blob)
        # Table pipes escaped in Markdown table rows
        self.assertIn(r"\|", md_xss)
        self.assertIn(r"\|", poc_md_xss)


if __name__ == "__main__":
    unittest.main()
