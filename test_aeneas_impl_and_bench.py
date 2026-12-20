"""Comprehensive unittest suite for Options B & C:
- Option B: Live Lean 4 Aeneas extracted-Rust implementation proofs (`verify_aeneas_implementation`),
  refinement drift detection (missing fn, arity mismatch, sorry/axiom/@[extern], buggy body),
  .verdict.axioms trust receipts (CORE_CRATE_SHA256, EXTRACTED_LEAN_SHA256, trust boundary),
  and symlink/overwrite security.
- Option C: Solana Security & Lean 4 Benchmark Harness (`run_benchmark_suite`,
  `render_benchmark_markdown` XSS/Markdown escaping, `write_benchmark_report` symlink/overwrite security),
  CLI integration (`leancat bench`, `leancat aeneas --verify-impl`),
  and static security validation of launch assets (`action.yml`, `scripts/install.sh`, `pyproject.toml`).
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, List, Optional
from unittest import mock

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.aeneas import (  # noqa: E402
    AENEAS_IMPL_VERIFY_FORMAT,
    analyze_aeneas_readiness,
    check_aeneas_refinement,
    verify_aeneas_implementation,
)
from leancat.bench import (  # noqa: E402
    BENCH_FORMAT,
    BENCH_SUITES,
    discover_benchmark_cases,
    render_benchmark_markdown,
    run_benchmark_suite,
    write_benchmark_report,
)
from leancat.ingest import ingest_target  # noqa: E402
from leancat.verdict import ALLOWED_AXIOMS  # noqa: E402

AENEAS_FIXTURE = ROOT / "evals/solana/aeneas-impl-verified"
AENEAS_EXTRACTED_LEAN = AENEAS_FIXTURE / "extracted_lean"


def _extract_action_run_blocks(action_text: str) -> List[str]:
    """Extract all YAML `run:` script blocks (inline or block scalar) from action.yml."""
    lines = action_text.splitlines()
    blocks: List[str] = []
    idx = 0
    while idx < len(lines):
        m = re.match(r"^(\s*)run\s*:\s*(.*)$", lines[idx])
        if not m:
            idx += 1
            continue
        base_indent = len(m.group(1))
        rest = m.group(2).strip()
        if rest and not rest.startswith(("|", ">")):
            blocks.append(rest)
            idx += 1
            continue
        body_lines: List[str] = []
        idx += 1
        while idx < len(lines):
            ln = lines[idx]
            if not ln.strip():
                body_lines.append("")
                idx += 1
                continue
            indent = len(ln) - len(ln.lstrip(" "))
            if indent <= base_indent:
                break
            body_lines.append(ln)
            idx += 1
        blocks.append("\n".join(body_lines))
    return blocks


class AeneasImplAndBenchTests(unittest.TestCase):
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
            cwd=str(ROOT),
        )

    # ------------------------------------------------------------------
    # 1. Option B: Live Lean 4 Aeneas Implementation Proof & Receipt
    # ------------------------------------------------------------------
    def test_verify_aeneas_implementation_live_lean4_and_receipt(self) -> None:
        self.assertTrue(AENEAS_FIXTURE.is_dir())
        self.assertTrue((AENEAS_EXTRACTED_LEAN / "LeanCatCore.lean").is_file())

        # Fixture itself must be 100% Aeneas-ready (3/3 pure functions)
        ws = ingest_target([str(AENEAS_FIXTURE)])
        try:
            from leancat.analyze.rust_parser import parse_program_ir

            ir = parse_program_ir(ws.rust_files)
            readiness = analyze_aeneas_readiness(ir)
            ready_names = {f["name"] for f in readiness["ready_functions"]}
            self.assertEqual(
                ready_names,
                {"withdraw_core", "deposit_core", "set_max_limit_core"},
            )
            self.assertEqual(readiness["incompatible_count"], 0)
        finally:
            ws.cleanup()

        with tempfile.TemporaryDirectory(prefix="leancat-aeneas-impl-") as tmp:
            tmp_path = Path(tmp)
            out_dir = tmp_path / "artifacts"
            verdict_out = tmp_path / "impl.verdict.axioms"

            res = verify_aeneas_implementation(
                AENEAS_FIXTURE,
                extracted_lean_dir=AENEAS_EXTRACTED_LEAN,
                out_dir=out_dir,
                verdict_out=verdict_out,
                overwrite=False,
            )

            self.assertEqual(res["format"], AENEAS_IMPL_VERIFY_FORMAT)
            self.assertEqual(res["status"], "proved", res)
            self.assertEqual(res["verdict"], "VERIFIED_NO_SORRY", res)
            self.assertEqual(
                res["implementation_link"],
                "aeneas_extracted_rust_implementation",
            )
            self.assertRegex(res["core_crate_sha256"], r"^[0-9a-f]{64}$")
            self.assertRegex(res["extracted_lean_sha256"], r"^[0-9a-f]{64}$")
            self.assertEqual(
                set(res.get("bound_functions", [])),
                {
                    "LeanCatCore.withdraw_core",
                    "LeanCatCore.deposit_core",
                    "LeanCatCore.set_max_limit_core",
                },
            )
            self.assertEqual(
                set(res["refinement"]["matched_functions"]),
                {"withdraw_core", "deposit_core", "set_max_limit_core"},
            )
            self.assertFalse(res["refinement"]["drift_detected"])
            self.assertGreaterEqual(len(res["results"]), 6)

            for item in res["results"]:
                self.assertEqual(item["status"], "proved", item)
                axioms = set(item.get("axioms", []))
                self.assertNotIn("sorryAx", axioms, f"sorryAx leaked in {item}")
                self.assertTrue(
                    axioms.issubset(ALLOWED_AXIOMS),
                    f"disallowed axiom(s) in {item}: {axioms - ALLOWED_AXIOMS}",
                )

            # Exported core crate persisted cleanly inside out_dir
            self.assertTrue((out_dir / "core_crate" / "Cargo.toml").is_file())
            self.assertTrue((out_dir / "core_crate" / "src" / "lib.rs").is_file())

            # Inspect persisted .verdict.axioms receipt
            self.assertEqual(res["verdict_axioms_path"], str(verdict_out))
            self.assertTrue(verdict_out.is_file())
            receipt = verdict_out.read_text(encoding="utf-8")
            self.assertIn("VERDICT: VERIFIED_NO_SORRY", receipt)
            self.assertIn("implementation_link: aeneas_extracted_rust_implementation", receipt)
            self.assertIn(f"CORE_CRATE_SHA256: {res['core_crate_sha256']}", receipt)
            self.assertIn(f"EXTRACTED_LEAN_SHA256: {res['extracted_lean_sha256']}", receipt)
            self.assertNotIn("sorryAx", receipt)

            # [EXTERNAL_TRUST_BOUNDARY] must reflect Charon/Aeneas + Solana sBPF/Anchor wrapper
            self.assertIn("[EXTERNAL_TRUST_BOUNDARY]", receipt)
            boundary_section = receipt.split("[EXTERNAL_TRUST_BOUNDARY]", 1)[1].split("[NOT_CLAIMED]", 1)[0]
            self.assertIn("Charon", boundary_section)
            self.assertIn("Aeneas", boundary_section)
            self.assertIn("sBPF", boundary_section)

            # overwrite=False must refuse clobbering an existing verdict receipt
            with self.assertRaises(FileExistsError):
                verify_aeneas_implementation(
                    AENEAS_FIXTURE,
                    extracted_lean_dir=AENEAS_EXTRACTED_LEAN,
                    verdict_out=verdict_out,
                    overwrite=False,
                )

            # overwrite=True succeeds cleanly
            res_overwrite = verify_aeneas_implementation(
                AENEAS_FIXTURE,
                extracted_lean_dir=AENEAS_EXTRACTED_LEAN,
                verdict_out=verdict_out,
                overwrite=True,
            )
            self.assertEqual(res_overwrite["verdict"], "VERIFIED_NO_SORRY")

    # ------------------------------------------------------------------
    # 2. Option B: Refinement Drift Detection & Kernel Failure Guardrails
    # ------------------------------------------------------------------
    def test_verify_aeneas_refinement_drift_and_forbidden_constructs(self) -> None:
        base_lean = (AENEAS_EXTRACTED_LEAN / "LeanCatCore.lean").read_text(encoding="utf-8")

        drift_cases = {
            "missing_function": re.sub(
                r"/-- Aeneas-extracted pure max-limit update.*?end LeanCatCore",
                "end LeanCatCore",
                base_lean,
                flags=re.DOTALL,
            ),
            "arity_mismatch": base_lean.replace(
                "def withdraw_core (balance : Nat) (amount : Nat) : Option Nat :=",
                "def withdraw_core (balance : Nat) : Option Nat :=",
            ).replace("amount", "balance"),
            "injected_sorry": base_lean.replace(
                "some (balance - amount)",
                "sorry",
            ),
            "injected_axiom": base_lean.replace(
                "end LeanCatCore",
                "axiom cheat_solvency : True\n\nend LeanCatCore",
            ),
            "injected_extern": base_lean.replace(
                "def set_max_limit_core",
                '@[extern "c_set_max_limit"]\ndef set_max_limit_core',
            ),
        }

        for case_name, mutated_lean in drift_cases.items():
            with self.subTest(drift_case=case_name):
                with tempfile.TemporaryDirectory(prefix=f"leancat-drift-{case_name}-") as tmp:
                    tmp_path = Path(tmp)
                    lean_dir = tmp_path / "extracted"
                    lean_dir.mkdir()
                    (lean_dir / "LeanCatCore.lean").write_text(mutated_lean, encoding="utf-8")
                    verdict_out = tmp_path / "drift.verdict.axioms"

                    res = verify_aeneas_implementation(
                        AENEAS_FIXTURE,
                        extracted_lean_dir=lean_dir,
                        verdict_out=verdict_out,
                        overwrite=True,
                    )
                    self.assertEqual(res["status"], "refinement_drift_detected", res)
                    self.assertEqual(res["verdict"], "FAILED", res)
                    self.assertNotEqual(res["verdict"], "VERIFIED_NO_SORRY")
                    self.assertEqual(res["implementation_link"], "refinement_drift_detected")
                    self.assertTrue(res["refinement"]["drift_detected"])
                    self.assertGreaterEqual(len(res["refinement"]["drift_reasons"]), 1)

                    receipt = verdict_out.read_text(encoding="utf-8")
                    self.assertIn("VERDICT: FAILED", receipt)
                    self.assertNotIn("VERDICT: VERIFIED_NO_SORRY", receipt)

        # Buggy Lean implementation (no drift in signature, but wrong arithmetic) must fail Lean 4 kernel
        buggy_lean = base_lean.replace(
            "some (balance - amount)",
            "some (balance + amount)",
        )
        with tempfile.TemporaryDirectory(prefix="leancat-buggy-lean-") as tmp:
            lean_dir = Path(tmp) / "extracted"
            lean_dir.mkdir()
            (lean_dir / "LeanCatCore.lean").write_text(buggy_lean, encoding="utf-8")
            res_bug = verify_aeneas_implementation(
                AENEAS_FIXTURE,
                extracted_lean_dir=lean_dir,
            )
            self.assertEqual(res_bug["status"], "failed", res_bug)
            self.assertEqual(res_bug["verdict"], "FAILED", res_bug)
            self.assertNotEqual(res_bug["verdict"], "VERIFIED_NO_SORRY")

        # Direct unit check of check_aeneas_refinement on missing function
        ws = ingest_target([str(AENEAS_FIXTURE)])
        try:
            from leancat.analyze.rust_parser import parse_program_ir

            ir = parse_program_ir(ws.rust_files)
            ref = check_aeneas_refinement(
                ir,
                {"src/lib.rs": ws.rust_files["src/lib.rs"]},
                {"LeanCatCore.lean": drift_cases["missing_function"]},
            )
            self.assertTrue(ref["drift_detected"])
            self.assertIn("set_max_limit_core", ref["unmatched_core_functions"])
        finally:
            ws.cleanup()

    # ------------------------------------------------------------------
    # 3. Option B: Symlink Security & Honest Toolchain-Unavailable Fallback
    # ------------------------------------------------------------------
    def test_verify_aeneas_symlink_rejection_and_toolchain_unavailable(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leancat-aeneas-sec-") as tmp:
            tmp_path = Path(tmp)
            real_lean_dir = tmp_path / "real_lean"
            shutil.copytree(AENEAS_EXTRACTED_LEAN, real_lean_dir)

            # 1. Symlinked extracted_lean_dir must be rejected
            symlink_lean_dir = tmp_path / "symlink_lean"
            os.symlink(real_lean_dir, symlink_lean_dir)
            with self.assertRaises(ValueError):
                verify_aeneas_implementation(
                    AENEAS_FIXTURE,
                    extracted_lean_dir=symlink_lean_dir,
                )

            # 2. Symlinked .lean file inside extracted_lean_dir must be rejected
            nested_dir = tmp_path / "nested_lean"
            nested_dir.mkdir()
            os.symlink(real_lean_dir / "LeanCatCore.lean", nested_dir / "LeanCatCore.lean")
            with self.assertRaises(ValueError):
                verify_aeneas_implementation(
                    AENEAS_FIXTURE,
                    extracted_lean_dir=nested_dir,
                )

            # 3. Symlinked verdict_out leaf must be rejected
            victim = tmp_path / "victim.txt"
            victim.write_text("DO_NOT_OVERWRITE", encoding="utf-8")
            symlink_verdict = tmp_path / "verdict_link.axioms"
            os.symlink(victim, symlink_verdict)
            with self.assertRaises(ValueError):
                verify_aeneas_implementation(
                    AENEAS_FIXTURE,
                    extracted_lean_dir=real_lean_dir,
                    verdict_out=symlink_verdict,
                    overwrite=True,
                )
            self.assertEqual(victim.read_text(encoding="utf-8"), "DO_NOT_OVERWRITE")

            # 4. Symlinked ancestor directory for verdict_out must be rejected
            real_out_parent = tmp_path / "real_out_parent"
            real_out_parent.mkdir()
            sym_out_parent = tmp_path / "sym_out_parent"
            os.symlink(real_out_parent, sym_out_parent)
            with self.assertRaises(ValueError):
                verify_aeneas_implementation(
                    AENEAS_FIXTURE,
                    extracted_lean_dir=real_lean_dir,
                    verdict_out=sym_out_parent / "impl.verdict.axioms",
                    overwrite=True,
                )

        # 5. Without extracted_lean_dir and with charon/aeneas unavailable -> honest fallback
        fake_toolchain = {
            "charon": {"available": False, "version": None, "path": None},
            "aeneas": {"available": False, "version": None, "path": None},
            "cargo": {"available": True, "version": "cargo 1.80", "path": "/usr/bin/cargo"},
            "rustc": {"available": True, "version": "rustc 1.80", "path": "/usr/bin/rustc"},
            "lake": {"available": False, "version": None, "path": None},
            "ready_for_extraction": False,
        }
        with mock.patch("leancat.aeneas.detect_aeneas_toolchain", return_value=fake_toolchain):
            res_unavail = verify_aeneas_implementation(AENEAS_FIXTURE)
            self.assertEqual(res_unavail["status"], "toolchain_unavailable")
            self.assertEqual(res_unavail["verdict"], "FAILED")
            self.assertEqual(
                res_unavail["implementation_link"],
                "abstract_model_synthesized_from_ir",
            )
            self.assertTrue(res_unavail.get("next_steps"))

    # ------------------------------------------------------------------
    # 4. Option C: Benchmark Harness (All 4 Suites, Lean 4, XSS & Symlinks)
    # ------------------------------------------------------------------
    def test_benchmark_suite_all_four_suites_markdown_xss_and_security(self) -> None:
        # Discovery ignores non-benchmark Aeneas helper directories
        discovered = discover_benchmark_cases(ROOT)
        discovered_names = {c["name"] for c in discovered}
        self.assertNotIn("aeneas-core-math", discovered_names)
        self.assertNotIn("aeneas-impl-verified", discovered_names)
        self.assertIn("anchor-limit", discovered_names)

        # Unknown suite raises ValueError
        with self.assertRaises(ValueError):
            run_benchmark_suite(ROOT, suites=["nonexistent_suite"])

        # Full deterministic run across all 5 suites
        bench = run_benchmark_suite(ROOT)
        self.assertEqual(bench["format"], BENCH_FORMAT)
        self.assertEqual(bench["mode"], "deterministic")
        self.assertEqual(tuple(bench["suites"]), BENCH_SUITES)

        # Ensure clean JSON serialization and no host absolute path leaks
        serialized = json.dumps(bench)
        self.assertNotIn(str(ROOT), serialized)

        summary = bench["summary"]
        self.assertEqual(summary["total_cases"], 84)
        self.assertEqual(summary["tp"], 41)
        self.assertEqual(summary["tn"], 43)
        self.assertEqual(summary["fp"], 0)
        self.assertEqual(summary["fn"], 0)
        self.assertEqual(summary["recall"], 1.0)
        self.assertEqual(summary["precision"], 1.0)
        self.assertEqual(summary["f1"], 1.0)
        self.assertEqual(summary["false_positive_rate"], 0.0)
        self.assertGreaterEqual(summary["total_duration_ms"], 0.0)

        for suite_name in BENCH_SUITES:
            self.assertIn(suite_name, bench["by_suite"])
            s_metrics = bench["by_suite"][suite_name]
            self.assertGreater(s_metrics["total_cases"], 0)
            self.assertEqual(s_metrics["recall"], 1.0, f"{suite_name} recall < 1.0: {s_metrics}")
            self.assertEqual(s_metrics["precision"], 1.0, f"{suite_name} precision < 1.0: {s_metrics}")
            self.assertEqual(s_metrics["fp"], 0, f"{suite_name} had FPs: {s_metrics}")
            self.assertEqual(s_metrics["fn"], 0, f"{suite_name} had FNs: {s_metrics}")

        # Live Lean 4 verification mode on contracts suite
        contracts_lean = run_benchmark_suite(ROOT, suites=["contracts"], verify_lean=True)
        lv = contracts_lean["lean_verification"]
        self.assertIsNotNone(lv)
        self.assertEqual(lv["cases_checked"], 2)
        self.assertTrue(lv["zero_sorry_all"])
        self.assertEqual(lv["proof_rate"], 1.0)

        # Markdown leaderboard rendering + adversarial XSS/Markdown escaping
        md_clean = render_benchmark_markdown(bench)
        self.assertIn("Headline Metrics", md_clean)
        self.assertIn("Per-Suite Breakdown", md_clean)
        self.assertIn("Per-Case Results", md_clean)
        self.assertIn("100.0%", md_clean)

        poisoned = json.loads(json.dumps(bench))
        poisoned["provider"] = '<script>alert("p")</script>'
        poisoned["model"] = '<img src=x onerror=alert(1)> | `bt`'
        poisoned["cases"][0]["name"] = 'evil<svg onload=alert(2)> | line1\nline2\u202e`tick`'
        poisoned["cases"][0]["rule_ids"] = ['SOL-001<script>x</script>|pipe']
        md_poisoned = render_benchmark_markdown(poisoned)
        self.assertNotIn("<script>alert(", md_poisoned)
        self.assertNotIn("<script>x</script>", md_poisoned)
        self.assertNotIn("<img src=x onerror=alert(1)>", md_poisoned)
        self.assertNotIn("<svg onload=alert(2)>", md_poisoned)
        self.assertNotIn("\u202e", md_poisoned)
        self.assertIn("&lt;script&gt;", md_poisoned)
        self.assertIn("&lt;svg onload=alert(2)&gt;", md_poisoned)

        # write_benchmark_report symlink & overwrite security
        with tempfile.TemporaryDirectory(prefix="leancat-bench-sec-") as tmp:
            tmp_path = Path(tmp)
            md_out = tmp_path / "leaderboard.md"
            json_out = tmp_path / "leaderboard.json"

            written_md = write_benchmark_report(bench, md_out, overwrite=False)
            self.assertEqual(written_md, md_out)
            self.assertIn("Headline Metrics", md_out.read_text(encoding="utf-8"))

            written_json = write_benchmark_report(bench, json_out, overwrite=False)
            self.assertEqual(written_json, json_out)
            loaded = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(loaded["format"], BENCH_FORMAT)

            # Overwrite refused by default
            with self.assertRaises(FileExistsError):
                write_benchmark_report(bench, md_out, overwrite=False)

            # Overwrite allowed with overwrite=True
            write_benchmark_report(bench, md_out, overwrite=True)

            # Symlink leaf rejected
            victim = tmp_path / "victim.md"
            victim.write_text("SAFE", encoding="utf-8")
            sym_leaf = tmp_path / "sym_report.md"
            os.symlink(victim, sym_leaf)
            with self.assertRaises(ValueError):
                write_benchmark_report(bench, sym_leaf, overwrite=True)
            self.assertEqual(victim.read_text(encoding="utf-8"), "SAFE")

            # Symlink ancestor directory rejected
            real_dir = tmp_path / "real_dir"
            real_dir.mkdir()
            sym_dir = tmp_path / "sym_dir"
            os.symlink(real_dir, sym_dir)
            with self.assertRaises(ValueError):
                write_benchmark_report(bench, sym_dir / "out.md", overwrite=True)

    # ------------------------------------------------------------------
    # 5. CLI Integration Tests: `leancat bench` & `leancat aeneas --verify-impl`
    # ------------------------------------------------------------------
    def test_cli_bench_and_aeneas_verify_impl_end_to_end(self) -> None:
        # 5a. `leancat bench --json`
        res_bench = self.cmd("bench", "--json")
        self.assertEqual(res_bench.returncode, 0, res_bench.stderr)
        bench_payload = json.loads(res_bench.stdout)
        self.assertEqual(bench_payload["format"], BENCH_FORMAT)
        self.assertEqual(bench_payload["summary"]["recall"], 1.0)
        self.assertEqual(bench_payload["summary"]["precision"], 1.0)
        self.assertEqual(bench_payload["summary"]["fp"], 0)
        self.assertEqual(set(bench_payload["by_suite"].keys()), set(BENCH_SUITES))

        with tempfile.TemporaryDirectory(prefix="leancat-cli-bc-") as tmp:
            tmp_path = Path(tmp)

            # 5b. `leancat bench --suite multifile --out <tmp>/bench.md`
            bench_md_path = tmp_path / "bench.md"
            res_mf = self.cmd(
                "bench",
                "--suite",
                "multifile",
                "--out",
                bench_md_path,
            )
            self.assertEqual(res_mf.returncode, 0, res_mf.stderr)
            self.assertTrue(bench_md_path.is_file())
            md_text = bench_md_path.read_text(encoding="utf-8")
            self.assertIn("multifile", md_text)
            self.assertIn("100.0%", md_text)

            # 5c. `leancat aeneas evals/solana/aeneas-impl-verified --verify-impl ... --json`
            verdict_path = tmp_path / "impl.verdict.axioms"
            res_aeneas = self.cmd(
                "aeneas",
                "evals/solana/aeneas-impl-verified",
                "--verify-impl",
                "--extracted-lean-dir",
                "evals/solana/aeneas-impl-verified/extracted_lean",
                "--verdict-out",
                verdict_path,
                "--json",
            )
            self.assertEqual(res_aeneas.returncode, 0, res_aeneas.stderr)
            aeneas_payload = json.loads(res_aeneas.stdout)
            impl = aeneas_payload.get("implementation_verification")
            self.assertIsNotNone(impl, aeneas_payload)
            self.assertEqual(impl["format"], AENEAS_IMPL_VERIFY_FORMAT)
            self.assertEqual(impl["status"], "proved")
            self.assertEqual(impl["verdict"], "VERIFIED_NO_SORRY")
            self.assertEqual(
                impl["implementation_link"],
                "aeneas_extracted_rust_implementation",
            )
            self.assertTrue(verdict_path.is_file())
            verdict_text = verdict_path.read_text(encoding="utf-8")
            self.assertIn("VERDICT: VERIFIED_NO_SORRY", verdict_text)
            self.assertIn("CORE_CRATE_SHA256:", verdict_text)
            self.assertIn("EXTRACTED_LEAN_SHA256:", verdict_text)
            self.assertNotIn("sorryAx", verdict_text)

    # ------------------------------------------------------------------
    # 6. Static Validation of Launch Assets (`action.yml`, `install.sh`, `pyproject.toml`)
    # ------------------------------------------------------------------
    def test_launch_assets_action_install_script_and_pyproject(self) -> None:
        # 6a. action.yml exists, defines inputs/outputs, ZERO `${{ ... }}` inside `run:` shell scripts
        action_file = ROOT / "action.yml"
        self.assertTrue(action_file.is_file(), "action.yml is missing")
        action_text = action_file.read_text(encoding="utf-8")

        self.assertIn("inputs:", action_text)
        self.assertIn("outputs:", action_text)
        self.assertIn('using: "composite"', action_text)
        for req_input in ("path:", "fail-on:", "out-dir:", "proposal:", "approval:", "upload-sarif:", "python-version:"):
            self.assertIn(req_input, action_text, f"action.yml missing input {req_input}")
        for req_output in ("readiness:", "sarif-file:", "pr-comment-file:", "verdict-axioms-file:", "exit-code:"):
            self.assertIn(req_output, action_text, f"action.yml missing output {req_output}")

        run_blocks = _extract_action_run_blocks(action_text)
        self.assertGreaterEqual(len(run_blocks), 1, "expected at least one `run:` block in action.yml")
        for idx, block in enumerate(run_blocks):
            self.assertNotIn(
                "${{",
                block,
                f"GitHub Actions expression injection risk inside action.yml run block #{idx}:\n{block}",
            )
            self.assertNotRegex(
                block,
                r"\$\{\{\s*inputs\.",
                f"Direct `${{{{ inputs.* }}}}` interpolation found in action.yml run block #{idx}",
            )

        # 6b. scripts/install.sh exists, is executable, passes `sh -n`, and `--help` works
        install_sh = ROOT / "scripts/install.sh"
        self.assertTrue(install_sh.is_file(), "scripts/install.sh is missing")
        self.assertTrue(os.access(install_sh, os.X_OK), "scripts/install.sh must be executable")
        install_text = install_sh.read_text(encoding="utf-8")
        self.assertIn("set -eu", install_text)
        self.assertIn("https://github.com/leancatharness/leancat.git", install_text)

        syntax_check = subprocess.run(
            ["sh", "-n", str(install_sh)],
            capture_output=True,
            text=True,
        )
        self.assertEqual(syntax_check.returncode, 0, syntax_check.stderr)

        help_check = subprocess.run(
            ["sh", str(install_sh), "--help"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(help_check.returncode, 0, help_check.stderr)
        self.assertIn("--from-local", help_check.stdout)
        self.assertIn("--prefix", help_check.stdout)

        # 6c. pyproject.toml points to https://github.com/leancatharness/leancat and dependencies = []
        pyproject_file = ROOT / "pyproject.toml"
        self.assertTrue(pyproject_file.is_file(), "pyproject.toml is missing")
        pyproject_text = pyproject_file.read_text(encoding="utf-8")
        self.assertIn('Homepage = "https://github.com/leancatharness/leancat"', pyproject_text)
        self.assertIn('Repository = "https://github.com/leancatharness/leancat"', pyproject_text)
        self.assertIn("dependencies = []", pyproject_text)
        self.assertIn('requires-python = ">=3.9"', pyproject_text)
        self.assertIn('leancat = "leancat.cli:main"', pyproject_text)


if __name__ == "__main__":
    unittest.main()
