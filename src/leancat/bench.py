"""Solana Security & Lean 4 Benchmark Harness (`leancat.bench.v1`)."""
from __future__ import annotations

import errno
import json
import os
import re
import stat
import time
import unicodedata
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat.audit import run_security_audit
from leancat.ingest import ingest_target
from leancat.propose import build_fv_proposal, make_fv_approval
from leancat.verdict import ALLOWED_AXIOMS, FORBIDDEN_AXIOMS, classify_verdict
from leancat.verify import verify_proposal

BENCH_FORMAT = "leancat.bench.v1"
BENCH_SUITES: Tuple[str, ...] = ("baseline", "postmortems", "contracts", "multifile", "rootbit", "rattle")

_VULN_SUFFIXES: Tuple[str, ...] = ("-vuln", "-broken")
_SAFE_SUFFIXES: Tuple[str, ...] = ("-fixed", "-safe", "-valid")
_NESTED_SUITE_DIRS = frozenset({"postmortems", "contracts", "multifile", "rootbit", "rattle"})
_COUNTED_SEVERITIES = frozenset({"critical", "high", "medium"})

__all__ = [
    "BENCH_FORMAT",
    "BENCH_SUITES",
    "discover_benchmark_cases",
    "run_benchmark_suite",
    "render_benchmark_markdown",
    "write_benchmark_report",
]


def _normalize_suites(suites: Optional[Sequence[str]]) -> List[str]:
    """Validate and normalize requested benchmark suites against BENCH_SUITES."""
    if suites is None:
        return list(BENCH_SUITES)
    raw_items: List[str] = [suites] if isinstance(suites, str) else list(suites)
    if not raw_items:
        return list(BENCH_SUITES)

    normalized: List[str] = []
    seen = set()
    for raw in raw_items:
        name = str(raw).strip().lower()
        if name not in BENCH_SUITES:
            allowed = ", ".join(BENCH_SUITES)
            raise ValueError(
                f"unknown benchmark suite {raw!r}; expected one of: {allowed}"
            )
        if name not in seen:
            seen.add(name)
            normalized.append(name)
    return normalized


def _classify_case_dir_name(name: str) -> Optional[bool]:
    """Classify a benchmark directory name into expected_vulnerable or None if not a benchmark."""
    if name.endswith(_VULN_SUFFIXES):
        return True
    if name.endswith(_SAFE_SUFFIXES):
        return False
    return None


def discover_benchmark_cases(
    repo_root: Path,
    *,
    suites: Optional[Sequence[str]] = None,
) -> List[Dict[str, Any]]:
    """Discover Solana benchmark cases across baseline, postmortems, contracts, multifile, rootbit, and rattle suites.

    Non-benchmark helper directories (such as `aeneas-core-math` or `aeneas-impl-verified`)
    that do not end in `-vuln`, `-broken`, `-fixed`, `-safe`, or `-valid` are ignored.
    """
    root = Path(repo_root).resolve()
    if not root.is_dir():
        raise ValueError(f"benchmark repository root does not exist: {repo_root}")

    selected_suites = _normalize_suites(suites)
    solana_dir = root / "evals" / "solana"
    discovered: List[Dict[str, Any]] = []

    for suite in selected_suites:
        suite_cases: List[Dict[str, Any]] = []
        if suite == "baseline":
            if solana_dir.is_dir() and not solana_dir.is_symlink():
                for child in sorted(solana_dir.iterdir(), key=lambda p: p.name):
                    if (
                        child.name.startswith(".")
                        or child.name in _NESTED_SUITE_DIRS
                        or child.is_symlink()
                        or not child.is_dir()
                    ):
                        continue
                    expected_vuln = _classify_case_dir_name(child.name)
                    if expected_vuln is None:
                        continue
                    suite_cases.append(
                        {
                            "id": f"baseline/{child.name}",
                            "name": child.name,
                            "suite": "baseline",
                            "path": str(child),
                            "rel_path": child.relative_to(root).as_posix(),
                            "expected_vulnerable": expected_vuln,
                        }
                    )
            anchor_limit = root / "examples" / "anchor-limit"
            if anchor_limit.is_dir() and not anchor_limit.is_symlink():
                suite_cases.append(
                    {
                        "id": "baseline/anchor-limit",
                        "name": "anchor-limit",
                        "suite": "baseline",
                        "path": str(anchor_limit),
                        "rel_path": anchor_limit.relative_to(root).as_posix(),
                        "expected_vulnerable": False,
                    }
                )
        else:
            suite_dir = solana_dir / suite
            if suite_dir.is_dir() and not suite_dir.is_symlink():
                for child in sorted(suite_dir.iterdir(), key=lambda p: p.name):
                    if (
                        child.name.startswith(".")
                        or child.is_symlink()
                        or not child.is_dir()
                    ):
                        continue
                    expected_vuln = _classify_case_dir_name(child.name)
                    if expected_vuln is None:
                        continue
                    suite_cases.append(
                        {
                            "id": f"{suite}/{child.name}",
                            "name": child.name,
                            "suite": suite,
                            "path": str(child),
                            "rel_path": child.relative_to(root).as_posix(),
                            "expected_vulnerable": expected_vuln,
                        }
                    )

        suite_cases.sort(key=lambda item: (item["name"], item["rel_path"]))
        discovered.extend(suite_cases)

    return discovered


def _compute_metrics(case_results: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Compute precision, recall, F1, FPR, and latency metrics over a list of case outcomes."""
    tp = sum(1 for c in case_results if c["outcome"] == "TP")
    fn = sum(1 for c in case_results if c["outcome"] == "FN")
    fp = sum(1 for c in case_results if c["outcome"] == "FP")
    tn = sum(1 for c in case_results if c["outcome"] == "TN")
    total_cases = len(case_results)

    raw_precision = (tp / (tp + fp)) if (tp + fp) > 0 else 0.0
    raw_recall = (tp / (tp + fn)) if (tp + fn) > 0 else 0.0
    raw_f1 = (
        (2.0 * raw_precision * raw_recall / (raw_precision + raw_recall))
        if (raw_precision + raw_recall) > 0.0
        else 0.0
    )
    raw_fpr = (fp / (fp + tn)) if (fp + tn) > 0 else 0.0

    total_duration_ms = round(sum(float(c["duration_ms"]) for c in case_results), 2)
    avg_duration_ms = round(total_duration_ms / total_cases, 2) if total_cases > 0 else 0.0

    return {
        "tp": tp,
        "fn": fn,
        "fp": fp,
        "tn": tn,
        "total_cases": total_cases,
        "precision": round(raw_precision, 4),
        "recall": round(raw_recall, 4),
        "f1": round(raw_f1, 4),
        "false_positive_rate": round(raw_fpr, 4),
        "total_duration_ms": total_duration_ms,
        "avg_duration_ms": avg_duration_ms,
    }


def _check_zero_sorry(verify_result: Dict[str, Any]) -> bool:
    """Confirm every theorem in a Lean 4 verification result uses only allowed standard axioms."""
    raw_results = verify_result.get("results")
    if not isinstance(raw_results, list) or not raw_results:
        return False
    for entry in raw_results:
        if not isinstance(entry, dict):
            return False
        axioms = entry.get("axioms")
        if axioms is None:
            axiom_list: List[str] = []
        elif isinstance(axioms, (list, tuple, set)):
            axiom_list = [str(a).strip() for a in axioms if str(a).strip()]
        else:
            return False
        for ax in axiom_list:
            if ax in FORBIDDEN_AXIOMS or ax not in ALLOWED_AXIOMS:
                return False
    return True


def run_benchmark_suite(
    repo_root: Path,
    *,
    suites: Optional[Sequence[str]] = None,
    verify_lean: bool = False,
    provider: Optional[str] = None,
    model: Optional[str] = None,
) -> Dict[str, Any]:
    """Run the Solana security benchmark harness (and optional live Lean 4 proof checks)."""
    selected_suites = _normalize_suites(suites)
    discovered = discover_benchmark_cases(repo_root, suites=selected_suites)

    use_llm = bool(provider or model)
    mode = "byok_llm" if use_llm else "deterministic"

    case_results: List[Dict[str, Any]] = []
    lean_cases_checked = 0
    lean_proved_or_ce = 0
    lean_verified_no_sorry = 0
    lean_counterexample_proved = 0
    lean_failed = 0
    lean_zero_sorry_all = True
    lean_total_theorems = 0
    lean_total_duration_ms = 0.0

    for case in discovered:
        t0 = time.perf_counter()
        ws = ingest_target([case["path"]])
        try:
            report, ir = run_security_audit(
                ws,
                allow_model_input=use_llm,
                provider=provider,
                model=model,
            )
            audit_duration_ms = round((time.perf_counter() - t0) * 1000.0, 2)

            lean_entry: Optional[Dict[str, Any]] = None
            if verify_lean:
                proposal = build_fv_proposal(report, ir)
                candidates = proposal.get("candidates") or []
                if candidates:
                    lt0 = time.perf_counter()
                    try:
                        approval = make_fv_approval(proposal)
                        vr = verify_proposal(proposal, approval, ws.file_hashes)
                        lean_ms = round((time.perf_counter() - lt0) * 1000.0, 2)
                        verdict = str(vr.get("verdict") or classify_verdict(vr))
                        zero_sorry = _check_zero_sorry(vr)
                        thm_count = len(vr.get("results") or [])

                        lean_cases_checked += 1
                        lean_total_theorems += thm_count
                        lean_total_duration_ms += lean_ms

                        if verdict in ("VERIFIED_NO_SORRY", "COUNTEREXAMPLE_PROVED") and zero_sorry:
                            lean_proved_or_ce += 1
                            if verdict == "VERIFIED_NO_SORRY":
                                lean_verified_no_sorry += 1
                            else:
                                lean_counterexample_proved += 1
                        else:
                            lean_failed += 1
                            if not zero_sorry:
                                lean_zero_sorry_all = False

                        lean_entry = {
                            "checked": True,
                            "verdict": verdict,
                            "theorems": thm_count,
                            "zero_sorry": zero_sorry,
                            "duration_ms": lean_ms,
                        }
                    except ValueError as exc:
                        lean_ms = round((time.perf_counter() - lt0) * 1000.0, 2)
                        if "none of the approved candidates have a synthesizable Lean 4 model" in str(exc):
                            lean_entry = {
                                "checked": False,
                                "verdict": None,
                                "theorems": 0,
                                "zero_sorry": True,
                                "duration_ms": 0.0,
                            }
                        else:
                            lean_cases_checked += 1
                            lean_failed += 1
                            lean_zero_sorry_all = False
                            lean_total_duration_ms += lean_ms
                            lean_entry = {
                                "checked": True,
                                "verdict": "FAILED",
                                "theorems": 0,
                                "zero_sorry": False,
                                "error": str(exc),
                                "duration_ms": lean_ms,
                            }
                else:
                    lean_entry = {
                        "checked": False,
                        "verdict": None,
                        "theorems": 0,
                        "zero_sorry": True,
                        "duration_ms": 0.0,
                    }
        finally:
            ws.cleanup()

        all_findings = report.get("findings") or []
        counted_findings = [
            f
            for f in all_findings
            if str(f.get("severity", "")).lower() in _COUNTED_SEVERITIES
        ]
        detected = len(counted_findings) >= 1
        expected_vuln = bool(case["expected_vulnerable"])

        if expected_vuln and detected:
            outcome = "TP"
        elif expected_vuln and not detected:
            outcome = "FN"
        elif not expected_vuln and detected:
            outcome = "FP"
        else:
            outcome = "TN"

        rule_ids = sorted({str(f.get("rule_id", "")) for f in counted_findings if f.get("rule_id")})
        by_severity = dict((report.get("summary") or {}).get("by_severity") or {})
        readiness_grade = str((report.get("readiness") or {}).get("grade") or "")

        case_results.append(
            {
                "id": case["id"],
                "name": case["name"],
                "suite": case["suite"],
                "rel_path": case["rel_path"],
                "expected_vulnerable": expected_vuln,
                "detected": detected,
                "outcome": outcome,
                "finding_count": len(counted_findings),
                "total_findings": len(all_findings),
                "rule_ids": rule_ids,
                "by_severity": by_severity,
                "readiness": readiness_grade,
                "duration_ms": audit_duration_ms,
                "lean": lean_entry,
            }
        )

    summary = _compute_metrics(case_results)
    by_suite: Dict[str, Dict[str, Any]] = {}
    for suite in selected_suites:
        suite_group = [c for c in case_results if c["suite"] == suite]
        by_suite[suite] = _compute_metrics(suite_group)

    lean_verification: Optional[Dict[str, Any]] = None
    if verify_lean:
        proof_rate = (
            round(lean_proved_or_ce / lean_cases_checked, 4)
            if lean_cases_checked > 0
            else 0.0
        )
        lean_verification = {
            "cases_checked": lean_cases_checked,
            "proved_or_counterexample": lean_proved_or_ce,
            "verified_no_sorry": lean_verified_no_sorry,
            "counterexample_proved": lean_counterexample_proved,
            "failed": lean_failed,
            "zero_sorry_all": lean_zero_sorry_all,
            "proof_rate": proof_rate,
            "total_theorems": lean_total_theorems,
            "total_duration_ms": round(lean_total_duration_ms, 2),
        }

    return {
        "format": BENCH_FORMAT,
        "mode": mode,
        "provider": provider if use_llm else None,
        "model": model if use_llm else None,
        "suites": selected_suites,
        "summary": summary,
        "by_suite": by_suite,
        "lean_verification": lean_verification,
        "cases": case_results,
    }


# ---------------------------------------------------------------------------
# XSS / Markdown-Safe Leaderboard Renderer
# ---------------------------------------------------------------------------

def _strip_md_controls(value: Any) -> str:
    """Replace Cc/Cf control, newline, and bidi characters with spaces."""
    text = "" if value is None else str(value)
    return "".join(
        " " if unicodedata.category(ch) in ("Cc", "Cf") else ch
        for ch in text
    ).strip()


def _md_prose(value: Any) -> str:
    """Escape HTML angle brackets and control chars in untrusted Markdown prose."""
    return _strip_md_controls(value).replace("<", "&lt;").replace(">", "&gt;")


def _md_cell(value: Any) -> str:
    """Sanitize text for safe inclusion in a Markdown table cell."""
    return _md_prose(value).replace("|", "\\|")


def _md_code(value: Any, *, table_cell: bool = False) -> str:
    """Wrap untrusted text in a CommonMark dynamic-backtick code span with HTML/pipe safety."""
    s = _md_prose(value)
    if table_cell:
        s = s.replace("|", "\\|")
    max_run = max((len(m.group(0)) for m in re.finditer(r"`+", s)), default=0)
    fence = "`" * (max_run + 1)
    if s and (
        s.startswith("`")
        or s.endswith("`")
        or (s.startswith(" ") and s.endswith(" ") and s.strip())
    ):
        return f"{fence} {s} {fence}"
    return f"{fence}{s}{fence}"


def _fmt_pct(value: Any) -> str:
    try:
        return f"{float(value) * 100.0:.1f}%"
    except (TypeError, ValueError):
        return "0.0%"


def _fmt_ms(value: Any) -> str:
    try:
        return f"{float(value):.2f} ms"
    except (TypeError, ValueError):
        return "0.00 ms"


def render_benchmark_markdown(bench_result: Dict[str, Any]) -> str:
    """Render an XSS/Markdown-safe leaderboard report for a `leancat.bench.v1` result."""
    if not isinstance(bench_result, dict):
        raise ValueError("bench_result must be a dictionary")

    fmt = bench_result.get("format") or BENCH_FORMAT
    mode = bench_result.get("mode") or "deterministic"
    provider = bench_result.get("provider")
    model = bench_result.get("model")
    suites = bench_result.get("suites") or []
    summary = bench_result.get("summary") or {}
    by_suite = bench_result.get("by_suite") or {}
    lean_ver = bench_result.get("lean_verification")
    cases = bench_result.get("cases") or []

    if mode == "byok_llm" and (provider or model):
        prov_label = f"{provider or 'default'}/{model or 'default'}"
        mode_desc = f"{_md_code(mode)} ({_md_code(prov_label)})"
    else:
        mode_desc = _md_code(mode)

    suites_desc = (
        ", ".join(_md_code(s) for s in suites)
        if isinstance(suites, (list, tuple)) and suites
        else _md_code("none")
    )

    lines: List[str] = [
        "# LEAN CAT — Solana Security & Lean 4 Benchmark Report",
        "",
        f"- **Format:** {_md_code(fmt)}",
        f"- **Mode:** {mode_desc}",
        f"- **Suites:** {suites_desc}",
        (
            f"- **Total Cases:** {int(summary.get('total_cases', 0) or 0)} · "
            f"**Total Latency:** {_fmt_ms(summary.get('total_duration_ms', 0.0))} "
            f"(avg {_fmt_ms(summary.get('avg_duration_ms', 0.0))}/case)"
        ),
        "",
        "## Headline Metrics",
        "",
        "| Metric | Value |",
        "| :--- | :---: |",
        f"| Total Cases | **{int(summary.get('total_cases', 0) or 0)}** |",
        f"| True Positives (TP) | **{int(summary.get('tp', 0) or 0)}** |",
        f"| False Negatives (FN) | **{int(summary.get('fn', 0) or 0)}** |",
        f"| False Positives (FP) | **{int(summary.get('fp', 0) or 0)}** |",
        f"| True Negatives (TN) | **{int(summary.get('tn', 0) or 0)}** |",
        f"| Precision | **{_fmt_pct(summary.get('precision', 0.0))}** |",
        f"| Recall | **{_fmt_pct(summary.get('recall', 0.0))}** |",
        f"| F1 Score | **{_fmt_pct(summary.get('f1', 0.0))}** |",
        f"| False Positive Rate (FPR) | **{_fmt_pct(summary.get('false_positive_rate', 0.0))}** |",
        f"| Total Latency | {_fmt_ms(summary.get('total_duration_ms', 0.0))} |",
        f"| Avg Latency / Case | {_fmt_ms(summary.get('avg_duration_ms', 0.0))} |",
        "",
    ]

    if isinstance(lean_ver, dict):
        zero_sorry_label = "**YES**" if lean_ver.get("zero_sorry_all") else "**NO**"
        lines.extend(
            [
                "## Lean 4 Verification Summary",
                "",
                "| Cases Checked | Proved / Counterexample | Proof Rate | Zero `sorryAx` All |",
                "| :---: | :---: | :---: | :---: |",
                (
                    f"| {int(lean_ver.get('cases_checked', 0) or 0)} "
                    f"| **{int(lean_ver.get('proved_or_counterexample', 0) or 0)}** "
                    f"| **{_fmt_pct(lean_ver.get('proof_rate', 0.0))}** "
                    f"| {zero_sorry_label} |"
                ),
                "",
            ]
        )

    lines.extend(
        [
            "## Per-Suite Breakdown",
            "",
            "| Suite | Cases | TP | FN | FP | TN | Precision | Recall | F1 | FPR | Avg Latency |",
            "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
        ]
    )

    if isinstance(by_suite, dict) and by_suite:
        ordered_suites = [s for s in suites if s in by_suite] + [
            s for s in by_suite if s not in suites
        ]
        for suite_name in ordered_suites:
            sm = by_suite.get(suite_name) or {}
            lines.append(
                f"| {_md_code(suite_name, table_cell=True)} "
                f"| {int(sm.get('total_cases', 0) or 0)} "
                f"| {int(sm.get('tp', 0) or 0)} "
                f"| {int(sm.get('fn', 0) or 0)} "
                f"| {int(sm.get('fp', 0) or 0)} "
                f"| {int(sm.get('tn', 0) or 0)} "
                f"| {_fmt_pct(sm.get('precision', 0.0))} "
                f"| {_fmt_pct(sm.get('recall', 0.0))} "
                f"| {_fmt_pct(sm.get('f1', 0.0))} "
                f"| {_fmt_pct(sm.get('false_positive_rate', 0.0))} "
                f"| {_fmt_ms(sm.get('avg_duration_ms', 0.0))} |"
            )
    else:
        lines.append("| (none) | 0 | 0 | 0 | 0 | 0 | 0.0% | 0.0% | 0.0% | 0.0% | 0.00 ms |")

    lines.append("")
    lines.append("## Per-Case Results")
    lines.append("")

    show_lean = isinstance(lean_ver, dict)
    if show_lean:
        lines.extend(
            [
                "| Suite | Case | Expected | Outcome | Findings | Rules | Latency | Lean 4 |",
                "| :--- | :--- | :---: | :---: | :---: | :--- | :---: | :---: |",
            ]
        )
    else:
        lines.extend(
            [
                "| Suite | Case | Expected | Outcome | Findings | Rules | Latency |",
                "| :--- | :--- | :---: | :---: | :---: | :--- | :---: |",
            ]
        )

    if isinstance(cases, list) and cases:
        for case in cases:
            if not isinstance(case, dict):
                continue
            suite_cell = _md_code(case.get("suite", ""), table_cell=True)
            name_cell = _md_code(case.get("name", ""), table_cell=True)
            expected_cell = "vulnerable" if case.get("expected_vulnerable") else "safe"
            outcome_cell = f"**{_md_cell(case.get('outcome', ''))}**"
            finding_count = int(case.get("finding_count", 0) or 0)
            raw_rules = case.get("rule_ids") or []
            if isinstance(raw_rules, (list, tuple)) and raw_rules:
                rules_cell = ", ".join(
                    _md_code(r, table_cell=True) for r in raw_rules if str(r).strip()
                ) or "-"
            else:
                rules_cell = "-"
            latency_cell = _fmt_ms(case.get("duration_ms", 0.0))

            row = (
                f"| {suite_cell} | {name_cell} | {expected_cell} | {outcome_cell} "
                f"| {finding_count} | {rules_cell} | {latency_cell} |"
            )
            if show_lean:
                lean_info = case.get("lean")
                if isinstance(lean_info, dict) and lean_info.get("checked"):
                    lean_cell = _md_code(lean_info.get("verdict") or "FAILED", table_cell=True)
                else:
                    lean_cell = "-"
                row = f"{row} {lean_cell} |"
            lines.append(row)
    else:
        empty_row = (
            "| (none) | - | - | - | 0 | - | 0.00 ms | - |"
            if show_lean
            else "| (none) | - | - | - | 0 | - | 0.00 ms |"
        )
        lines.append(empty_row)

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Symlink-Safe Report Writer
# ---------------------------------------------------------------------------

def _is_macos_system_symlink(path: Path) -> bool:
    if not path.is_symlink():
        return False
    try:
        st = os.lstat(path)
        target = os.readlink(path)
        if st.st_uid == 0 and (
            (str(path) == "/tmp" and target == "private/tmp")
            or (str(path) == "/var" and target == "private/var")
        ):
            return True
    except OSError:
        return False
    return False


def _reject_symlink_path(path: Path) -> None:
    """Reject symlink targets and unsafe symlink ancestor directories."""
    if path.is_symlink() and not _is_macos_system_symlink(path):
        raise ValueError(f"refusing to write benchmark report through symlink: {path}")
    abs_path = Path(os.path.abspath(str(path)))
    if abs_path.is_symlink() and not _is_macos_system_symlink(abs_path):
        raise ValueError(f"refusing to write benchmark report through symlink: {path}")
    for ancestor in abs_path.parents:
        if ancestor == Path(ancestor.anchor):
            break
        if ancestor.is_symlink() and not _is_macos_system_symlink(ancestor):
            raise ValueError(
                f"refusing to traverse symlink ancestor directory: {ancestor}"
            )


def _resolve_output_format(out_path: Path, fmt: Optional[str]) -> str:
    if fmt is None:
        suffix = out_path.suffix.lower()
        if suffix == ".json":
            return "json"
        if suffix in (".md", ".markdown"):
            return "md"
        raise ValueError(
            f"cannot infer benchmark report format from suffix {out_path.suffix!r}; "
            "use .json/.md or specify fmt='json'|'md'"
        )
    cleaned = str(fmt).strip().lower().lstrip(".")
    if cleaned == "json":
        return "json"
    if cleaned in ("md", "markdown"):
        return "md"
    raise ValueError(f"unsupported benchmark report format {fmt!r}; expected 'json' or 'md'")


def write_benchmark_report(
    bench_result: Dict[str, Any],
    out_path: Path,
    *,
    fmt: Optional[str] = None,
    overwrite: bool = False,
) -> Path:
    """Write a benchmark report (.json or .md) symlink-safely using O_NOFOLLOW + S_ISREG."""
    if not isinstance(bench_result, dict):
        raise ValueError("bench_result must be a dictionary")

    target = Path(out_path)
    resolved_fmt = _resolve_output_format(target, fmt)
    if resolved_fmt == "json":
        content = json.dumps(bench_result, indent=2, ensure_ascii=False) + "\n"
    else:
        content = render_benchmark_markdown(bench_result)

    _reject_symlink_path(target)
    if target.exists() and target.is_dir():
        raise ValueError(f"refusing to write benchmark report to directory: {target}")

    target.parent.mkdir(parents=True, exist_ok=True)
    _reject_symlink_path(target.parent)
    _reject_symlink_path(target)

    flags = os.O_WRONLY | os.O_CREAT | (0 if overwrite else os.O_EXCL)
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK

    try:
        fd = os.open(target, flags, 0o644)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to write benchmark report through symlink: {target}") from exc
        if exc.errno == errno.ENXIO:
            raise ValueError(f"refusing to write benchmark report to non-regular file: {target}") from exc
        raise

    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"refusing to write benchmark report to non-regular file: {target}")
        if overwrite:
            os.ftruncate(fd, 0)
    except Exception:
        os.close(fd)
        raise

    with os.fdopen(fd, "w", encoding="utf-8") as handle:
        handle.write(content)
    return target
