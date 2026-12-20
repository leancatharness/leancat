"""GitHub Actions / CI Gate Mode, PR comment renderer, and workflow generator for LEAN CAT."""
from __future__ import annotations

import errno
import json
import os
import re
import stat
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat.audit import run_security_audit
from leancat.common import read_json, write_json
from leancat.html_report import render_html_report, resolve_framework_label, resolve_readiness
from leancat.ingest import ingest_target
from leancat.propose import build_fv_proposal
from leancat.reports import (
    _md_cell,
    _md_code,
    _md_prose,
    render_markdown_report,
    render_sarif_report,
)
from leancat.verdict import (
    VERDICT_FORMAT,
    classify_verdict,
    render_verdict_axioms,
    write_verdict_axioms,
)
from leancat.verify import verify_proposal

SEVERITY_RANK: Dict[str, int] = {
    "critical": 4,
    "high": 3,
    "medium": 2,
    "low": 1,
    "info": 0,
}

FAIL_ON_CHOICES: Tuple[str, ...] = ("critical", "high", "medium", "low", "never")

_SAFE_WORKFLOW_PATH_RE = re.compile(r"^[A-Za-z0-9._/@:+-]+$")


def _normalize_fail_on(fail_on: str) -> str:
    value = str(fail_on or "").strip().lower()
    if value not in FAIL_ON_CHOICES:
        raise ValueError(
            f"invalid --fail-on threshold {fail_on!r}; choose from: {', '.join(FAIL_ON_CHOICES)}"
        )
    return value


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
    """Reject symlink target or unsafe symlink ancestor directories."""
    if path.is_symlink():
        raise ValueError(f"refusing to write through symlink: {path}")
    abs_path = Path(os.path.abspath(str(path)))
    if abs_path.is_symlink() and not _is_macos_system_symlink(abs_path):
        raise ValueError(f"refusing to write through symlink: {path}")
    for ancestor in abs_path.parents:
        if ancestor == Path(ancestor.anchor):
            break
        if ancestor.is_symlink() and not _is_macos_system_symlink(ancestor):
            raise ValueError(f"refusing to traverse symlink directory: {ancestor}")


def _write_text_nosymlink(out_path: Path, content: str, *, overwrite: bool = True) -> None:
    """Safely write UTF-8 text to a regular file, rejecting symlink targets and ancestors."""
    _reject_symlink_path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    _reject_symlink_path(out_path.parent)
    flags = os.O_WRONLY | os.O_CREAT | (0 if overwrite else os.O_EXCL)
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(out_path, flags, 0o644)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to write through symlink: {out_path}") from exc
        raise
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"refusing to write to non-regular file: {out_path}")
        if overwrite:
            os.ftruncate(fd, 0)
    except Exception:
        os.close(fd)
        raise
    with os.fdopen(fd, "w", encoding="utf-8") as handle:
        handle.write(content)


def _has_rootbit_sources(audit_report: Dict[str, Any]) -> bool:
    langs = [str(x).lower() for x in ((audit_report.get("target") or {}).get("languages") or [])]
    if "rootbit" in langs:
        return True
    rb_sum = audit_report.get("rootbit")
    return isinstance(rb_sum, dict) and int(
        rb_sum.get("files", rb_sum.get("rootbit_file_count", 0)) or 0
    ) > 0


def _has_rattle_sources(audit_report: Dict[str, Any]) -> bool:
    langs = [str(x).lower() for x in ((audit_report.get("target") or {}).get("languages") or [])]
    if "rattle" in langs:
        return True
    rat_sum = audit_report.get("rattle")
    if not isinstance(rat_sum, dict):
        return False
    files_val = rat_sum.get("files", rat_sum.get("rattle_file_count", 0))
    return (len(files_val) if isinstance(files_val, (list, tuple, set, dict)) else int(files_val or 0)) > 0


def _pr_framework_label(audit_report: Dict[str, Any]) -> str:
    label = resolve_framework_label(audit_report)
    lean_sum = audit_report.get("lean_summary") or {}
    has_lean = int(lean_sum.get("lean_file_count", 0) or 0) > 0
    has_rootbit = _has_rootbit_sources(audit_report)
    has_rattle = _has_rattle_sources(audit_report)
    langs = [str(x).lower() for x in ((audit_report.get("target") or {}).get("languages") or [])]
    parts: List[str] = []
    if label:
        parts.append(label)
    elif "rust" in langs or (not has_lean and not has_rootbit and not has_rattle):
        parts.append("Rust" if (has_lean or has_rootbit or has_rattle) else "Solana Rust")
    if has_rootbit and not any("rootbit" in p.lower() for p in parts):
        parts.append("Rootbit")
    if has_rattle and not any("rattle" in p.lower() for p in parts):
        parts.append("Rattle")
    if has_lean and not any("lean" in p.lower() for p in parts):
        parts.append("Lean 4")
    return " + ".join(parts) if parts else "Solana Rust"


def should_fail_ci(
    audit_report: Dict[str, Any],
    fail_on: str = "high",
) -> Tuple[bool, List[Dict[str, Any]]]:
    """Evaluate audit findings against a CI severity threshold.

    Returns (triggered, blocking_findings).
    """
    normalized = _normalize_fail_on(fail_on)
    if normalized == "never":
        return False, []
    threshold = SEVERITY_RANK[normalized]
    findings = audit_report.get("findings") or []
    blocking: List[Dict[str, Any]] = []
    for finding in findings:
        if not isinstance(finding, dict):
            continue
        sev = str(finding.get("severity", "info")).strip().lower()
        if SEVERITY_RANK.get(sev, 0) >= threshold:
            blocking.append(finding)
    blocking.sort(
        key=lambda f: (
            -SEVERITY_RANK.get(str(f.get("severity", "info")).strip().lower(), 0),
            str(f.get("id", "")),
            str(f.get("rule_id", "")),
        )
    )
    return bool(blocking), blocking


def render_pr_comment(
    audit_report: Dict[str, Any],
    fv_proposal: Dict[str, Any],
    verify_result: Optional[Dict[str, Any]] = None,
    *,
    fail_on: str = "high",
    failed: bool = False,
    verify_error: Optional[str] = None,
) -> str:
    """Render a clean, XSS/HTML-neutralized GitHub Pull Request comment in Markdown."""
    normalized_fail_on = _normalize_fail_on(fail_on)
    target = audit_report.get("target") or {}
    summary = audit_report.get("summary") or {}
    by_sev = summary.get("by_severity") or {}
    readiness = resolve_readiness(audit_report)
    framework = _pr_framework_label(audit_report)

    badge = "❌ FAILED" if failed else "✅ PASSED"
    target_name = str(target.get("name", "unknown"))
    digest_short = str(audit_report.get("audit_sha256", ""))[:12]

    lines: List[str] = [
        f"## LEAN CAT CI Gate — {badge}",
        "",
        f"- **Target:** {_md_code(target_name)} · **Framework:** {_md_code(framework)}",
        f"- **Gate Policy:** `--fail-on {normalized_fail_on}` · **Audit Digest:** {_md_code(digest_short or 'n/a')}",
        f"- **Readiness:** {_md_code(readiness['grade'])} (**Risk Score:** `{readiness['risk_score']}/100`)",
    ]

    wg = audit_report.get("workspace_graph")
    if isinstance(wg, dict):
        wg_edges = wg.get("cross_file_edges") or []
        wg_prop = int(wg.get("helper_checks_propagated", 0) or 0)
        if wg_edges or wg_prop > 0:
            wg_files = int(wg.get("files_indexed", 0) or 0)
            wg_shared = wg.get("shared_state_accounts") or []
            wg_pdas = wg.get("pda_namespaces") or []
            lines.append(
                f"- **Cross-File Graph:** **{wg_files}** file(s) · **{len(wg_edges)}** cross-file edge(s) · "
                f"**{len(wg_shared)}** shared state(s) · **{len(wg_pdas)}** PDA namespace(s) · "
                f"**{wg_prop}** helper guard(s) propagated"
            )

    rat_sum = audit_report.get("rattle")
    if isinstance(rat_sum, dict):
        rf_val = rat_sum.get("files", rat_sum.get("rattle_file_count", 0))
        rf_cnt = len(rf_val) if isinstance(rf_val, (list, tuple, set, dict)) else int(rf_val or 0)
        if rf_cnt > 0:
            rfn_val = rat_sum.get("functions", rat_sum.get("function_count", 0))
            rfn_cnt = len(rfn_val) if isinstance(rfn_val, (list, tuple, set, dict)) else int(rfn_val or 0)
            rc_val = rat_sum.get("contracts", rat_sum.get("contract_count", 0))
            rc_cnt = len(rc_val) if isinstance(rc_val, (list, tuple, set, dict)) else int(rc_val or 0)
            rr_val = rat_sum.get("receipts", rat_sum.get("receipt_count", 0))
            rr_cnt = len(rr_val) if isinstance(rr_val, (list, tuple, set, dict)) else int(rr_val or 0)
            lines.append(
                f"- **Rattle (`.rt`):** **{rf_cnt}** file(s) · "
                f"**{rfn_cnt}** function(s) · "
                f"**{rc_cnt}** contract(s) · "
                f"**{rr_cnt}** receipt(s)"
            )

    lines.extend([
        "",
        "### Severity Summary",
        "",
        "| Critical | High | Medium | Low | Info | Total |",
        "| :---: | :---: | :---: | :---: | :---: | :---: |",
        f"| {int(by_sev.get('critical', 0) or 0)} "
        f"| {int(by_sev.get('high', 0) or 0)} "
        f"| {int(by_sev.get('medium', 0) or 0)} "
        f"| {int(by_sev.get('low', 0) or 0)} "
        f"| {int(by_sev.get('info', 0) or 0)} "
        f"| **{int(summary.get('total_findings', 0) or 0)}** |",
        "",
    ])

    _, blocking = should_fail_ci(audit_report, fail_on=normalized_fail_on)
    lines.append(f"### Blocking Findings (`--fail-on {normalized_fail_on}`)")
    lines.append("")
    if blocking:
        lines.extend([
            "| ID | Severity | Rule | Location | Fix Summary |",
            "| :--- | :---: | :--- | :--- | :--- |",
        ])
        max_rows = 10
        for f in blocking[:max_rows]:
            ev = (f.get("evidence") or [{}])[0]
            if isinstance(ev, dict) and ev.get("file"):
                loc = f"{ev.get('file')}:{ev.get('line', 1)}"
            else:
                loc = "-"
            fix_raw = str(f.get("recommendation") or f.get("title") or "")
            if len(fix_raw) > 140:
                fix_raw = fix_raw[:137].rstrip() + "..."
            lines.append(
                f"| {_md_code(f.get('id', ''), table_cell=True)} "
                f"| **{_md_cell(str(f.get('severity', '')).upper())}** "
                f"| {_md_code(f.get('rule_id', ''), table_cell=True)} "
                f"| {_md_code(loc, table_cell=True)} "
                f"| {_md_cell(fix_raw)} |"
            )
        if len(blocking) > max_rows:
            lines.append("")
            lines.append(f"_… and {len(blocking) - max_rows} additional blocking finding(s)._")
        lines.append("")
    else:
        lines.append(
            f"No findings meet or exceed the `--fail-on {normalized_fail_on}` threshold."
        )
        lines.append("")

    langs = [str(x).lower() for x in (target.get("languages") or [])]
    has_rootbit = _has_rootbit_sources(audit_report)
    has_rattle = _has_rattle_sources(audit_report)
    is_non_rust_dsl = (has_rootbit or has_rattle) and ("rust" not in langs)

    # Aeneas Rust-to-Lean Readiness (omit on pure-Rootbit / pure-Rattle targets with no Rust functions)
    aeneas = audit_report.get("aeneas_readiness")
    has_aeneas_fns = isinstance(aeneas, dict) and int(aeneas.get("total_functions", 0) or 0) > 0
    if not is_non_rust_dsl or has_aeneas_fns:
        lines.append("### Aeneas Rust-to-Lean 4 Readiness")
        lines.append("")
        if has_aeneas_fns:
            ready_cnt = int(aeneas.get("ready_count", 0) or 0)
            refac_cnt = int(aeneas.get("refactorable_count", 0) or 0)
            incomp_cnt = int(aeneas.get("incompatible_count", 0) or 0)
            total_fns = int(aeneas.get("total_functions", 0) or 0)
            lines.append(
                f"- **{ready_cnt}** ready · **{refac_cnt}** refactorable · "
                f"**{incomp_cnt}** incompatible ({total_fns} Rust function(s) analyzed)"
            )
            ready_fns = [fn for fn in (aeneas.get("ready_functions") or []) if isinstance(fn, dict)]
            if ready_fns:
                names = ", ".join(_md_code(fn.get("name", "")) for fn in ready_fns[:6])
                lines.append(f"- **Ready functions:** {names}")
        else:
            lines.append("- **0** ready · **0** refactorable (no Rust functions analyzed)")
        lines.append("")

    # Lean 4 Verification Status
    lines.append("### Lean 4 Verification Status")
    lines.append("")
    if verify_result is not None:
        results = [r for r in (verify_result.get("results") or []) if isinstance(r, dict)]
        total_thms = len(results)
        proved_thms = sum(1 for r in results if str(r.get("status", "")).lower() == "proved")
        has_sorry = any("sorryAx" in (r.get("axioms") or []) for r in results)
        sorry_note = "contains `sorryAx`" if has_sorry else "zero `sorryAx`"
        toolchain = str(verify_result.get("lean_toolchain") or "lean4")
        impl_link = str(verify_result.get("implementation_link") or "abstract_model")
        verdict = str(verify_result.get("verdict") or classify_verdict(verify_result))
        lines.append(
            f"- **Verified Theorems:** **{proved_thms}/{total_thms}** proved ({sorry_note}) · "
            f"Toolchain: {_md_code(toolchain)} · Link: {_md_code(impl_link)}"
        )
        lines.append(
            f"- **Verdict Receipt:** {_md_code(verdict)} ({_md_code(VERDICT_FORMAT)})"
        )
        if verify_error:
            lines.append(f"- **Verification Gate Issue:** {_md_prose(verify_error)}")
    elif verify_error:
        lines.append(f"- **Verification Gate Failed:** {_md_prose(verify_error)}")
    else:
        cands = fv_proposal.get("candidates") or []
        triage = fv_proposal.get("triage") or {}
        patch_only = int(triage.get("patch_only_count", 0) or 0)
        present_ci = [
            lbl
            for key, lbl in (("rust", "Rust"), ("rootbit", "Rootbit"), ("rattle", "Rattle"))
            if key in langs
        ]
        if len(present_ci) == 1:
            patch_lbl = f"{present_ci[0]}-only"
        elif len(present_ci) > 1:
            patch_lbl = "source-only"
        else:
            patch_lbl = "Rust-only"
        lines.append(
            f"- **Proposed Lean 4 Targets:** **{len(cands)}** candidate(s) "
            f"({patch_only} finding(s) triaged as {patch_lbl} patches). "
            "Approve & pass `--proposal` + `--approval` to enforce Lean 4 proofs in CI."
        )
    lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def generate_github_workflow(
    *,
    target: str = ".",
    fail_on: str = "high",
    sarif_path: str = ".leancat-ci/report.sarif",
) -> str:
    """Generate a minimal-permission GitHub Actions workflow YAML for LEAN CAT CI Gate."""
    normalized_fail_on = _normalize_fail_on(fail_on)
    clean_target = str(target or ".").strip()
    clean_sarif = str(sarif_path or ".leancat-ci/report.sarif").strip()

    if not clean_target or not _SAFE_WORKFLOW_PATH_RE.fullmatch(clean_target):
        raise ValueError(
            f"invalid workflow target path {target!r}; use a safe relative path without whitespace or shell metacharacters"
        )
    if not clean_sarif or not _SAFE_WORKFLOW_PATH_RE.fullmatch(clean_sarif):
        raise ValueError(
            f"invalid workflow sarif_path {sarif_path!r}; use a safe relative path without whitespace or quotes"
        )

    q_target = json.dumps(clean_target)
    q_fail_on = json.dumps(normalized_fail_on)
    q_sarif = json.dumps(clean_sarif)

    return f"""name: LEAN CAT Security & Lean 4 Audit

on:
  push:
    branches: [main, master]
  pull_request:

permissions:
  contents: read
  security-events: write
  pull-requests: write

jobs:
  leancat-audit:
    name: LEAN CAT Audit Gate
    runs-on: ubuntu-latest
    steps:
      - name: Checkout repository
        uses: actions/checkout@v4

      - name: Set up Python
        uses: actions/setup-python@v5
        with:
          python-version: "3.11"

      - name: Install LEAN CAT
        run: python3 -I -m pip install --upgrade "git+https://github.com/leancatharness/leancat.git"

      - name: Run LEAN CAT CI Gate
        id: audit
        env:
          LEANCAT_TARGET: {q_target}
          LEANCAT_FAIL_ON: {q_fail_on}
          LEANCAT_SARIF_PATH: {q_sarif}
        run: |
          set -euo pipefail
          if [ -L .leancat-ci ]; then
            echo "::error::Refusing to use symlinked .leancat-ci directory." >&2
            printf 'exit_code=2\\nci-exit-code=2\\nsarif_ready=false\\n' >> "$GITHUB_OUTPUT"
            exit 2
          fi
          mkdir -p -- .leancat-ci
          set +e
          leancat ci \\
            --fail-on "$LEANCAT_FAIL_ON" \\
            --out-dir .leancat-ci \\
            --sarif "$LEANCAT_SARIF_PATH" \\
            --pr-comment .leancat-ci/pr-comment.md \\
            -- "$LEANCAT_TARGET"
          rc=$?
          set -e
          printf 'exit_code=%s\\n' "$rc" >> "$GITHUB_OUTPUT"
          printf 'ci-exit-code=%s\\n' "$rc" >> "$GITHUB_OUTPUT"
          if [ "$rc" -ne 2 ] && [ ! -L .leancat-ci ] && [ ! -L .leancat-ci/report.sarif ] && [ ! -L "$LEANCAT_SARIF_PATH" ] && [ -f "$LEANCAT_SARIF_PATH" ]; then
            printf 'sarif_ready=true\\n' >> "$GITHUB_OUTPUT"
          else
            printf 'sarif_ready=false\\n' >> "$GITHUB_OUTPUT"
          fi
          if [ "$rc" -eq 2 ]; then
            echo "::error::LEAN CAT CI exited with configuration or I/O error (code 2)." >&2
            exit 2
          fi

      - name: Upload SARIF to GitHub Code Scanning
        if: always() && steps.audit.outputs.exit_code != '2' && steps.audit.outputs.sarif_ready == 'true' && hashFiles('{clean_sarif}') != ''
        uses: github/codeql-action/upload-sarif@v3
        with:
          sarif_file: {q_sarif}

      - name: Post or Update PR Comment
        if: always() && github.event_name == 'pull_request' && steps.audit.outputs.exit_code != '2' && steps.audit.outputs.exit_code != '' && hashFiles('.leancat-ci/pr-comment.md') != ''
        env:
          LEANCAT_EXIT_CODE: ${{{{ steps.audit.outputs.exit_code }}}}
        uses: actions/github-script@v7
        with:
          script: |
            const fs = require('fs');
            if (process.env.LEANCAT_EXIT_CODE === '2' || !process.env.LEANCAT_EXIT_CODE) {{
              core.info('Skipping PR comment because LEAN CAT CI exited with error code 2.');
              return;
            }}
            if (fs.lstatSync('.leancat-ci').isSymbolicLink()) {{
              core.setFailed('Refusing to read PR comment from symlinked .leancat-ci directory.');
              return;
            }}
            const p = '.leancat-ci/pr-comment.md';
            const st = fs.lstatSync(p);
            if (st.isSymbolicLink() || !st.isFile()) {{
              core.setFailed('Refusing to read non-regular or symlinked PR comment file: ' + p);
              return;
            }}
            const body = fs.readFileSync(p, 'utf8');
            const marker = '## LEAN CAT CI Gate';
            const {{ data: comments }} = await github.rest.issues.listComments({{
              owner: context.repo.owner,
              repo: context.repo.repo,
              issue_number: context.issue.number,
            }});
            const existing = comments.find(
              (c) => c.user && c.user.type === 'Bot' && c.body && c.body.includes(marker)
            );
            if (existing) {{
              await github.rest.issues.updateComment({{
                owner: context.repo.owner,
                repo: context.repo.repo,
                comment_id: existing.id,
                body,
              }});
            }} else {{
              await github.rest.issues.createComment({{
                owner: context.repo.owner,
                repo: context.repo.repo,
                issue_number: context.issue.number,
                body,
              }});
            }}

      - name: Enforce LEAN CAT CI Gate Verdict
        if: steps.audit.outputs.exit_code != '0'
        env:
          LEANCAT_EXIT_CODE: ${{{{ steps.audit.outputs.exit_code }}}}
        run: |
          code="${{LEANCAT_EXIT_CODE:-1}}"
          echo "::error::LEAN CAT CI gate failed with exit code ${{code}}." >&2
          exit "${{code}}"
"""


def write_github_workflow(
    out_path: Path,
    *,
    target: str = ".",
    fail_on: str = "high",
    sarif_path: str = ".leancat-ci/report.sarif",
    overwrite: bool = True,
) -> Path:
    """Generate and safely write a GitHub Actions workflow file, rejecting symlink destinations."""
    content = generate_github_workflow(target=target, fail_on=fail_on, sarif_path=sarif_path)
    _write_text_nosymlink(out_path, content, overwrite=overwrite)
    return out_path


def run_ci_gate(
    targets: Sequence[str],
    *,
    fail_on: str = "high",
    out_dir: Optional[Path] = None,
    sarif_out: Optional[Path] = None,
    pr_comment_out: Optional[Path] = None,
    approval_path: Optional[Path] = None,
    proposal_path: Optional[Path] = None,
    ref: Optional[str] = None,
    spec_paths: Sequence[str] = (),
    source_paths: Sequence[str] = (),
    include_tests: bool = False,
    allow_model_input: bool = False,
    provider: Optional[str] = None,
    model: Optional[str] = None,
    skeptic_provider: Optional[str] = None,
    skeptic_model: Optional[str] = None,
    agentic: bool = False,
) -> Tuple[int, Dict[str, Any]]:
    """Run the full LEAN CAT CI gate pipeline and return (exit_code, summary_dict).

    Exit codes:
      0 — CI gate passed
      1 — CI gate failed (severity threshold triggered, or Lean 4 verification / SHA-256 drift failed)
    """
    normalized_fail_on = _normalize_fail_on(fail_on)
    if (approval_path is None) != (proposal_path is None):
        raise ValueError("both --approval and --proposal must be supplied together")

    ws = ingest_target(
        targets,
        ref=ref,
        spec_paths=spec_paths,
        source_paths=source_paths,
        include_tests=include_tests,
    )
    try:
        audit_report, ir = run_security_audit(
            ws,
            allow_model_input=allow_model_input,
            provider=provider,
            model=model,
            skeptic_provider=skeptic_provider,
            skeptic_model=skeptic_model,
            agentic=agentic,
        )
        fv_proposal = build_fv_proposal(audit_report, ir)
        sev_failed, blocking_findings = should_fail_ci(audit_report, fail_on=normalized_fail_on)

        verify_result: Optional[Dict[str, Any]] = None
        saved_proposal: Optional[Dict[str, Any]] = None
        verify_failed = False
        verify_error: Optional[str] = None
        if approval_path is not None and proposal_path is not None:
            saved_proposal = read_json(Path(proposal_path))
            saved_approval = read_json(Path(approval_path))
            try:
                verify_result = verify_proposal(
                    saved_proposal,
                    saved_approval,
                    dict(sorted(ws.file_hashes.items())),
                )
            except ValueError as exc:
                verify_failed = True
                verify_error = str(exc)
            else:
                results = verify_result.get("results") or []
                unproved = [
                    r for r in results
                    if str(r.get("status", "")).lower() != "proved"
                    or "sorryAx" in (r.get("axioms") or [])
                ]
                if unproved:
                    verify_failed = True
                    verify_error = (
                        f"{len(unproved)} of {len(results)} Lean 4 theorem(s) were not cleanly proved."
                    )

        failed = sev_failed or verify_failed
        pr_comment = render_pr_comment(
            audit_report,
            fv_proposal,
            verify_result,
            fail_on=normalized_fail_on,
            failed=failed,
            verify_error=verify_error,
        )
        sarif_doc = render_sarif_report(audit_report)

        artifacts: Dict[str, str] = {}
        if out_dir is not None:
            out_path = Path(out_dir)
            _reject_symlink_path(out_path)
            out_path.mkdir(parents=True, exist_ok=True)
            _reject_symlink_path(out_path)

            audit_file = out_path / "audit.json"
            proposal_file = out_path / "proposal.json"
            md_file = out_path / "REPORT.md"
            html_file = out_path / "report.html"
            sarif_file = out_path / "report.sarif"
            pr_file = out_path / "pr-comment.md"

            write_json(audit_report, audit_file, overwrite=True)
            write_json(fv_proposal, proposal_file, overwrite=True)
            _write_text_nosymlink(
                md_file,
                render_markdown_report(audit_report, fv_proposal, verify_result),
                overwrite=True,
            )
            _write_text_nosymlink(
                html_file,
                render_html_report(audit_report, fv_proposal, verify_result),
                overwrite=True,
            )
            write_json(sarif_doc, sarif_file, overwrite=True)
            _write_text_nosymlink(pr_file, pr_comment, overwrite=True)

            artifacts.update({
                "audit_json": str(audit_file),
                "proposal_json": str(proposal_file),
                "markdown_report": str(md_file),
                "html_report": str(html_file),
                "sarif_report": str(sarif_file),
                "pr_comment": str(pr_file),
            })
            if verify_result is not None:
                verify_file = out_path / "verify.json"
                write_json(verify_result, verify_file, overwrite=True)
                artifacts["verify_json"] = str(verify_file)
                verdict_file = out_path / "leancat.verdict.axioms"
                verdict_content = render_verdict_axioms(
                    verify_result,
                    audit_report=audit_report,
                    proposal=saved_proposal or fv_proposal,
                )
                write_verdict_axioms(verdict_content, verdict_file, overwrite=True)
                artifacts["verdict_axioms"] = str(verdict_file)

        if sarif_out is not None:
            sarif_target = Path(sarif_out)
            _reject_symlink_path(sarif_target)
            write_json(sarif_doc, sarif_target, overwrite=True)
            artifacts["sarif_out"] = str(sarif_target)

        if pr_comment_out is not None:
            pr_target = Path(pr_comment_out)
            _reject_symlink_path(pr_target)
            _write_text_nosymlink(pr_target, pr_comment, overwrite=True)
            artifacts["pr_comment_out"] = str(pr_target)

        exit_code = 1 if failed else 0
        summary_dict: Dict[str, Any] = {
            "format": "leancat.ci.v1",
            "passed": not failed,
            "exit_code": exit_code,
            "fail_on": normalized_fail_on,
            "target": audit_report.get("target"),
            "readiness": resolve_readiness(audit_report),
            "summary": audit_report.get("summary"),
            "blocking_count": len(blocking_findings),
            "blocking_findings": [
                {
                    "id": f.get("id"),
                    "severity": f.get("severity"),
                    "rule_id": f.get("rule_id"),
                    "title": f.get("title"),
                }
                for f in blocking_findings
            ],
            "verify_failed": verify_failed,
            "verify_error": verify_error,
            "audit_sha256": audit_report.get("audit_sha256"),
            "proposal_sha256": fv_proposal.get("proposal_sha256"),
            "aeneas_readiness": audit_report.get("aeneas_readiness"),
            "verification": verify_result,
            "artifacts": artifacts,
        }
        return exit_code, summary_dict
    finally:
        ws.cleanup()
