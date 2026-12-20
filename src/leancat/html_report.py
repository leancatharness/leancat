"""Self-contained single-file HTML5 audit & formal verification dossier renderer."""
from __future__ import annotations

import html
import re
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat import __version__
from leancat.verdict import classify_verdict

SEVERITY_ORDER: Tuple[str, ...] = ("critical", "high", "medium", "low", "info")

STANDARD_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

READINESS_META: Dict[str, Tuple[str, str]] = {
    "BLOCK_MAINNET": ("block", "BLOCK MAINNET"),
    "NEEDS_REMEDIATION": ("remediate", "NEEDS REMEDIATION"),
    "CONDITIONAL_PASS": ("conditional", "CONDITIONAL PASS"),
    "PASS_STATIC_GATE": ("pass", "PASS STATIC GATE"),
}

FRAMEWORK_LABELS: Dict[str, str] = {
    "anchor": "Anchor",
    "native_solana": "Native Solana",
    "pinocchio": "Pinocchio",
    "mixed": "Mixed Solana",
    "lean4": "Lean 4",
    "rootbit": "Rootbit",
    "rattle": "Rattle",
    "rust": "Rust",
}


def resolve_framework_label(audit_report: Dict[str, Any]) -> Optional[str]:
    """Return a display label for the detected Solana/Lean framework when present."""
    target = audit_report.get("target") or {}
    prog_sum = audit_report.get("program_summary") or {}
    native_sum = audit_report.get("native_summary") or {}
    raw = (
        target.get("framework")
        or prog_sum.get("framework")
        or native_sum.get("framework")
    )
    if isinstance(raw, str) and raw.strip():
        key = raw.strip().lower()
        if key == "mixed":
            if native_sum.get("uses_pinocchio"):
                return "Pinocchio / Native Solana"
            return "Anchor / Native Solana"
        if key in FRAMEWORK_LABELS:
            return FRAMEWORK_LABELS[key]
        return raw.strip()
    return None


_HTML_ANSI_RE = re.compile(
    r"\x1b(?:\][^\x07\x1b]*(?:\x07|\x1b\\)|\[[0-9;?]*[ -/]*[@-~])"
)
_HTML_CONTROL_AND_BIDI_RE = re.compile(
    r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u200e\u200f\u202a-\u202e\u2066-\u2069]"
)


def _e(value: Any) -> str:
    """Strip ANSI, control, and bidi characters, then escape untrusted text for safe HTML insertion."""
    if value is None:
        return ""
    text = _HTML_ANSI_RE.sub("", str(value))
    text = _HTML_CONTROL_AND_BIDI_RE.sub("", text)
    return html.escape(text, quote=True)


def _resolve_patch_lang_labels(languages: Sequence[Any]) -> Tuple[str, str]:
    """Return (language_name, short_only_label) for patch-only triage copy."""
    langs = {str(x).lower() for x in (languages or []) if str(x).strip()}
    present = [
        lbl
        for key, lbl in (("rust", "Rust"), ("rootbit", "Rootbit"), ("rattle", "Rattle"))
        if key in langs
    ]
    if len(present) == 1:
        return present[0], f"{present[0]}-only"
    if len(present) > 1:
        return " / ".join(present), "patch-only"
    return "Rust", "Rust-only"


def _anchor_id(prefix: str, raw: Any) -> str:
    slug = re.sub(r"[^A-Za-z0-9_-]+", "-", str(raw or "")).strip("-") or "item"
    return f"{prefix}-{slug}"


def resolve_readiness(audit_report: Dict[str, Any]) -> Dict[str, Any]:
    """Return canonical readiness dict {grade, risk_score, rationale} with safe fallback."""
    direct = audit_report.get("readiness")
    if isinstance(direct, dict) and direct.get("grade"):
        return {
            "grade": str(direct.get("grade", "CONDITIONAL_PASS")),
            "risk_score": _clamp_score(direct.get("risk_score", 0)),
            "rationale": str(direct.get("rationale", "")),
        }

    surface = audit_report.get("attack_surface")
    if isinstance(surface, dict) and isinstance(surface.get("readiness"), dict) and surface["readiness"].get("grade"):
        rd = surface["readiness"]
        return {
            "grade": str(rd.get("grade", "CONDITIONAL_PASS")),
            "risk_score": _clamp_score(rd.get("risk_score", 0)),
            "rationale": str(rd.get("rationale", "")),
        }

    by_sev = (audit_report.get("summary") or {}).get("by_severity") or {}
    crit = int(by_sev.get("critical", 0) or 0)
    high = int(by_sev.get("high", 0) or 0)
    med = int(by_sev.get("medium", 0) or 0)
    low = int(by_sev.get("low", 0) or 0)
    info = int(by_sev.get("info", 0) or 0)

    score = _clamp_score(crit * 35 + high * 20 + med * 8 + low * 3 + info)
    if crit > 0 or high >= 2:
        grade = "BLOCK_MAINNET"
        rationale = f"{crit} critical and {high} high severity finding(s) block mainnet deployment."
    elif high > 0 or med >= 3:
        grade = "NEEDS_REMEDIATION"
        rationale = f"{high} high and {med} medium severity finding(s) require remediation before launch."
    elif med > 0 or low > 0:
        grade = "CONDITIONAL_PASS"
        rationale = f"{med} medium and {low} low severity finding(s) warrant review prior to deployment."
    else:
        grade = "PASS_STATIC_GATE"
        rationale = "Zero deterministic findings flagged by the active static rule set."
    return {"grade": grade, "risk_score": score, "rationale": rationale}


def _clamp_score(val: Any) -> int:
    try:
        num = int(round(float(val)))
    except (TypeError, ValueError):
        num = 0
    return max(0, min(100, num))


def _sev_class(severity: Any) -> str:
    s = str(severity or "info").lower()
    return s if s in SEVERITY_ORDER else "info"


def _render_chips(items: Sequence[Any], empty_label: str = "none", warn_if_empty: bool = False) -> str:
    vals = [str(x) for x in (items or []) if str(x).strip()]
    if not vals:
        cls = "chip chip-warn" if warn_if_empty else "chip chip-muted"
        return f'<span class="{cls}">{_e(empty_label)}</span>'
    return " ".join(f'<span class="chip">{_e(v)}</span>' for v in vals)


def _render_finding_links(finding_ids: Sequence[Any]) -> str:
    vals = [str(x) for x in (finding_ids or []) if str(x).strip()]
    if not vals:
        return '<span class="chip chip-muted">clean</span>'
    parts = []
    for fid in vals:
        aid = _anchor_id("finding", fid)
        parts.append(f'<a class="chip chip-link" href="#{_e(aid)}">{_e(fid)}</a>')
    return " ".join(parts)


def _render_attack_surface_section(surface: Dict[str, Any]) -> str:
    priv = surface.get("privilege_summary") or {}
    instructions = surface.get("instructions") or []
    state_mutations = surface.get("state_mutations") or []

    total_ix = int(priv.get("total_instructions", len(instructions)) or 0)
    unsigned_mut = int(priv.get("unsigned_mutators", 0) or 0)
    cpi_ix = int(priv.get("cpi_instructions", 0) or 0)
    pure_math = int(priv.get("pure_math_helpers", 0) or 0)

    unsigned_cls = "kpi-alert" if unsigned_mut > 0 else ""

    rows_html: List[str] = []
    for ix in instructions:
        if not isinstance(ix, dict):
            continue
        name = ix.get("name", "unknown")
        file_loc = ix.get("file", "")
        line_no = ix.get("line", "")
        loc_text = f"{file_loc}:{line_no}" if file_loc else ""
        signers = ix.get("signers") or []
        muts = ix.get("mut_accounts") or []
        cpis = ix.get("cpis") or []
        fids = ix.get("finding_ids") or []
        risk = _sev_class(ix.get("risk", "low"))

        warn_no_signer = bool(muts) and not bool(signers)
        rows_html.append(
            "<tr>"
            f'<td><div class="mono strong">{_e(name)}</div>'
            + (f'<div class="sub-loc mono">{_e(loc_text)}</div>' if loc_text else "")
            + "</td>"
            f'<td>{_render_chips(signers, "NONE", warn_if_empty=warn_no_signer)}</td>'
            f'<td>{_render_chips(muts, "read-only")}</td>'
            f'<td>{_render_chips(cpis, "none")}</td>'
            f'<td>{_render_finding_links(fids)}</td>'
            f'<td><span class="sev-badge sev-{risk}">{_e(risk.upper())}</span></td>'
            "</tr>"
        )

    if rows_html:
        ix_table = (
            '<div class="table-wrap">'
            '<table class="data-table">'
            "<thead><tr>"
            "<th>Instruction</th>"
            "<th>Signers</th>"
            "<th>Mutable Accounts</th>"
            "<th>CPIs</th>"
            "<th>Linked Findings</th>"
            "<th>Risk</th>"
            "</tr></thead>"
            f'<tbody>{"".join(rows_html)}</tbody>'
            "</table></div>"
        )
    else:
        ix_table = '<div class="empty-box">No Anchor/Solana instruction handlers detected in parsed Rust IR.</div>'

    mut_html = ""
    if state_mutations:
        m_rows: List[str] = []
        for sm in state_mutations:
            if not isinstance(sm, dict):
                continue
            gap = bool(sm.get("has_pause_guard_gap"))
            gap_badge = (
                '<span class="sev-badge sev-high">PAUSE GUARD GAP</span>'
                if gap
                else '<span class="pill pill-ok">Consistent</span>'
            )
            m_rows.append(
                "<tr>"
                f'<td class="mono strong">{_e(sm.get("state", ""))}</td>'
                f'<td class="mono">{_e(sm.get("field", ""))}</td>'
                f'<td>{_render_chips(sm.get("writers") or [], "none")}</td>'
                f"<td>{gap_badge}</td>"
                "</tr>"
            )
        if m_rows:
            mut_html = (
                '<h3 class="subsection-title">Cross-Instruction State Mutations</h3>'
                '<div class="table-wrap">'
                '<table class="data-table">'
                "<thead><tr><th>State Struct</th><th>Field</th><th>Writer Instructions</th><th>Pause / Guard Coverage</th></tr></thead>"
                f'<tbody>{"".join(m_rows)}</tbody>'
                "</table></div>"
            )

    return (
        '<section id="attack-surface" class="dossier-section">'
        '<div class="section-head">'
        '<h2><span class="sec-num">02</span> Attack-Surface &amp; Privilege Matrix</h2>'
        '<span class="sec-meta">Instruction-level signer, state mutation &amp; CPI authority map</span>'
        "</div>"
        '<div class="kpi-grid kpi-grid-4">'
        f'<div class="kpi-card"><div class="kpi-val">{total_ix}</div><div class="kpi-lbl">Instructions</div></div>'
        f'<div class="kpi-card {unsigned_cls}"><div class="kpi-val">{unsigned_mut}</div><div class="kpi-lbl">Unsigned Mutators</div></div>'
        f'<div class="kpi-card"><div class="kpi-val">{cpi_ix}</div><div class="kpi-lbl">CPI Handlers</div></div>'
        f'<div class="kpi-card"><div class="kpi-val">{pure_math}</div><div class="kpi-lbl">Pure Math Helpers</div></div>'
        "</div>"
        f"{ix_table}"
        f"{mut_html}"
        "</section>"
    )


def _format_loss_usd(val: Any) -> str:
    if val is None or val == "":
        return "N/A"
    if isinstance(val, (int, float)) and not isinstance(val, bool):
        amount = float(val)
        if amount <= 0:
            return "N/A"
        if amount >= 1_000_000_000:
            return f"${amount / 1_000_000_000:.1f}B".replace(".0B", "B")
        if amount >= 1_000_000:
            return f"${amount / 1_000_000:.1f}M".replace(".0M", "M")
        if amount >= 1_000:
            return f"${amount / 1_000:.0f}K"
        return f"${int(amount)}"
    text = str(val).strip()
    return text if text else "N/A"


def _render_exploit_intelligence_section(
    matched_exploits: Sequence[Dict[str, Any]],
    sec_num: str,
) -> str:
    items = [e for e in (matched_exploits or []) if isinstance(e, dict)]
    rows: List[str] = []
    for ex in items:
        ex_id = str(ex.get("id", "EXP-UNKNOWN"))
        name = str(ex.get("name", ""))
        incident = str(ex.get("incident") or name or "")
        year = ex.get("year")
        if year and str(year) not in incident:
            incident_lbl = f"{incident} ({year})"
        else:
            incident_lbl = incident
        loss_lbl = _format_loss_usd(ex.get("loss_usd"))
        rules = [str(r) for r in (ex.get("rule_ids") or []) if str(r).strip()]
        signals = [str(s) for s in (ex.get("matched_signals") or [])[:6] if str(s).strip()]
        root_cause = str(ex.get("root_cause") or "")
        checklist = [str(c) for c in (ex.get("audit_checklist") or [])[:3] if str(c).strip()]

        checklist_html = ""
        if checklist:
            checklist_html = (
                '<ul class="spec-list">'
                + "".join(f"<li>{_e(c)}</li>" for c in checklist)
                + "</ul>"
            )

        if loss_lbl and loss_lbl != "N/A":
            loss_text = f"Loss: {loss_lbl}" if loss_lbl.startswith("$") else loss_lbl
            loss_badge = f'<div class="sub-loc mono">{_e(loss_text)}</div>'
        else:
            loss_badge = ""
        name_line = (
            f'<div class="sub-loc">{_e(name)}</div>'
            if name and name != incident
            else ""
        )
        rows.append(
            "<tr>"
            f'<td><div class="mono strong">{_e(ex_id)}</div>{name_line}</td>'
            f'<td><div class="strong">{_e(incident_lbl)}</div>{loss_badge}</td>'
            f'<td>{_render_chips(rules, "none")}</td>'
            f'<td>{_render_chips(signals, "none")}</td>'
            f'<td><div>{_e(root_cause)}</div>{checklist_html}</td>'
            "</tr>"
        )

    table_html = (
        '<div class="table-wrap">'
        '<table class="data-table">'
        "<thead><tr>"
        "<th>Playbook</th>"
        "<th>Historic Incident</th>"
        "<th>Linked Rules</th>"
        "<th>Matched Signals</th>"
        "<th>Root Cause &amp; Audit Checklist</th>"
        "</tr></thead>"
        f'<tbody>{"".join(rows)}</tbody>'
        "</table></div>"
    )
    return (
        '<section id="exploit-intelligence" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Historic Solana Exploit Intelligence</h2>'
        f'<span class="sec-meta">{len(items)} matched real-world post-mortem playbook(s)</span>'
        "</div>"
        f"{table_html}"
        "</section>"
    )


def _extract_contract_exprs(clauses: Any) -> List[str]:
    out: List[str] = []
    if not isinstance(clauses, (list, tuple)):
        return out
    for item in clauses:
        if isinstance(item, dict):
            expr = str(item.get("expr") or item.get("raw") or "").strip()
        elif hasattr(item, "expr"):
            expr = str(getattr(item, "expr") or "").strip()
        else:
            expr = str(item or "").strip()
        if expr:
            out.append(expr)
    return out


def _render_inline_contracts_section(
    contracts: Sequence[Dict[str, Any]],
    sec_num: str,
) -> str:
    items = [c for c in (contracts or []) if isinstance(c, dict)]
    rows: List[str] = []
    for c in items:
        target_name = str(c.get("target_name") or c.get("name") or "unknown")
        target_kind = str(c.get("target_kind") or "function")
        file_loc = str(c.get("file") or "")
        line_no = c.get("line", "")
        loc_text = f"{file_loc}:{line_no}" if file_loc and line_no else file_loc
        is_total = bool(c.get("is_total", False))
        reqs = _extract_contract_exprs(c.get("requires") or c.get("requires_exprs") or [])
        enss = _extract_contract_exprs(c.get("ensures") or c.get("ensures_exprs") or [])
        invs = _extract_contract_exprs(c.get("invariants") or c.get("invariant_exprs") or [])
        lean_sig = str(
            c.get("lean_signature")
            or ((c.get("lean_spec") or {}).get("lean_signature") if isinstance(c.get("lean_spec"), dict) else "")
            or ""
        ).strip()

        clause_blocks: List[str] = []
        for expr in reqs:
            clause_blocks.append(
                f'<div><span class="chip">requires</span> <code class="mono">{_e(expr)}</code></div>'
            )
        for expr in enss:
            clause_blocks.append(
                f'<div><span class="chip chip-link">ensures</span> <code class="mono">{_e(expr)}</code></div>'
            )
        for expr in invs:
            clause_blocks.append(
                f'<div><span class="pill pill-lean">invariant</span> <code class="mono">{_e(expr)}</code></div>'
            )
        if lean_sig:
            clause_blocks.append(
                f'<div class="sub-loc mono">Lean 4: {_e(lean_sig)}</div>'
            )
        clauses_html = (
            "".join(clause_blocks)
            if clause_blocks
            else '<span class="chip chip-muted">total only</span>'
        )
        total_badge = (
            '<span class="pill pill-ok">@leancat total</span>'
            if is_total
            else '<span class="chip chip-muted">no</span>'
        )
        rows.append(
            "<tr>"
            f'<td><div class="mono strong">{_e(target_name)}</div>'
            + (f'<div class="sub-loc mono">{_e(loc_text)}</div>' if loc_text else "")
            + "</td>"
            f'<td><span class="chip">{_e(target_kind)}</span></td>'
            f"<td>{clauses_html}</td>"
            f"<td>{total_badge}</td>"
            "</tr>"
        )

    table_html = (
        '<div class="table-wrap">'
        '<table class="data-table">'
        "<thead><tr>"
        "<th>Target</th>"
        "<th>Kind</th>"
        "<th>Declared Clauses</th>"
        "<th>Totality</th>"
        "</tr></thead>"
        f'<tbody>{"".join(rows)}</tbody>'
        "</table></div>"
    )
    return (
        '<section id="inline-contracts" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Inline <code>@leancat</code> Contracts</h2>'
        f'<span class="sec-meta">{len(items)} annotated Rust contract(s)</span>'
        "</div>"
        f"{table_html}"
        "</section>"
    )


def _render_findings_section(findings: List[Dict[str, Any]], by_sev: Dict[str, Any], sec_num: str) -> str:
    total = len(findings)

    filter_pills = [
        f'<button type="button" class="filter-pill is-active" data-filter="all" aria-pressed="true">'
        f'All <span class="pill-count">{total}</span></button>'
    ]
    for sev in SEVERITY_ORDER:
        cnt = int(by_sev.get(sev, 0) or 0)
        filter_pills.append(
            f'<button type="button" class="filter-pill filter-{sev}" data-filter="{sev}" aria-pressed="false">'
            f'{_e(sev.title())} <span class="pill-count">{cnt}</span></button>'
        )

    toolbar = (
        '<div class="findings-toolbar">'
        f'<div class="filter-group" role="group" aria-label="Filter findings by severity">{"".join(filter_pills)}</div>'
        '<div class="search-controls">'
        '<input type="search" id="finding-search" class="search-input" '
        'placeholder="Search ID, rule, category, file, or keyword..." aria-label="Search findings">'
        '<button type="button" id="btn-expand-all" class="ctrl-btn">Expand All</button>'
        '<button type="button" id="btn-collapse-all" class="ctrl-btn">Collapse All</button>'
        "</div>"
        "</div>"
        f'<div class="filter-status" id="filter-status">Showing {total} of {total} finding(s)</div>'
    )

    if not findings:
        body = (
            '<div class="empty-box empty-clean">'
            "<strong>Zero vulnerabilities flagged</strong> by the active deterministic Solana/Anchor, Rootbit, Rattle, and Lean 4 rule set."
            "</div>"
        )
    else:
        cards: List[str] = []
        for f in findings:
            fid = str(f.get("id", "LC-000"))
            sev = _sev_class(f.get("severity", "medium"))
            rule_id = str(f.get("rule_id", ""))
            title = str(f.get("title", "Untitled finding"))
            category = str(f.get("category", "General"))
            confidence = str(f.get("confidence", "medium"))
            fv_rec = str(f.get("fv_recommendation", "patch_only"))
            fv_rat = str(f.get("fv_rationale", ""))
            summary = str(f.get("summary", ""))
            root_cause = str(f.get("root_cause", ""))
            attack = str(f.get("attack_scenario", ""))
            rec = str(f.get("recommendation", ""))
            source = str(f.get("source", ""))
            skeptic_note = str(f.get("skeptic_note", "") or "")
            cwe = str(f.get("cwe", "") or "")
            evidence = f.get("evidence") or []

            fv_badge = (
                '<span class="fv-badge fv-lean">LEAN 4 TARGET</span>'
                if fv_rec == "verify_in_lean"
                else (
                    '<span class="fv-badge fv-patch">PATCH IN RATTLE</span>'
                    if rule_id.upper().startswith("RAT-")
                    else (
                        '<span class="fv-badge fv-patch">PATCH IN ROOTBIT</span>'
                        if rule_id.upper().startswith("RB-")
                        else '<span class="fv-badge fv-patch">PATCH IN RUST</span>'
                    )
                )
            )

            ev_files = " ".join(str(ev.get("file", "")) for ev in evidence if isinstance(ev, dict))
            search_blob = " ".join(
                [fid, rule_id, sev, title, category, summary, root_cause, rec, ev_files, cwe]
            ).lower()

            ev_blocks: List[str] = []
            for ev in evidence:
                if not isinstance(ev, dict):
                    continue
                ef = str(ev.get("file", ""))
                el = ev.get("line", "")
                snip = str(ev.get("snippet", "") or "")
                loc = f"{ef}:{el}"
                code_html = f'<pre class="code-snip"><code>{_e(snip)}</code></pre>' if snip else ""
                ev_blocks.append(
                    '<div class="evidence-item">'
                    f'<div class="evidence-loc mono">{_e(loc)}</div>'
                    f"{code_html}"
                    "</div>"
                )

            extra_meta = []
            if cwe:
                extra_meta.append(f'<span class="meta-tag">{_e(cwe)}</span>')
            if source:
                extra_meta.append(f'<span class="meta-tag">source: {_e(source)}</span>')

            skeptic_html = ""
            if skeptic_note:
                skeptic_html = (
                    '<div class="detail-block callout-skeptic">'
                    '<div class="detail-label">Adversarial Skeptic Review</div>'
                    f'<p>{_e(skeptic_note)}</p>'
                    "</div>"
                )

            aid = _anchor_id("finding", fid)
            cards.append(
                f'<details class="finding-card finding-{sev}" id="{_e(aid)}" '
                f'data-severity="{_e(sev)}" data-search="{_e(search_blob)}" open>'
                '<summary class="finding-summary">'
                '<div class="finding-summary-left">'
                f'<span class="sev-badge sev-{sev}">{_e(sev.upper())}</span>'
                f'<span class="finding-id mono">{_e(fid)}</span>'
                f'<span class="finding-title">{_e(title)}</span>'
                "</div>"
                '<div class="finding-summary-right">'
                f'<span class="rule-pill mono">{_e(rule_id)}</span>'
                f'<span class="cat-pill">{_e(category)}</span>'
                f"{fv_badge}"
                '<span class="chevron" aria-hidden="true">▾</span>'
                "</div>"
                "</summary>"
                '<div class="finding-body">'
                '<div class="finding-meta-row">'
                f'<span class="meta-tag">Confidence: <strong>{_e(confidence)}</strong></span>'
                f'<span class="meta-tag">Rule: <strong class="mono">{_e(rule_id)}</strong></span>'
                f'<span class="meta-tag">Category: <strong>{_e(category)}</strong></span>'
                f'{"".join(extra_meta)}'
                "</div>"
                + (
                    '<div class="detail-block"><div class="detail-label">Summary</div>'
                    f"<p>{_e(summary)}</p></div>"
                    if summary
                    else ""
                )
                + '<div class="detail-grid">'
                + (
                    '<div class="detail-block"><div class="detail-label">Root Cause</div>'
                    f"<p>{_e(root_cause)}</p></div>"
                    if root_cause
                    else ""
                )
                + (
                    '<div class="detail-block callout-attack"><div class="detail-label">Attack Scenario</div>'
                    f"<p>{_e(attack)}</p></div>"
                    if attack
                    else ""
                )
                + "</div>"
                + (
                    '<div class="detail-block callout-fix"><div class="detail-label">Concrete Fix Recommendation</div>'
                    f"<p>{_e(rec)}</p></div>"
                    if rec
                    else ""
                )
                + (
                    '<div class="detail-block callout-fv">'
                    f'<div class="detail-label">Lean 4 Formal Verification Triage ({_e(fv_rec)})</div>'
                    f"<p>{_e(fv_rat)}</p></div>"
                    if fv_rat
                    else ""
                )
                + skeptic_html
                + (
                    '<div class="detail-block"><div class="detail-label">Code Evidence</div>'
                    f'<div class="evidence-list">{"".join(ev_blocks)}</div></div>'
                    if ev_blocks
                    else ""
                )
                + "</div>"
                "</details>"
            )

        body = (
            f'<div id="findings-list" class="findings-list">{"".join(cards)}</div>'
            '<div id="no-filter-matches" class="empty-box" hidden>'
            "No findings match the current severity filter and search query."
            "</div>"
        )

    return (
        '<section id="findings" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Security Audit Findings &amp; Remediation</h2>'
        f'<span class="sec-meta">{total} total finding(s)</span>'
        "</div>"
        f"{toolbar if findings else ''}"
        f"{body}"
        "</section>"
    )


def _render_roadmap_section(roadmap: Dict[str, Any], sec_num: str) -> str:
    buckets = (
        ("p0_before_mainnet", "P0 — Blockers Before Mainnet", "roadmap-p0", "Critical & High severity issues that must be resolved before deployment."),
        ("p1_high_priority", "P1 — High Priority Remediation", "roadmap-p1", "Medium severity defects and defense-in-depth gaps."),
        ("p2_hardening", "P2 — Hardening & Hygiene", "roadmap-p2", "Low severity and informational improvements."),
    )
    cols: List[str] = []
    for key, label, css_cls, desc in buckets:
        items = roadmap.get(key) or []
        if items:
            li_parts: List[str] = []
            for item in items:
                if not isinstance(item, dict):
                    continue
                fid = str(item.get("id", ""))
                sev = _sev_class(item.get("severity", "medium"))
                rule_id = str(item.get("rule_id", ""))
                title = str(item.get("title", ""))
                action = str(item.get("action", ""))
                fv_rec = str(item.get("fv_recommendation", "patch_only"))
                aid = _anchor_id("finding", fid)
                fv_tag = (
                    '<span class="fv-badge fv-lean">LEAN 4</span>'
                    if fv_rec == "verify_in_lean"
                    else (
                        '<span class="fv-badge fv-patch">RATTLE</span>'
                        if rule_id.upper().startswith("RAT-")
                        else (
                            '<span class="fv-badge fv-patch">ROOTBIT</span>'
                            if rule_id.upper().startswith("RB-")
                            else '<span class="fv-badge fv-patch">RUST</span>'
                        )
                    )
                )
                li_parts.append(
                    '<li class="roadmap-item">'
                    '<div class="roadmap-item-top">'
                    f'<a class="finding-id mono" href="#{_e(aid)}">{_e(fid)}</a>'
                    f'<span class="sev-badge sev-{sev}">{_e(sev.upper())}</span>'
                    f'<span class="rule-pill mono">{_e(rule_id)}</span>'
                    f"{fv_tag}"
                    "</div>"
                    f'<div class="roadmap-title">{_e(title)}</div>'
                    + (f'<div class="roadmap-action">{_e(action)}</div>' if action else "")
                    + "</li>"
                )
            list_html = f'<ul class="roadmap-list">{"".join(li_parts)}</ul>'
        else:
            list_html = '<div class="roadmap-empty">None in this priority tier.</div>'

        cols.append(
            f'<div class="roadmap-card {css_cls}">'
            '<div class="roadmap-head">'
            f'<div class="roadmap-tier">{_e(label)}</div>'
            f'<span class="pill-count">{len(items)}</span>'
            "</div>"
            f'<p class="roadmap-desc">{_e(desc)}</p>'
            f"{list_html}"
            "</div>"
        )

    return (
        '<section id="remediation-roadmap" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Prioritized Remediation Roadmap</h2>'
        '<span class="sec-meta">Sequenced engineering execution plan (P0 / P1 / P2)</span>'
        "</div>"
        f'<div class="roadmap-grid">{"".join(cols)}</div>'
        "</section>"
    )


def _render_fv_proposal_section(
    fv_proposal: Dict[str, Any],
    sec_num: str,
    *,
    languages: Sequence[Any] = (),
) -> str:
    triage = fv_proposal.get("triage") or {}
    patch_only = triage.get("patch_only_findings") or []
    cands = fv_proposal.get("candidates") or []
    digest_short = str(fv_proposal.get("proposal_sha256", ""))[:16]
    eff_langs = languages or ((fv_proposal.get("target") or {}).get("languages") or ())
    patch_lang, patch_only_lbl = _resolve_patch_lang_labels(eff_langs)

    patch_html = ""
    if patch_only:
        rows = []
        for item in patch_only:
            if not isinstance(item, dict):
                continue
            sev = _sev_class(item.get("severity", "medium"))
            fid = str(item.get("finding_id", ""))
            rows.append(
                "<tr>"
                f'<td class="mono strong">{_e(fid)}</td>'
                f'<td><span class="sev-badge sev-{sev}">{_e(sev.upper())}</span></td>'
                f'<td>{_e(item.get("title", ""))}</td>'
                f'<td class="muted">{_e(item.get("reason", ""))}</td>'
                "</tr>"
            )
        patch_html = (
            f'<h3 class="subsection-title">Patch Directly in {_e(patch_lang)} (Formal Proof Overhead Not Warranted)</h3>'
            '<div class="table-wrap"><table class="data-table">'
            "<thead><tr><th>Finding</th><th>Severity</th><th>Title</th><th>Triage Rationale</th></tr></thead>"
            f'<tbody>{"".join(rows)}</tbody>'
            "</table></div>"
        )

    if cands:
        cand_cards: List[str] = []
        for c in cands:
            if not isinstance(c, dict):
                continue
            rel = c.get("related_findings") or []
            rel_html = _render_finding_links(rel) if rel else '<span class="chip chip-muted">proactive invariant</span>'
            assumptions = c.get("assumptions") or []
            assump_html = (
                "<ul class=\"assumption-list\">"
                + "".join(f"<li>{_e(a)}</li>" for a in assumptions)
                + "</ul>"
                if assumptions
                else '<p class="muted">None recorded.</p>'
            )
            cand_cards.append(
                '<div class="fv-card">'
                '<div class="fv-card-head">'
                '<div class="fv-card-title-wrap">'
                f'<span class="fv-id mono">{_e(c.get("id", ""))}</span>'
                f'<span class="pill pill-priority">{_e(c.get("priority", ""))}</span>'
                f'<span class="fv-title">{_e(c.get("title", ""))}</span>'
                "</div>"
                '<div class="fv-card-tags">'
                f'<span class="chip">{_e(c.get("verification_tier", ""))}</span>'
                f'<span class="chip">effort: {_e(c.get("effort", ""))}</span>'
                "</div>"
                "</div>"
                f'<div class="fv-linked"><strong>Linked Findings:</strong> {rel_html}</div>'
                f'<div class="detail-block"><div class="detail-label">Formal Guarantee</div><p>{_e(c.get("guarantee", ""))}</p></div>'
                f'<div class="detail-block"><div class="detail-label">Why Lean 4</div><p>{_e(c.get("why_lean", ""))}</p></div>'
                f'<div class="detail-block"><div class="detail-label">Draft Lean 4 Signature</div><pre class="code-snip"><code>{_e(c.get("lean_signature", ""))}</code></pre></div>'
                f'<div class="detail-block"><div class="detail-label">Trust-Boundary Assumptions</div>{assump_html}</div>'
                "</div>"
            )
        cands_html = f'<div class="fv-grid">{"".join(cand_cards)}</div>'
    else:
        cands_html = '<div class="empty-box">No high-ROI Lean 4 candidates were inferred from the parsed IR.</div>'

    return (
        '<section id="fv-proposal" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Proposed Lean 4 Verification Plan</h2>'
        f'<span class="sec-meta mono">proposal { _e(digest_short) } · {int(triage.get("lean_candidate_count", len(cands)) or 0)} Proposed Lean 4 Target(s) · {int(triage.get("patch_only_count", len(patch_only)) or 0)} {_e(patch_only_lbl)}</span>'
        "</div>"
        f"{patch_html}"
        '<h3 class="subsection-title">Recommended Properties to Formally Verify in Lean 4</h3>'
        f"{cands_html}"
        "</section>"
    )


def _render_axiom_badges(axioms: Sequence[Any]) -> str:
    vals = [str(a) for a in (axioms or []) if str(a).strip()]
    if not vals:
        return '<span class="axiom-badge axiom-clean">zero axioms</span>'
    parts: List[str] = []
    for ax in vals:
        if ax in STANDARD_LEAN_AXIOMS:
            parts.append(f'<span class="axiom-badge axiom-std mono">{_e(ax)}</span>')
        else:
            parts.append(f'<span class="axiom-badge axiom-warn mono">{_e(ax)}</span>')
    return " ".join(parts)


def _render_verify_section(verify_result: Dict[str, Any], sec_num: str) -> str:
    toolchain = str(verify_result.get("lean_toolchain", "unknown"))
    impl_link = str(verify_result.get("implementation_link", "abstract_model"))
    model_sha = str(verify_result.get("lean_model_sha256", ""))[:16]
    prop_sha = str(verify_result.get("proposal_sha256", ""))[:16]
    verdict = str(verify_result.get("verdict") or classify_verdict(verify_result))
    results = verify_result.get("results") or []
    not_claimed = verify_result.get("not_claimed") or []

    rows: List[str] = []
    for r in results:
        if not isinstance(r, dict):
            continue
        status = str(r.get("status", "unknown"))
        st_lower = status.lower()
        if st_lower == "proved":
            st_cls = "pill-ok"
        elif "disproved" in st_lower or "failed" in st_lower:
            st_cls = "sev-critical"
        else:
            st_cls = "sev-medium"
        rows.append(
            "<tr>"
            f'<td class="mono strong">{_e(r.get("candidate_id", ""))}</td>'
            f'<td class="mono">{_e(r.get("theorem", ""))}</td>'
            f'<td><span class="sev-badge {st_cls}">{_e(status.upper())}</span> '
            f'<span class="verify-conclusion">{_e(r.get("conclusion", ""))}</span></td>'
            f'<td>{_render_axiom_badges(r.get("axioms") or [])}</td>'
            "</tr>"
        )

    table_html = (
        '<div class="table-wrap"><table class="data-table">'
        "<thead><tr><th>Candidate</th><th>Theorem</th><th>Machine-Checked Outcome</th><th>Axioms</th></tr></thead>"
        f'<tbody>{"".join(rows)}</tbody>'
        "</table></div>"
        if rows
        else '<div class="empty-box">No theorem verification outcomes recorded.</div>'
    )

    disclosure_items = (
        "".join(f'<span class="chip chip-muted mono">{_e(x)}</span>' for x in not_claimed)
        or '<span class="chip chip-muted">none listed</span>'
    )
    disclosure_html = (
        '<div class="scope-box">'
        '<div class="scope-title">Honest Verification Scope Disclosure</div>'
        '<p>Lean 4 machine-checked results apply strictly to the synthesized abstract model '
        f'(<code>{_e(impl_link)}</code>). The following are explicitly <strong>not claimed</strong>:</p>'
        f'<div class="chip-row">{disclosure_items}</div>'
        "</div>"
    )

    return (
        '<section id="lean-verification" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Lean 4 Machine-Checked Verification Results</h2>'
        f'<span class="sec-meta mono">toolchain {_e(toolchain)} · model {_e(model_sha)}</span>'
        "</div>"
        '<div class="meta-strip">'
        f'<div class="meta-pill"><span class="meta-k">Verdict Receipt</span><span class="meta-v mono">{_e(verdict)}</span></div>'
        f'<div class="meta-pill"><span class="meta-k">Toolchain</span><span class="meta-v mono">{_e(toolchain)}</span></div>'
        f'<div class="meta-pill"><span class="meta-k">Implementation Link</span><span class="meta-v mono">{_e(impl_link)}</span></div>'
        f'<div class="meta-pill"><span class="meta-k">Lean Model SHA-256</span><span class="meta-v mono">{_e(model_sha)}</span></div>'
        + (f'<div class="meta-pill"><span class="meta-k">Proposal SHA-256</span><span class="meta-v mono">{_e(prop_sha)}</span></div>' if prop_sha else "")
        + "</div>"
        f"{table_html}"
        f"{disclosure_html}"
        "</section>"
    )


def _render_workspace_graph_section(graph: Dict[str, Any], sec_num: str) -> str:
    files_indexed = int(graph.get("files_indexed", 0) or 0)
    edges = [e for e in (graph.get("cross_file_edges") or []) if isinstance(e, dict)]
    shared = [s for s in (graph.get("shared_state_accounts") or []) if isinstance(s, dict)]
    pdas = [p for p in (graph.get("pda_namespaces") or []) if isinstance(p, dict)]
    propagated = int(graph.get("helper_checks_propagated", 0) or 0)

    edges_html = ""
    if edges:
        e_rows: List[str] = []
        for edge in edges:
            caller_fn = str(edge.get("caller_fn") or "")
            caller_file = str(edge.get("caller_file") or "")
            caller_line = edge.get("caller_line", "")
            caller_loc = f"{caller_file}:{caller_line}" if caller_file and caller_line else caller_file
            callee_fn = str(edge.get("callee_fn") or "")
            callee_file = str(edge.get("callee_file") or "")
            guards = edge.get("propagated_guards") or []
            e_rows.append(
                "<tr>"
                f'<td><div class="mono strong">{_e(caller_fn)}</div>'
                + (f'<div class="sub-loc mono">{_e(caller_loc)}</div>' if caller_loc else "")
                + "</td>"
                f'<td><div class="mono strong">{_e(callee_fn)}</div>'
                + (f'<div class="sub-loc mono">{_e(callee_file)}</div>' if callee_file else "")
                + "</td>"
                f'<td>{_render_chips(guards, "none")}</td>'
                "</tr>"
            )
        edges_html = (
            '<h3 class="subsection-title">Cross-File Call Edges</h3>'
            '<div class="table-wrap"><table class="data-table">'
            "<thead><tr><th>Caller</th><th>Callee</th><th>Propagated Helper Guards</th></tr></thead>"
            f'<tbody>{"".join(e_rows)}</tbody>'
            "</table></div>"
        )

    shared_html = ""
    if shared:
        s_rows: List[str] = []
        for st in shared:
            st_name = str(st.get("state") or "")
            st_file = str(st.get("file") or "")
            st_line = st.get("line", "")
            st_loc = f"{st_file}:{st_line}" if st_file and st_line else st_file
            writers = [
                f"{w.get('instruction', '')} ({w.get('file', '')})"
                if isinstance(w, dict) and w.get("file")
                else (str(w.get("instruction", "")) if isinstance(w, dict) else str(w))
                for w in (st.get("writers") or [])
            ]
            readers = [
                f"{r.get('instruction', '')} ({r.get('file', '')})"
                if isinstance(r, dict) and r.get("file")
                else (str(r.get("instruction", "")) if isinstance(r, dict) else str(r))
                for r in (st.get("readers") or [])
            ]
            cross_badge = (
                '<span class="pill pill-priority">Cross-File</span>'
                if st.get("cross_file_access")
                else '<span class="chip chip-muted">Single-File</span>'
            )
            s_rows.append(
                "<tr>"
                f'<td><div class="mono strong">{_e(st_name)}</div>'
                + (f'<div class="sub-loc mono">{_e(st_loc)}</div>' if st_loc else "")
                + "</td>"
                f'<td>{_render_chips(writers, "none")}</td>'
                f'<td>{_render_chips(readers, "none")}</td>'
                f"<td>{cross_badge}</td>"
                "</tr>"
            )
        shared_html = (
            '<h3 class="subsection-title">Shared State Account Matrix</h3>'
            '<div class="table-wrap"><table class="data-table">'
            "<thead><tr><th>State Account</th><th>Writers</th><th>Readers</th><th>Scope</th></tr></thead>"
            f'<tbody>{"".join(s_rows)}</tbody>'
            "</table></div>"
        )

    pda_html = ""
    if pdas:
        p_rows: List[str] = []
        for pda in pdas:
            acct = str(pda.get("account_name") or pda.get("account_type") or "")
            ctx = str(pda.get("instruction") or pda.get("struct") or "-")
            domain = str(pda.get("domain_tag") or "-")
            seed_sig = str(
                pda.get("seed_signature")
                or ", ".join(str(x) for x in (pda.get("seeds_raw") or []))
                or "-"
            )
            p_file = str(pda.get("file") or "")
            p_line = pda.get("line", "")
            p_loc = f"{p_file}:{p_line}" if p_file and p_line else p_file
            bump_badge = (
                '<span class="pill pill-ok">Canonical Bump</span>'
                if pda.get("has_bump")
                else '<span class="sev-badge sev-high">NO BUMP</span>'
            )
            p_rows.append(
                "<tr>"
                f'<td><div class="mono strong">{_e(acct)}</div>'
                + (f'<div class="sub-loc mono">{_e(p_loc)}</div>' if p_loc else "")
                + "</td>"
                f'<td class="mono">{_e(ctx)}</td>'
                f'<td class="mono">{_e(domain)}</td>'
                f'<td class="mono">{_e(seed_sig)}</td>'
                f"<td>{bump_badge}</td>"
                "</tr>"
            )
        pda_html = (
            '<h3 class="subsection-title">PDA Seed Namespaces</h3>'
            '<div class="table-wrap"><table class="data-table">'
            "<thead><tr><th>Account</th><th>Instruction / Struct</th><th>Domain Tag</th><th>Seed Signature</th><th>Bump</th></tr></thead>"
            f'<tbody>{"".join(p_rows)}</tbody>'
            "</table></div>"
        )

    return (
        '<section id="workspace-graph" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Cross-File Workspace Graph</h2>'
        '<span class="sec-meta">Inter-procedural helper call edges, shared state writers &amp; PDA seed map</span>'
        "</div>"
        '<div class="kpi-grid">'
        f'<div class="kpi-card"><div class="kpi-val">{files_indexed}</div><div class="kpi-lbl">Files Indexed</div></div>'
        f'<div class="kpi-card"><div class="kpi-val">{len(edges)}</div><div class="kpi-lbl">Cross-File Edges</div></div>'
        f'<div class="kpi-card"><div class="kpi-val">{len(shared)}</div><div class="kpi-lbl">Shared States</div></div>'
        f'<div class="kpi-card"><div class="kpi-val">{len(pdas)}</div><div class="kpi-lbl">PDA Namespaces</div></div>'
        f'<div class="kpi-card kpi-lean"><div class="kpi-val">{propagated}</div><div class="kpi-lbl">Guards Propagated</div></div>'
        "</div>"
        f"{edges_html}"
        f"{shared_html}"
        f"{pda_html}"
        "</section>"
    )


def _render_poc_suite_section(poc_suite: Dict[str, Any], sec_num: str) -> str:
    pocs = [p for p in (poc_suite.get("pocs") or []) if isinstance(p, dict)]
    harness = str(poc_suite.get("harness") or "litesvm")
    framework = str(poc_suite.get("framework") or "anchor")
    note = str(poc_suite.get("note") or "")

    cards: List[str] = []
    for p in pocs:
        fid = str(p.get("finding_id") or "LC-000")
        rid = str(p.get("rule_id") or "")
        sev = _sev_class(p.get("severity", "high"))
        title = str(p.get("title") or "")
        handler = str(p.get("handler") or "unknown")
        p_file = str(p.get("file") or "")
        p_line = p.get("line", "")
        loc = f"{p_file}:{p_line}" if p_file and p_line else p_file
        fname = str(p.get("filename") or "")
        status = str(p.get("verification_status") or "generated_unexecuted_template")
        assertion = str(p.get("expected_assertion") or "")
        steps = [str(s) for s in (p.get("attack_steps") or []) if str(s).strip()]
        rust_code = str(p.get("rust_code") or "")

        steps_html = ""
        if steps:
            steps_html = (
                '<div class="detail-block"><div class="detail-label">Attack Steps</div>'
                '<ol class="assumption-list">'
                + "".join(f"<li>{_e(s)}</li>" for s in steps)
                + "</ol></div>"
            )
        assertion_html = (
            '<div class="detail-block callout-fix"><div class="detail-label">Expected Assertion</div>'
            f"<p>{_e(assertion)}</p></div>"
            if assertion
            else ""
        )
        code_html = (
            '<div class="detail-block"><div class="detail-label">Generated Local-Sandbox Rust PoC</div>'
            f'<pre class="code-snip"><code>{_e(rust_code)}</code></pre></div>'
            if rust_code
            else ""
        )
        fid_anchor = _anchor_id("finding", fid)
        cards.append(
            f'<details class="poc-card finding-{sev}" open>'
            '<summary class="finding-summary">'
            '<div class="finding-summary-left">'
            f'<span class="sev-badge sev-{sev}">{_e(sev.upper())}</span>'
            f'<a class="finding-id mono" href="#{_e(fid_anchor)}">{_e(fid)}</a>'
            f'<span class="finding-title">{_e(title)}</span>'
            "</div>"
            '<div class="finding-summary-right">'
            f'<span class="rule-pill mono">{_e(rid)}</span>'
            f'<span class="chip mono">{_e(fname)}</span>'
            '<span class="chevron" aria-hidden="true">▾</span>'
            "</div>"
            "</summary>"
            '<div class="finding-body">'
            '<div class="finding-meta-row">'
            f'<span class="meta-tag">Handler: <strong class="mono">{_e(handler)}</strong></span>'
            + (f'<span class="meta-tag">Location: <strong class="mono">{_e(loc)}</strong></span>' if loc else "")
            + f'<span class="meta-tag">Harness: <strong class="mono">{_e(harness)}</strong></span>'
            f'<span class="meta-tag">Status: <strong class="mono">{_e(status)}</strong></span>'
            "</div>"
            f"{steps_html}"
            f"{assertion_html}"
            f"{code_html}"
            "</div>"
            "</details>"
        )

    note_html = (
        '<div class="scope-box">'
        '<div class="scope-title">Offline Local-Sandbox Safety Notice</div>'
        f"<p>{_e(note)}</p>"
        "</div>"
        if note
        else ""
    )

    return (
        '<section id="exploit-pocs" class="dossier-section">'
        '<div class="section-head">'
        f'<h2><span class="sec-num">{_e(sec_num)}</span> Exploit PoC Harnesses</h2>'
        f'<span class="sec-meta mono">{len(pocs)} PoC template(s) · harness {_e(harness)} · {_e(framework)}</span>'
        "</div>"
        f"{note_html}"
        f'<div class="findings-list" style="margin-top:14px">{"".join(cards)}</div>'
        "</section>"
    )


def render_html_report(
    audit_report: Dict[str, Any],
    fv_proposal: Optional[Dict[str, Any]] = None,
    verify_result: Optional[Dict[str, Any]] = None,
    poc_suite: Optional[Dict[str, Any]] = None,
) -> str:
    """Render a self-contained single-file HTML5 Security Audit & Lean 4 Verification Dossier."""
    target = audit_report.get("target") or {}
    summary = audit_report.get("summary") or {}
    by_sev = summary.get("by_severity") or {}
    llm = audit_report.get("llm") or {}
    lean_sum = audit_report.get("lean_summary") or {}
    surface = audit_report.get("attack_surface")
    roadmap = audit_report.get("remediation_roadmap")
    findings = audit_report.get("findings") or []
    inferred_spec = audit_report.get("inferred_spec") or []
    not_claimed = audit_report.get("not_claimed") or []
    source_hashes = audit_report.get("source_sha256") or {}

    readiness = resolve_readiness(audit_report)
    grade = readiness["grade"]
    risk_score = readiness["risk_score"]
    rationale = readiness["rationale"]
    grade_cls, grade_label = READINESS_META.get(grade, ("conditional", grade.replace("_", " ")))

    target_name = str(target.get("name", "unknown"))
    source_kind = str(target.get("source_kind", "local"))
    origin = str(target.get("origin", ""))
    commit_sha = str(target.get("commit_sha") or "")
    langs = [str(x).upper() for x in (target.get("languages") or ["rust"])]
    stack_label = " + ".join(langs)
    framework_label = resolve_framework_label(audit_report)
    if framework_label and framework_label not in ("Rust", "Lean 4", "Rootbit", "Rattle"):
        stack_label += f" ({framework_label.upper()})"
    if lean_sum.get("uses_lean_svm"):
        stack_label += " (LEAN-SVM SOLANA)"

    audit_digest = str(audit_report.get("audit_sha256", ""))[:16]
    scope = str(audit_report.get("scope", "security_audit_not_formal_proof"))

    if llm.get("enabled"):
        mode_parts = [f"auditor: {llm.get('provider')}/{llm.get('model')}"]
        if llm.get("skeptic_provider"):
            sk_m = llm.get("skeptic_model") or ""
            mode_parts.append(
                f"skeptic: {llm.get('skeptic_provider')}/{sk_m}"
                if sk_m
                else f"skeptic: {llm.get('skeptic_provider')}"
            )
        if llm.get("agentic"):
            mode_parts.append("agentic")
        llm_mode = f"Static + LLM ({' · '.join(mode_parts)})"
    else:
        llm_mode = "Offline Deterministic Static Analysis"

    # Executive Summary optional sub-cards: Lean 4 metrics & LLM Multi-Pass telemetry
    lean_card = ""
    if int(lean_sum.get("lean_file_count", 0) or 0) > 0:
        tc = str(lean_sum.get("toolchain") or "unpinned")
        sorry_cnt = int(lean_sum.get("sorry_count", 0) or 0)
        axiom_cnt = int(lean_sum.get("custom_axiom_count", 0) or 0)
        partial_cnt = int(lean_sum.get("partial_def_count", 0) or 0)
        lean_card = (
            '<div class="subpanel">'
            '<div class="subpanel-title">Lean 4 Codebase Integrity Summary'
            + (' <span class="pill pill-lean">LEAN-SVM SOLANA</span>' if lean_sum.get("uses_lean_svm") else "")
            + "</div>"
            '<div class="metric-inline-grid">'
            f'<div><span class="m-k">Files</span><span class="m-v">{int(lean_sum.get("lean_file_count", 0) or 0)}</span></div>'
            f'<div><span class="m-k">Theorems</span><span class="m-v">{int(lean_sum.get("theorem_count", 0) or 0)}</span></div>'
            f'<div><span class="m-k">sorry / admit</span><span class="m-v {"text-bad" if sorry_cnt else "text-ok"}">{sorry_cnt}</span></div>'
            f'<div><span class="m-k">Custom Axioms</span><span class="m-v {"text-bad" if axiom_cnt else "text-ok"}">{axiom_cnt}</span></div>'
            f'<div><span class="m-k">partial defs</span><span class="m-v {"text-warn" if partial_cnt else "text-ok"}">{partial_cnt}</span></div>'
            f'<div><span class="m-k">Toolchain</span><span class="m-v mono">{_e(tc)}</span></div>'
            "</div></div>"
        )

    rootbit_card = ""
    rb_sum = audit_report.get("rootbit")
    if isinstance(rb_sum, dict) and int(rb_sum.get("files", rb_sum.get("rootbit_file_count", 0)) or 0) > 0:
        rb_files = int(rb_sum.get("files", rb_sum.get("rootbit_file_count", 0)) or 0)
        rb_progs_list = rb_sum.get("programs") if isinstance(rb_sum.get("programs"), list) else []
        rb_prog_cnt = int(rb_sum.get("program_count", len(rb_progs_list)) or 0)
        rb_accts = int(rb_sum.get("accounts", rb_sum.get("account_count", 0)) or 0)
        rb_contracts = int(rb_sum.get("contracts", rb_sum.get("contract_count", 0)) or 0)
        rb_invokes = int(rb_sum.get("invokes", rb_sum.get("invoke_count", 0)) or 0)
        rb_closes = int(rb_sum.get("closes", rb_sum.get("close_count", 0)) or 0)
        progs_html = ""
        if rb_progs_list:
            p_chips = "".join(
                f'<span class="chip">{_e(p.get("name", "") if isinstance(p, dict) else p)}'
                + (
                    f' <span class="muted">({_e(p.get("file", ""))})</span>'
                    if isinstance(p, dict) and p.get("file")
                    else ""
                )
                + "</span>"
                for p in rb_progs_list[:12]
            )
            progs_html = (
                '<div class="detail-block" style="margin-top:10px;margin-bottom:0">'
                '<div class="detail-label">Parsed Rootbit Programs</div>'
                f'<div class="chip-row">{p_chips}</div></div>'
            )
        rootbit_card = (
            '<div class="subpanel">'
            '<div class="subpanel-title">Rootbit Solana DSL Summary '
            '<span class="pill pill-lean">ROOTBIT .ROOT</span></div>'
            '<div class="metric-inline-grid">'
            f'<div><span class="m-k">Files</span><span class="m-v">{rb_files}</span></div>'
            f'<div><span class="m-k">Programs</span><span class="m-v">{rb_prog_cnt}</span></div>'
            f'<div><span class="m-k">Accounts</span><span class="m-v">{rb_accts}</span></div>'
            f'<div><span class="m-k">Contracts</span><span class="m-v {"text-ok" if rb_contracts else ""}">{rb_contracts}</span></div>'
            f'<div><span class="m-k">Invokes</span><span class="m-v">{rb_invokes}</span></div>'
            f'<div><span class="m-k">Closes</span><span class="m-v">{rb_closes}</span></div>'
            "</div>"
            f"{progs_html}"
            "</div>"
        )

    rattle_card = ""
    rat_sum = audit_report.get("rattle")
    if isinstance(rat_sum, dict):
        def _rat_cnt(primary: str, fallback: str) -> int:
            v = rat_sum.get(primary)
            if isinstance(v, (list, tuple, set, dict)):
                return len(v)
            if v is not None:
                return int(v)
            fb = rat_sum.get(fallback)
            return len(fb) if isinstance(fb, (list, tuple, set, dict)) else int(fb or 0)
        rat_files = _rat_cnt("files", "rattle_file_count")
        if rat_files > 0:
            rat_fns = _rat_cnt("functions", "function_count")
            rat_contracts = _rat_cnt("contracts", "contract_count")
            rat_externs = _rat_cnt("externs", "extern_count")
            rat_unsafe = _rat_cnt("unsafe_blocks", "unsafe_count")
            rat_receipts = _rat_cnt("receipts", "receipt_count")
            rattle_card = (
                '<div class="subpanel">'
                '<div class="subpanel-title">Rattle Solana Kernel Summary '
                '<span class="pill pill-lean">RATTLE .RT</span></div>'
                '<div class="metric-inline-grid">'
                f'<div><span class="m-k">Files</span><span class="m-v">{rat_files}</span></div>'
                f'<div><span class="m-k">Functions</span><span class="m-v">{rat_fns}</span></div>'
                f'<div><span class="m-k">Contracts</span><span class="m-v {"text-ok" if rat_contracts else ""}">{rat_contracts}</span></div>'
                f'<div><span class="m-k">Externs</span><span class="m-v {"text-warn" if rat_externs else ""}">{rat_externs}</span></div>'
                f'<div><span class="m-k">Unsafe Blocks</span><span class="m-v {"text-bad" if rat_unsafe else "text-ok"}">{rat_unsafe}</span></div>'
                f'<div><span class="m-k">Receipts</span><span class="m-v">{rat_receipts}</span></div>'
                "</div></div>"
            )

    passes = llm.get("passes") if isinstance(llm, dict) else None
    llm_card = ""
    if llm.get("enabled") and isinstance(passes, dict):
        specs = ", ".join(str(s) for s in (passes.get("specialists_run") or [])) or "default"
        aud_prov = passes.get("auditor_provider") or llm.get("provider") or ""
        aud_mod = passes.get("auditor_model") or llm.get("model") or ""
        sk_prov = passes.get("skeptic_provider") or llm.get("skeptic_provider") or ""
        sk_mod = passes.get("skeptic_model") or llm.get("skeptic_model") or ""
        agentic_on = bool(llm.get("agentic"))
        agentic_steps = passes.get("agentic_steps")
        agentic_val = (
            f"enabled ({int(agentic_steps)} steps)"
            if agentic_on and agentic_steps is not None
            else ("enabled" if agentic_on else "disabled")
        )
        skeptic_item = (
            f'<div><span class="m-k">Skeptic</span><span class="m-v mono">{_e(f"{sk_prov}/{sk_mod}" if sk_mod else sk_prov)}</span></div>'
            if sk_prov
            else ""
        )
        exploits_item = (
            f'<div><span class="m-k">Exploits Injected</span><span class="m-v">{int(passes.get("exploits_retrieved", 0) or 0)}</span></div>'
            if passes.get("exploits_retrieved") is not None
            else ""
        )
        llm_card = (
            '<div class="subpanel">'
            '<div class="subpanel-title">LLM Multi-Pass Adversarial Skeptic Telemetry</div>'
            '<div class="metric-inline-grid">'
            f'<div><span class="m-k">Auditor</span><span class="m-v mono">{_e(f"{aud_prov}/{aud_mod}")}</span></div>'
            f"{skeptic_item}"
            f'<div><span class="m-k">Agentic</span><span class="m-v">{_e(agentic_val)}</span></div>'
            f'<div><span class="m-k">Specialists</span><span class="m-v">{_e(specs)}</span></div>'
            f"{exploits_item}"
            f'<div><span class="m-k">Proposed</span><span class="m-v">{int(passes.get("candidates_proposed", 0) or 0)}</span></div>'
            f'<div><span class="m-k">Confirmed</span><span class="m-v text-ok">{int(passes.get("skeptic_confirmed", 0) or 0)}</span></div>'
            f'<div><span class="m-k">Downgraded</span><span class="m-v text-warn">{int(passes.get("skeptic_downgraded", 0) or 0)}</span></div>'
            f'<div><span class="m-k">Pruned (Rejected)</span><span class="m-v">{int(passes.get("skeptic_rejected", 0) or 0)}</span></div>'
            "</div></div>"
        )

    aeneas_card = ""
    aeneas_readiness = audit_report.get("aeneas_readiness")
    if isinstance(aeneas_readiness, dict) and int(aeneas_readiness.get("total_functions", 0) or 0) > 0:
        ae_total = int(aeneas_readiness.get("total_functions", 0) or 0)
        ae_ready = int(aeneas_readiness.get("ready_count", 0) or 0)
        ae_refac = int(aeneas_readiness.get("refactorable_count", 0) or 0)
        ae_incomp = int(aeneas_readiness.get("incompatible_count", 0) or 0)
        ready_fns = [
            fn for fn in (aeneas_readiness.get("ready_functions") or []) if isinstance(fn, dict)
        ]
        refac_cands = [
            rc for rc in (aeneas_readiness.get("refactor_candidates") or []) if isinstance(rc, dict)
        ]

        ready_html = ""
        if ready_fns:
            chips = "".join(
                f'<span class="chip">{_e(fn.get("name", ""))}'
                + (
                    f' <span class="muted">({_e(fn.get("file", ""))}:{_e(fn.get("line", ""))})</span>'
                    if fn.get("file")
                    else ""
                )
                + "</span>"
                for fn in ready_fns[:12]
            )
            ready_html = (
                '<div class="detail-block" style="margin-top:10px;margin-bottom:0">'
                '<div class="detail-label">Aeneas-Ready Pure Rust Functions</div>'
                f'<div class="chip-row">{chips}</div></div>'
            )

        refac_html = ""
        if refac_cands:
            items = "".join(
                f'<li><span class="mono strong">{_e(rc.get("name", ""))}</span>'
                + (
                    f' <span class="muted mono">({_e(rc.get("file", ""))}:{_e(rc.get("line", ""))})</span>'
                    if rc.get("file")
                    else ""
                )
                + (f' — {_e(rc.get("hint", ""))}' if rc.get("hint") else "")
                + "</li>"
                for rc in refac_cands[:10]
            )
            refac_html = (
                '<div class="detail-block" style="margin-top:10px;margin-bottom:0">'
                '<div class="detail-label">Functional-Core Refactor Hints</div>'
                f'<ul class="spec-list">{items}</ul></div>'
            )

        aeneas_card = (
            '<div class="subpanel">'
            '<div class="subpanel-title">Aeneas Rust-to-Lean 4 Readiness '
            '<span class="pill pill-lean">CHARON + AENEAS</span></div>'
            '<div class="metric-inline-grid">'
            f'<div><span class="m-k">Rust Functions</span><span class="m-v">{ae_total}</span></div>'
            f'<div><span class="m-k">Ready</span><span class="m-v {"text-ok" if ae_ready else ""}">{ae_ready}</span></div>'
            f'<div><span class="m-k">Refactorable</span><span class="m-v {"text-warn" if ae_refac else ""}">{ae_refac}</span></div>'
            f'<div><span class="m-k">Incompatible</span><span class="m-v">{ae_incomp}</span></div>'
            "</div>"
            f"{ready_html}"
            f"{refac_html}"
            "</div>"
        )

    spec_html = ""
    if inferred_spec:
        spec_src = str(audit_report.get("spec_source", "inferred_from_code"))
        spec_lis = "".join(f"<li>{_e(item)}</li>" for item in inferred_spec)
        spec_html = (
            '<details class="spec-details">'
            f'<summary>Protocol Specification Context ({_e(spec_src)} · {len(inferred_spec)} items)</summary>'
            f'<ul class="spec-list">{spec_lis}</ul>'
            "</details>"
        )

    # Number sections cleanly depending on which optional sections are present
    sections: List[str] = []
    nav_links: List[Tuple[str, str]] = [("executive-summary", "Executive Summary")]
    sec_idx = 2

    raw_langs = [str(x).lower() for x in (target.get("languages") or ["rust"])]
    surface_ixs = (surface.get("instructions") or []) if isinstance(surface, dict) else []
    if isinstance(surface, dict) and surface and ("rust" in raw_langs or bool(surface_ixs)):
        sections.append(_render_attack_surface_section(surface))
        nav_links.append(("attack-surface", "Attack Surface"))
        sec_idx += 1

    wg = audit_report.get("workspace_graph")
    if isinstance(wg, dict) and (
        wg.get("cross_file_edges")
        or wg.get("shared_state_accounts")
        or wg.get("pda_namespaces")
    ):
        sections.append(_render_workspace_graph_section(wg, f"{sec_idx:02d}"))
        nav_links.append(("workspace-graph", "Workspace Graph"))
        sec_idx += 1

    matched_exploits = [
        e for e in (audit_report.get("matched_exploits") or []) if isinstance(e, dict)
    ]
    if matched_exploits:
        sections.append(_render_exploit_intelligence_section(matched_exploits, f"{sec_idx:02d}"))
        nav_links.append(("exploit-intelligence", f"Exploit Intel ({len(matched_exploits)})"))
        sec_idx += 1

    inline_contracts = [
        c for c in (audit_report.get("contracts") or []) if isinstance(c, dict)
    ]
    if inline_contracts:
        sections.append(_render_inline_contracts_section(inline_contracts, f"{sec_idx:02d}"))
        nav_links.append(("inline-contracts", f"Contracts ({len(inline_contracts)})"))
        sec_idx += 1

    sections.append(_render_findings_section(findings, by_sev, f"{sec_idx:02d}"))
    nav_links.append(("findings", f"Findings ({len(findings)})"))
    sec_idx += 1

    if isinstance(roadmap, dict) and roadmap:
        sections.append(_render_roadmap_section(roadmap, f"{sec_idx:02d}"))
        nav_links.append(("remediation-roadmap", "Remediation Roadmap"))
        sec_idx += 1

    if fv_proposal is not None:
        sections.append(
            _render_fv_proposal_section(
                fv_proposal, f"{sec_idx:02d}", languages=raw_langs
            )
        )
        nav_links.append(("fv-proposal", "Lean 4 Plan"))
        sec_idx += 1

    if verify_result is not None:
        sections.append(_render_verify_section(verify_result, f"{sec_idx:02d}"))
        nav_links.append(("lean-verification", "Lean 4 Results"))
        sec_idx += 1

    effective_poc = poc_suite if poc_suite is not None else audit_report.get("poc_suite")
    if isinstance(effective_poc, dict) and effective_poc.get("pocs"):
        sections.append(_render_poc_suite_section(effective_poc, f"{sec_idx:02d}"))
        nav_links.append(("exploit-pocs", f"Exploit PoCs ({len(effective_poc.get('pocs') or [])})"))
        sec_idx += 1

    nav_html = "".join(
        f'<a class="nav-link" href="#{_e(anchor)}">{_e(label)}</a>' for anchor, label in nav_links
    )

    not_claimed_chips = "".join(
        f'<span class="chip chip-muted mono">{_e(x)}</span>' for x in not_claimed
    )

    commit_row = (
        f'<div class="meta-item"><span class="meta-k">Commit SHA</span>'
        f'<span class="meta-v mono">{_e(commit_sha)}</span></div>'
        if commit_sha
        else ""
    )
    framework_row = (
        f'<div class="meta-item"><span class="meta-k">Framework</span>'
        f'<span class="meta-v mono">{_e(framework_label)}</span></div>'
        if framework_label and framework_label not in ("Rust",)
        else ""
    )

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'">
<title>LEAN CAT Security Audit Dossier — {_e(target_name)}</title>
<style>
:root {{
  --bg: #0a0e17;
  --surface: #111827;
  --surface-2: #161f32;
  --border: #243044;
  --border-strong: #334155;
  --text: #e5edf8;
  --muted: #94a3b8;
  --subtle: #64748b;
  --accent: #38bdf8;
  --lean: #818cf8;
  --crit: #ef4444;
  --high: #f97316;
  --med: #eab308;
  --low: #38bdf8;
  --info: #94a3b8;
  --ok: #10b981;
  --font-sans: -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
  --font-mono: "JetBrains Mono", "SFMono-Regular", ui-monospace, Menlo, Monaco, Consolas, monospace;
}}
* {{ box-sizing: border-box; }}
html {{ scroll-behavior: smooth; }}
body {{
  margin: 0;
  background: var(--bg);
  color: var(--text);
  font-family: var(--font-sans);
  font-size: 14px;
  line-height: 1.55;
  -webkit-font-smoothing: antialiased;
}}
a {{ color: var(--accent); text-decoration: none; }}
a:hover {{ text-decoration: underline; }}
.mono {{ font-family: var(--font-mono); }}
.strong {{ font-weight: 600; color: #f8fafc; }}
.muted {{ color: var(--muted); }}
.text-ok {{ color: var(--ok); }}
.text-warn {{ color: var(--med); }}
.text-bad {{ color: var(--crit); }}

.page {{
  max-width: 1180px;
  margin: 0 auto;
  padding: 28px 20px 64px;
}}

/* Header */
.dossier-header {{
  background: linear-gradient(135deg, #111827 0%, #0f172a 60%, #171f36 100%);
  border: 1px solid var(--border-strong);
  border-radius: 14px;
  padding: 26px 28px;
  margin-bottom: 18px;
  box-shadow: 0 18px 40px rgba(0, 0, 0, 0.35);
}}
.header-top {{
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: flex-start;
  gap: 20px;
  padding-bottom: 20px;
  border-bottom: 1px solid var(--border);
}}
.brand-row {{
  display: flex;
  align-items: center;
  gap: 10px;
  margin-bottom: 8px;
}}
.brand-mark {{
  display: inline-flex;
  align-items: center;
  gap: 8px;
  font-weight: 800;
  letter-spacing: 0.14em;
  font-size: 13px;
  color: #f8fafc;
  background: rgba(56, 189, 248, 0.12);
  border: 1px solid rgba(56, 189, 248, 0.35);
  padding: 4px 10px;
  border-radius: 6px;
}}
.version-tag {{
  font-size: 11px;
  color: var(--muted);
  border: 1px solid var(--border);
  padding: 3px 8px;
  border-radius: 999px;
}}
.dossier-title {{
  margin: 4px 0 4px;
  font-size: 24px;
  font-weight: 700;
  letter-spacing: -0.02em;
  color: #ffffff;
}}
.dossier-sub {{
  margin: 0;
  color: var(--muted);
  font-size: 13px;
}}

/* Readiness Badge Card */
.readiness-card {{
  min-width: 280px;
  max-width: 360px;
  background: rgba(10, 14, 23, 0.72);
  border: 1px solid var(--border-strong);
  border-radius: 12px;
  padding: 14px 16px;
}}
.readiness-block {{ border-color: rgba(239, 68, 68, 0.55); background: rgba(239, 68, 68, 0.08); }}
.readiness-remediate {{ border-color: rgba(249, 115, 22, 0.55); background: rgba(249, 115, 22, 0.08); }}
.readiness-conditional {{ border-color: rgba(56, 189, 248, 0.5); background: rgba(56, 189, 248, 0.08); }}
.readiness-pass {{ border-color: rgba(16, 185, 129, 0.55); background: rgba(16, 185, 129, 0.08); }}
.readiness-top {{
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  margin-bottom: 10px;
}}
.readiness-kicker {{
  font-size: 10px;
  text-transform: uppercase;
  letter-spacing: 0.12em;
  color: var(--muted);
}}
.readiness-badge {{
  display: inline-block;
  font-weight: 800;
  font-size: 12px;
  letter-spacing: 0.06em;
  padding: 4px 10px;
  border-radius: 6px;
}}
.badge-block {{ background: rgba(239, 68, 68, 0.22); color: #fecaca; border: 1px solid rgba(239, 68, 68, 0.6); }}
.badge-remediate {{ background: rgba(249, 115, 22, 0.22); color: #fed7aa; border: 1px solid rgba(249, 115, 22, 0.6); }}
.badge-conditional {{ background: rgba(56, 189, 248, 0.2); color: #bae6fd; border: 1px solid rgba(56, 189, 248, 0.55); }}
.badge-pass {{ background: rgba(16, 185, 129, 0.2); color: #a7f3d0; border: 1px solid rgba(16, 185, 129, 0.6); }}

.risk-row {{
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  margin-bottom: 6px;
}}
.risk-label {{ font-size: 12px; color: var(--muted); }}
.risk-score {{ font-size: 18px; font-weight: 700; color: #f8fafc; }}
.risk-bar {{
  height: 7px;
  background: rgba(148, 163, 184, 0.18);
  border-radius: 999px;
  overflow: hidden;
  margin-bottom: 8px;
}}
.risk-fill {{ height: 100%; border-radius: 999px; }}
.fill-block {{ background: linear-gradient(90deg, #f97316, #ef4444); }}
.fill-remediate {{ background: linear-gradient(90deg, #eab308, #f97316); }}
.fill-conditional {{ background: linear-gradient(90deg, #38bdf8, #818cf8); }}
.fill-pass {{ background: linear-gradient(90deg, #10b981, #34d399); }}
.readiness-rationale {{ font-size: 12px; color: #cbd5e1; margin: 0; }}

/* Metadata Grid */
.meta-grid {{
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(210px, 1fr));
  gap: 12px 18px;
  padding-top: 18px;
}}
.meta-item {{ display: flex; flex-direction: column; gap: 2px; min-width: 0; }}
.meta-k {{
  font-size: 11px;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: var(--subtle);
}}
.meta-v {{
  font-size: 13px;
  color: #e2e8f0;
  overflow-wrap: anywhere;
}}

/* Sticky Section Nav */
.toc-nav {{
  display: flex;
  flex-wrap: wrap;
  gap: 8px;
  margin-bottom: 22px;
  padding: 10px 14px;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 10px;
}}
.nav-link {{
  font-size: 12px;
  font-weight: 600;
  color: var(--muted);
  padding: 4px 10px;
  border-radius: 6px;
  border: 1px solid transparent;
}}
.nav-link:hover {{
  color: #f8fafc;
  background: var(--surface-2);
  border-color: var(--border);
  text-decoration: none;
}}

/* Sections */
.dossier-section {{
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 14px;
  padding: 22px 24px;
  margin-bottom: 20px;
}}
.section-head {{
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  justify-content: space-between;
  gap: 10px;
  padding-bottom: 14px;
  margin-bottom: 18px;
  border-bottom: 1px solid var(--border);
}}
.section-head h2 {{
  margin: 0;
  font-size: 17px;
  font-weight: 700;
  color: #f8fafc;
  display: flex;
  align-items: center;
  gap: 10px;
}}
.sec-num {{
  font-family: var(--font-mono);
  font-size: 12px;
  color: var(--accent);
  background: rgba(56, 189, 248, 0.12);
  border: 1px solid rgba(56, 189, 248, 0.3);
  padding: 2px 7px;
  border-radius: 5px;
}}
.sec-meta {{ font-size: 12px; color: var(--muted); }}
.subsection-title {{
  margin: 20px 0 10px;
  font-size: 13px;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: var(--muted);
}}

/* KPI Grids */
.kpi-grid {{
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(125px, 1fr));
  gap: 10px;
  margin-bottom: 16px;
}}
.kpi-grid-4 {{ grid-template-columns: repeat(auto-fit, minmax(180px, 1fr)); }}
.kpi-card {{
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 12px 14px;
}}
.kpi-val {{ font-size: 24px; font-weight: 700; line-height: 1.15; color: #f8fafc; }}
.kpi-lbl {{ font-size: 11px; text-transform: uppercase; letter-spacing: 0.08em; color: var(--muted); margin-top: 4px; }}
.kpi-crit {{ border-top: 3px solid var(--crit); }}
.kpi-high {{ border-top: 3px solid var(--high); }}
.kpi-med {{ border-top: 3px solid var(--med); }}
.kpi-low {{ border-top: 3px solid var(--low); }}
.kpi-info {{ border-top: 3px solid var(--info); }}
.kpi-lean {{ border-top: 3px solid var(--lean); }}
.kpi-alert {{ border-color: rgba(239, 68, 68, 0.55); background: rgba(239, 68, 68, 0.09); }}

/* Subpanels */
.subpanel {{
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 14px 16px;
  margin-top: 12px;
}}
.subpanel-title {{
  font-size: 12px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: #cbd5e1;
  margin-bottom: 10px;
}}
.metric-inline-grid {{
  display: flex;
  flex-wrap: wrap;
  gap: 14px 26px;
}}
.metric-inline-grid > div {{ display: flex; flex-direction: column; }}
.m-k {{ font-size: 11px; color: var(--subtle); text-transform: uppercase; letter-spacing: 0.06em; }}
.m-v {{ font-size: 14px; font-weight: 600; color: #f1f5f9; }}

.spec-details {{
  margin-top: 14px;
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 10px 14px;
}}
.spec-details summary {{
  cursor: pointer;
  font-weight: 600;
  color: #cbd5e1;
  font-size: 13px;
}}
.spec-list {{ margin: 10px 0 4px 18px; padding: 0; color: var(--muted); }}
.spec-list li {{ margin-bottom: 4px; }}

/* Tables */
.table-wrap {{ overflow-x: auto; border: 1px solid var(--border); border-radius: 10px; }}
.data-table {{
  width: 100%;
  border-collapse: collapse;
  font-size: 13px;
  text-align: left;
}}
.data-table th {{
  background: #0f1625;
  color: var(--muted);
  font-size: 11px;
  text-transform: uppercase;
  letter-spacing: 0.07em;
  padding: 10px 12px;
  border-bottom: 1px solid var(--border);
  white-space: nowrap;
}}
.data-table td {{
  padding: 10px 12px;
  border-bottom: 1px solid rgba(36, 48, 68, 0.65);
  vertical-align: top;
}}
.data-table tr:last-child td {{ border-bottom: none; }}
.sub-loc {{ font-size: 11px; color: var(--subtle); margin-top: 2px; }}

/* Badges & Chips */
.sev-badge {{
  display: inline-block;
  font-size: 11px;
  font-weight: 700;
  letter-spacing: 0.05em;
  padding: 2px 8px;
  border-radius: 5px;
  white-space: nowrap;
}}
.sev-critical {{ background: rgba(239, 68, 68, 0.2); color: #fca5a5; border: 1px solid rgba(239, 68, 68, 0.55); }}
.sev-high {{ background: rgba(249, 115, 22, 0.2); color: #fdba74; border: 1px solid rgba(249, 115, 22, 0.55); }}
.sev-medium {{ background: rgba(234, 179, 8, 0.18); color: #fde047; border: 1px solid rgba(234, 179, 8, 0.5); }}
.sev-low {{ background: rgba(56, 189, 248, 0.18); color: #7dd3fc; border: 1px solid rgba(56, 189, 248, 0.45); }}
.sev-info {{ background: rgba(148, 163, 184, 0.16); color: #cbd5e1; border: 1px solid rgba(148, 163, 184, 0.4); }}

.fv-badge {{
  display: inline-block;
  font-size: 10px;
  font-weight: 700;
  letter-spacing: 0.06em;
  padding: 2px 7px;
  border-radius: 5px;
  white-space: nowrap;
}}
.fv-lean {{ background: rgba(129, 140, 248, 0.2); color: #c7d2fe; border: 1px solid rgba(129, 140, 248, 0.55); }}
.fv-patch {{ background: rgba(148, 163, 184, 0.14); color: #cbd5e1; border: 1px solid rgba(148, 163, 184, 0.35); }}

.chip {{
  display: inline-block;
  font-family: var(--font-mono);
  font-size: 11px;
  padding: 2px 7px;
  margin: 1px 2px 1px 0;
  border-radius: 5px;
  background: rgba(148, 163, 184, 0.12);
  color: #e2e8f0;
  border: 1px solid rgba(148, 163, 184, 0.22);
}}
.chip-muted {{ color: var(--subtle); background: transparent; border-color: var(--border); }}
.chip-warn {{ color: #fecaca; background: rgba(239, 68, 68, 0.18); border-color: rgba(239, 68, 68, 0.5); font-weight: 700; }}
.chip-link {{ color: #7dd3fc; background: rgba(56, 189, 248, 0.14); border-color: rgba(56, 189, 248, 0.4); }}
.chip-row {{ display: flex; flex-wrap: wrap; gap: 6px; margin-top: 8px; }}

.pill {{
  display: inline-block;
  font-size: 11px;
  font-weight: 600;
  padding: 2px 8px;
  border-radius: 999px;
}}
.pill-ok {{ background: rgba(16, 185, 129, 0.18); color: #6ee7b7; border: 1px solid rgba(16, 185, 129, 0.5); }}
.pill-lean {{ background: rgba(129, 140, 248, 0.2); color: #c7d2fe; border: 1px solid rgba(129, 140, 248, 0.5); }}
.pill-priority {{ background: rgba(56, 189, 248, 0.15); color: #bae6fd; border: 1px solid rgba(56, 189, 248, 0.4); }}

.axiom-badge {{
  display: inline-block;
  font-size: 11px;
  padding: 2px 7px;
  margin: 1px 3px 1px 0;
  border-radius: 5px;
}}
.axiom-clean {{ background: rgba(16, 185, 129, 0.18); color: #6ee7b7; border: 1px solid rgba(16, 185, 129, 0.45); }}
.axiom-std {{ background: rgba(56, 189, 248, 0.14); color: #bae6fd; border: 1px solid rgba(56, 189, 248, 0.35); }}
.axiom-warn {{ background: rgba(239, 68, 68, 0.2); color: #fecaca; border: 1px solid rgba(239, 68, 68, 0.55); font-weight: 700; }}

/* Findings Filter Toolbar */
.findings-toolbar {{
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
  margin-bottom: 10px;
}}
.filter-group {{ display: flex; flex-wrap: wrap; gap: 6px; }}
.filter-pill {{
  appearance: none;
  background: var(--surface-2);
  color: var(--muted);
  border: 1px solid var(--border);
  border-radius: 999px;
  padding: 5px 11px;
  font-size: 12px;
  font-weight: 600;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 6px;
}}
.filter-pill:hover {{ border-color: var(--border-strong); color: #f8fafc; }}
.filter-pill.is-active {{
  background: rgba(56, 189, 248, 0.18);
  border-color: rgba(56, 189, 248, 0.65);
  color: #f8fafc;
}}
.pill-count {{
  font-family: var(--font-mono);
  font-size: 11px;
  background: rgba(15, 23, 42, 0.7);
  padding: 1px 6px;
  border-radius: 999px;
}}
.search-controls {{
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px;
  flex: 1;
  justify-content: flex-end;
  min-width: 240px;
}}
.search-input {{
  background: #0b1120;
  border: 1px solid var(--border-strong);
  color: var(--text);
  border-radius: 8px;
  padding: 6px 12px;
  font-size: 13px;
  min-width: 220px;
  flex: 1;
  max-width: 340px;
}}
.search-input:focus {{ outline: 2px solid rgba(56, 189, 248, 0.45); border-color: var(--accent); }}
.ctrl-btn {{
  background: var(--surface-2);
  border: 1px solid var(--border);
  color: var(--muted);
  border-radius: 7px;
  padding: 6px 10px;
  font-size: 12px;
  cursor: pointer;
}}
.ctrl-btn:hover {{ color: #f8fafc; border-color: var(--border-strong); }}
.filter-status {{ font-size: 12px; color: var(--subtle); margin-bottom: 14px; }}

/* Finding Cards */
.findings-list {{ display: flex; flex-direction: column; gap: 12px; }}
.finding-card, .poc-card {{
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-left: 4px solid var(--border-strong);
  border-radius: 10px;
  overflow: hidden;
}}
.finding-critical {{ border-left-color: var(--crit); }}
.finding-high {{ border-left-color: var(--high); }}
.finding-medium {{ border-left-color: var(--med); }}
.finding-low {{ border-left-color: var(--low); }}
.finding-info {{ border-left-color: var(--info); }}

.finding-summary {{
  list-style: none;
  cursor: pointer;
  padding: 14px 16px;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  background: rgba(15, 23, 42, 0.55);
}}
.finding-summary::-webkit-details-marker {{ display: none; }}
.finding-summary-left, .finding-summary-right {{
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px;
}}
.finding-id {{ font-weight: 700; color: var(--accent); font-size: 13px; }}
.finding-title {{ font-weight: 600; color: #f8fafc; font-size: 14px; }}
.rule-pill {{
  font-size: 11px;
  padding: 2px 7px;
  border-radius: 5px;
  background: rgba(15, 23, 42, 0.85);
  border: 1px solid var(--border);
  color: #cbd5e1;
}}
.cat-pill {{ font-size: 11px; color: var(--muted); }}
.chevron {{ color: var(--subtle); font-size: 12px; transition: transform 0.15s ease; }}
.finding-card:not([open]) .chevron, .poc-card:not([open]) .chevron {{ transform: rotate(-90deg); }}

.finding-body {{ padding: 14px 18px 18px; border-top: 1px solid var(--border); }}
.finding-meta-row {{
  display: flex;
  flex-wrap: wrap;
  gap: 8px 14px;
  margin-bottom: 12px;
  font-size: 12px;
  color: var(--muted);
}}
.detail-grid {{
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
  gap: 12px;
}}
.detail-block {{
  margin-bottom: 12px;
  padding: 10px 12px;
  border-radius: 8px;
  background: rgba(10, 14, 23, 0.55);
  border: 1px solid rgba(36, 48, 68, 0.8);
}}
.detail-block p {{ margin: 4px 0 0; color: #dce6f5; }}
.detail-label {{
  font-size: 11px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: var(--muted);
}}
.callout-attack {{ border-left: 3px solid var(--high); background: rgba(249, 115, 22, 0.06); }}
.callout-fix {{ border-left: 3px solid var(--ok); background: rgba(16, 185, 129, 0.07); }}
.callout-fv {{ border-left: 3px solid var(--lean); background: rgba(129, 140, 248, 0.07); }}
.callout-skeptic {{ border-left: 3px solid var(--accent); background: rgba(56, 189, 248, 0.06); }}

.evidence-list {{ display: flex; flex-direction: column; gap: 8px; margin-top: 8px; }}
.evidence-item {{
  background: #070b14;
  border: 1px solid var(--border);
  border-radius: 7px;
  overflow: hidden;
}}
.evidence-loc {{
  font-size: 11px;
  color: #7dd3fc;
  padding: 5px 10px;
  background: rgba(30, 41, 59, 0.65);
  border-bottom: 1px solid var(--border);
}}
.code-snip {{
  margin: 0;
  padding: 9px 12px;
  overflow-x: auto;
  font-family: var(--font-mono);
  font-size: 12px;
  line-height: 1.5;
  color: #e2e8f0;
  background: #070b14;
}}

/* Remediation Roadmap */
.roadmap-grid {{
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
  gap: 14px;
}}
.roadmap-card {{
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-top: 3px solid var(--border-strong);
  border-radius: 10px;
  padding: 14px 16px;
}}
.roadmap-p0 {{ border-top-color: var(--crit); }}
.roadmap-p1 {{ border-top-color: var(--med); }}
.roadmap-p2 {{ border-top-color: var(--low); }}
.roadmap-head {{
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 8px;
}}
.roadmap-tier {{ font-weight: 700; font-size: 14px; color: #f8fafc; }}
.roadmap-desc {{ margin: 4px 0 12px; font-size: 12px; color: var(--muted); }}
.roadmap-list {{ list-style: none; margin: 0; padding: 0; display: flex; flex-direction: column; gap: 10px; }}
.roadmap-item {{
  background: rgba(10, 14, 23, 0.55);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 10px 12px;
}}
.roadmap-item-top {{ display: flex; flex-wrap: wrap; align-items: center; gap: 6px; margin-bottom: 5px; }}
.roadmap-title {{ font-weight: 600; color: #f1f5f9; font-size: 13px; }}
.roadmap-action {{ font-size: 12px; color: var(--muted); margin-top: 4px; }}
.roadmap-empty {{ font-size: 12px; color: var(--subtle); font-style: italic; }}

/* Lean 4 FV Plan & Verify */
.fv-grid {{ display: flex; flex-direction: column; gap: 14px; }}
.fv-card {{
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-left: 4px solid var(--lean);
  border-radius: 10px;
  padding: 16px 18px;
}}
.fv-card-head {{
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 10px;
  margin-bottom: 10px;
}}
.fv-card-title-wrap {{ display: flex; flex-wrap: wrap; align-items: center; gap: 8px; }}
.fv-id {{ font-weight: 700; color: #c7d2fe; }}
.fv-title {{ font-weight: 700; color: #f8fafc; font-size: 14px; }}
.fv-linked {{ font-size: 12px; color: var(--muted); margin-bottom: 12px; }}
.assumption-list {{ margin: 6px 0 0 18px; padding: 0; color: #cbd5e1; }}
.assumption-list li {{ margin-bottom: 3px; }}

.meta-strip {{
  display: flex;
  flex-wrap: wrap;
  gap: 10px;
  margin-bottom: 14px;
}}
.meta-pill {{
  background: var(--surface-2);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 7px 12px;
  display: flex;
  flex-direction: column;
}}
.verify-conclusion {{ margin-left: 6px; color: #e2e8f0; }}

.scope-box {{
  margin-top: 16px;
  padding: 14px 16px;
  border-radius: 10px;
  background: rgba(234, 179, 8, 0.06);
  border: 1px solid rgba(234, 179, 8, 0.35);
}}
.scope-title {{
  font-size: 12px;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: #fde047;
  margin-bottom: 6px;
}}
.scope-box p {{ margin: 0; font-size: 13px; color: #cbd5e1; }}

.empty-box {{
  padding: 18px;
  border-radius: 10px;
  background: var(--surface-2);
  border: 1px dashed var(--border-strong);
  color: var(--muted);
  text-align: center;
}}
.empty-clean {{
  border-style: solid;
  border-color: rgba(16, 185, 129, 0.45);
  background: rgba(16, 185, 129, 0.08);
  color: #a7f3d0;
}}

.dossier-footer {{
  margin-top: 28px;
  padding: 18px 22px;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 12px;
  font-size: 12px;
  color: var(--muted);
}}
.footer-row {{
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  gap: 10px;
  margin-bottom: 10px;
}}

@media print {{
  body {{ background: #ffffff; color: #0f172a; }}
  .toc-nav, .findings-toolbar, .filter-status {{ display: none !important; }}
  .dossier-header, .dossier-section, .finding-card, .poc-card, .fv-card, .roadmap-card, .subpanel, .dossier-footer {{
    background: #ffffff !important;
    color: #0f172a !important;
    border-color: #cbd5e1 !important;
    box-shadow: none !important;
  }}
  .dossier-title, .section-head h2, .finding-title, .strong, .kpi-val, .m-v, .fv-title, .roadmap-title {{
    color: #0f172a !important;
  }}
  .detail-block, .code-snip {{
    background: #f8fafc !important;
    color: #0f172a !important;
    border-color: #cbd5e1 !important;
  }}
}}
</style>
</head>
<body>
<div class="page">
  <header class="dossier-header">
    <div class="header-top">
      <div>
        <div class="brand-row">
          <span class="brand-mark">LEAN CAT</span>
          <span class="version-tag mono">v{_e(__version__)} · {_e(stack_label)}</span>
        </div>
        <h1 class="dossier-title">{_e(target_name)}</h1>
        <p class="dossier-sub">Security Audit &amp; Formal Verification Dossier · Scope: <span class="mono">{_e(scope)}</span></p>
      </div>
      <div class="readiness-card readiness-{_e(grade_cls)}">
        <div class="readiness-top">
          <span class="readiness-kicker">Audit Readiness</span>
          <span class="readiness-badge badge-{_e(grade_cls)}" data-readiness-grade="{_e(grade)}">{_e(grade)}</span>
        </div>
        <div class="risk-row">
          <span class="risk-label">Composite Risk Score</span>
          <span class="risk-score mono">{risk_score}<span class="muted"> / 100</span></span>
        </div>
        <div class="risk-bar" role="progressbar" aria-valuenow="{risk_score}" aria-valuemin="0" aria-valuemax="100">
          <div class="risk-fill fill-{_e(grade_cls)}" style="width: {risk_score}%"></div>
        </div>
        <p class="readiness-rationale">{_e(rationale or grade_label)}</p>
      </div>
    </div>
    <div class="meta-grid">
      <div class="meta-item"><span class="meta-k">Target</span><span class="meta-v mono">{_e(target_name)} ({_e(source_kind)})</span></div>
      {framework_row}
      <div class="meta-item"><span class="meta-k">Origin</span><span class="meta-v mono">{_e(origin)}</span></div>
      {commit_row}
      <div class="meta-item"><span class="meta-k">Audit Digest</span><span class="meta-v mono">{_e(audit_digest)}</span></div>
      <div class="meta-item"><span class="meta-k">Files Audited</span><span class="meta-v mono">{len(source_hashes)}</span></div>
      <div class="meta-item"><span class="meta-k">Analysis Mode</span><span class="meta-v">{_e(llm_mode)}</span></div>
    </div>
  </header>

  <nav class="toc-nav" aria-label="Report sections">{nav_html}</nav>

  <section id="executive-summary" class="dossier-section">
    <div class="section-head">
      <h2><span class="sec-num">01</span> Executive Summary</h2>
      <span class="sec-meta">Deterministic IR analysis &amp; formal verification triage</span>
    </div>
    <div class="kpi-grid">
      <div class="kpi-card kpi-crit"><div class="kpi-val">{int(by_sev.get('critical', 0) or 0)}</div><div class="kpi-lbl">Critical</div></div>
      <div class="kpi-card kpi-high"><div class="kpi-val">{int(by_sev.get('high', 0) or 0)}</div><div class="kpi-lbl">High</div></div>
      <div class="kpi-card kpi-med"><div class="kpi-val">{int(by_sev.get('medium', 0) or 0)}</div><div class="kpi-lbl">Medium</div></div>
      <div class="kpi-card kpi-low"><div class="kpi-val">{int(by_sev.get('low', 0) or 0)}</div><div class="kpi-lbl">Low</div></div>
      <div class="kpi-card kpi-info"><div class="kpi-val">{int(by_sev.get('info', 0) or 0)}</div><div class="kpi-lbl">Info</div></div>
      <div class="kpi-card"><div class="kpi-val">{int(summary.get('total_findings', len(findings)) or 0)}</div><div class="kpi-lbl">Total Findings</div></div>
      <div class="kpi-card kpi-lean"><div class="kpi-val">{int(summary.get('recommended_for_lean', 0) or 0)}</div><div class="kpi-lbl">Findings Flagged for Lean 4</div></div>
    </div>
    {lean_card}
    {rootbit_card}
    {rattle_card}
    {aeneas_card}
    {llm_card}
    {spec_html}
  </section>

  {"".join(sections)}

  <footer class="dossier-footer">
    <div class="footer-row">
      <span><strong>LEAN CAT</strong> v{_e(__version__)} · Self-contained offline security audit dossier</span>
      <span class="mono">audit_sha256: {_e(audit_digest)}</span>
    </div>
    <div><strong>Explicitly Not Claimed:</strong></div>
    <div class="chip-row">{not_claimed_chips or '<span class="chip chip-muted">formal_proof_of_correctness</span>'}</div>
  </footer>
</div>

<script>
(function () {{
  var activeSeverity = "all";
  var pills = Array.prototype.slice.call(document.querySelectorAll(".filter-pill"));
  var cards = Array.prototype.slice.call(document.querySelectorAll(".finding-card"));
  var searchInput = document.getElementById("finding-search");
  var statusEl = document.getElementById("filter-status");
  var emptyEl = document.getElementById("no-filter-matches");
  var expandBtn = document.getElementById("btn-expand-all");
  var collapseBtn = document.getElementById("btn-collapse-all");

  function applyFilters() {{
    var query = searchInput ? searchInput.value.trim().toLowerCase() : "";
    var visible = 0;
    cards.forEach(function (card) {{
      var sev = card.getAttribute("data-severity") || "";
      var hay = card.getAttribute("data-search") || "";
      var matchSev = activeSeverity === "all" || sev === activeSeverity;
      var matchQuery = !query || hay.indexOf(query) !== -1;
      var show = matchSev && matchQuery;
      card.hidden = !show;
      if (show) {{ visible += 1; }}
    }});
    if (statusEl) {{
      statusEl.textContent = "Showing " + visible + " of " + cards.length + " finding(s)";
    }}
    if (emptyEl) {{
      emptyEl.hidden = visible > 0 || cards.length === 0;
    }}
  }}

  pills.forEach(function (pill) {{
    pill.addEventListener("click", function () {{
      activeSeverity = pill.getAttribute("data-filter") || "all";
      pills.forEach(function (p) {{
        var isCurrent = p === pill;
        p.classList.toggle("is-active", isCurrent);
        p.setAttribute("aria-pressed", isCurrent ? "true" : "false");
      }});
      applyFilters();
    }});
  }});

  if (searchInput) {{
    searchInput.addEventListener("input", applyFilters);
  }}
  if (expandBtn) {{
    expandBtn.addEventListener("click", function () {{
      cards.forEach(function (card) {{
        if (!card.hidden) {{ card.open = true; }}
      }});
    }});
  }}
  if (collapseBtn) {{
    collapseBtn.addEventListener("click", function () {{
      cards.forEach(function (card) {{
        if (!card.hidden) {{ card.open = false; }}
      }});
    }});
  }}
}})();
</script>
</body>
</html>
"""
