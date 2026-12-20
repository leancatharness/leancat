"""Terminal, Markdown, and SARIF 2.1.0 report renderers for LEAN CAT."""
from __future__ import annotations

import hashlib
import re
import unicodedata
from typing import Any, Dict, List, Optional, Sequence

from leancat import __version__
from leancat.html_report import resolve_framework_label, resolve_readiness
from leancat.terminal_ui import View, safe
from leancat.verdict import classify_verdict

SEV_TONES = {
    "critical": "red",
    "high": "red",
    "medium": "amber",
    "low": "blue",
    "info": "gray",
}

READINESS_TONES = {
    "BLOCK_MAINNET": "red",
    "NEEDS_REMEDIATION": "amber",
    "CONDITIONAL_PASS": "blue",
    "PASS_STATIC_GATE": "green",
}

SARIF_LEVELS = {
    "critical": "error",
    "high": "error",
    "medium": "warning",
    "low": "note",
    "info": "note",
}


_ANSI_ESCAPE_RE = re.compile(
    r"\x1b(?:"
    r"\[[0-9;?]*[ -/]*[@-~]"
    r"|\][^\x07\x1b]*(?:\x07|\x1b\\)"
    r"|[PX^_][^\x1b]*\x1b\\"
    r"|[@-Z\\-_]"
    r")|\x9b[0-9;?]*[ -/]*[@-~]"
)


def _strip_ansi_and_controls(value: Any, *, preserve_ws: bool = False) -> str:
    """Strip ANSI CSI/OSC escape sequences and Unicode Cc/Cf control & bidi chars."""
    text = _ANSI_ESCAPE_RE.sub("", str(value or ""))
    if preserve_ws:
        text = text.replace("\r\n", "\n").replace("\r", "\n")
        return "".join(
            ch
            for ch in text
            if ch in ("\n", "\t") or unicodedata.category(ch) not in ("Cc", "Cf")
        )
    out: List[str] = []
    for ch in text:
        cat = unicodedata.category(ch)
        if cat == "Cf":
            continue
        if cat == "Cc":
            if ch in ("\r", "\n", "\t"):
                out.append(" ")
            continue
        out.append(ch)
    return "".join(out).strip()


def _strip_md_controls(value: Any) -> str:
    """Strip ANSI escapes and replace Cc/Cf control and bidi characters safely for Markdown."""
    return _strip_ansi_and_controls(value, preserve_ws=False)


def _md_prose(value: Any) -> str:
    """Neutralize raw HTML angle brackets and control chars in untrusted Markdown prose."""
    return _strip_md_controls(value).replace("<", "&lt;").replace(">", "&gt;")


def _md_code(value: Any, *, table_cell: bool = False) -> str:
    """Wrap untrusted text in a CommonMark dynamic backtick code span."""
    s = _strip_md_controls(value)
    if table_cell:
        s = s.replace("|", "\\|")
    max_run = max((len(m.group(0)) for m in re.finditer(r"`+", s)), default=0)
    fence = "`" * (max_run + 1)
    if s and (s.startswith("`") or s.endswith("`") or (s.startswith(" ") and s.endswith(" ") and s.strip())):
        return f"{fence} {s} {fence}"
    return f"{fence}{s}{fence}"


def _md_cell(value: Any) -> str:
    """Sanitize text for safe inclusion in a Markdown table cell."""
    return _md_prose(value).replace("|", "\\|")


def _md_fence_block(code: str, lang: str = "rust") -> str:
    """Wrap code in a CommonMark fenced block with a dynamic backtick fence."""
    text = _strip_ansi_and_controls(code, preserve_ws=True).rstrip("\n")
    safe_lang = re.sub(r"[^A-Za-z0-9_+-]", "", _strip_ansi_and_controls(lang, preserve_ws=False))
    max_run = max((len(m.group(0)) for m in re.finditer(r"`+", text)), default=0)
    fence = "`" * max(3, max_run + 1)
    return f"{fence}{safe_lang}\n{text}\n{fence}"


NATIVE_SOLANA_RULES = frozenset({"SOL-026", "SOL-027", "SOL-028", "SOL-029", "SOL-030", "SOL-031"})
EXPLOIT_POSTMORTEM_RULES = frozenset({
    "SOL-032", "SOL-033", "SOL-034", "SOL-035", "SOL-036",
    "SOL-037", "SOL-038", "SOL-039", "SOL-040", "SOL-041",
})
CROSS_FILE_RULES = frozenset({"SOL-042", "SOL-043", "SOL-044", "SOL-045"})
ROOTBIT_RULES = frozenset({
    "RB-001", "RB-002", "RB-003", "RB-004",
    "RB-005", "RB-006", "RB-007", "RB-008",
})
RATTLE_RULES = frozenset({
    "RAT-001", "RAT-002", "RAT-003", "RAT-004",
    "RAT-005", "RAT-006", "RAT-007", "RAT-008",
})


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


def _count_field(mapping: Dict[str, Any], primary: str, fallback: str) -> int:
    val = mapping.get(primary)
    if isinstance(val, (list, tuple, set, dict)):
        return len(val)
    if val is not None:
        try:
            return int(val)
        except (TypeError, ValueError):
            pass
    fb = mapping.get(fallback)
    if isinstance(fb, (list, tuple, set, dict)):
        return len(fb)
    try:
        return int(fb or 0)
    except (TypeError, ValueError):
        return 0


def _sarif_rule_tags(rule_id: str) -> List[str]:
    upper = rule_id.upper()
    if upper.startswith("RAT-"):
        return ["solana", "rattle", "formal-verification", "security"]
    if upper.startswith("RB-"):
        return ["solana", "rootbit", "formal-verification", "security"]
    if upper.startswith("CONTRACT-"):
        return ["solana", "rust", "contract", "formal-verification", "security"]
    if upper.startswith("LEAN-"):
        return ["lean4", "formal-verification", "security"]
    if upper in CROSS_FILE_RULES:
        return ["solana", "rust", "cross-file", "security"]
    if upper in EXPLOIT_POSTMORTEM_RULES:
        return ["solana", "rust", "exploit-postmortem", "security"]
    if upper == "SOL-031":
        return ["solana", "pinocchio", "native-solana", "rust", "security"]
    if upper in NATIVE_SOLANA_RULES:
        return ["solana", "native-solana", "rust", "security"]
    return ["solana", "rust", "security"]


def _sarif_rule_help(rule_id: str, category: str) -> str:
    upper = rule_id.upper()
    if upper.startswith("RAT-"):
        return (
            f"LEAN CAT Rattle Solana security rule {rule_id} ({category}). "
            "Enforce proven requires/ensures/#[total] receipts, explicit extern/syscall account checks, "
            "non-zeroing error returns, checked arithmetic bounds, AnTT soundness hygiene, safe stack/unsafe usage, "
            "economic slippage/oracle guards, and non-vacuous preconditions."
        )
    if upper.startswith("RB-"):
        return (
            f"LEAN CAT Rootbit Solana DSL security rule {rule_id} ({category}). "
            "Enforce explicit owned, signer, checked enum, PDA/mint, close beneficiary, "
            "Token-2022 extension, oracle freshness, and Rootbit.lock integrity guards."
        )
    if upper.startswith("CONTRACT-"):
        return (
            f"LEAN CAT inline @leancat contract alignment rule {rule_id} ({category}). "
            "Align the Rust/Anchor handler's signer, authority, bounds, arithmetic, or totality implementation with its declared /// @leancat contract."
        )
    if upper.startswith("LEAN-"):
        return (
            f"LEAN CAT Lean 4 formal-verification rule {rule_id} ({category}). "
            "Review the flagged proof, axiom, or declaration to eliminate soundness or completeness gaps."
        )
    if upper in CROSS_FILE_RULES:
        return (
            f"LEAN CAT cross-file Solana workspace graph rule {rule_id} ({category}). "
            "Verify cross-module PDA seed isolation, shared-state write/pause guards, CPI helper program ID checks, and safe account closure across all files."
        )
    if upper in EXPLOIT_POSTMORTEM_RULES:
        return (
            f"LEAN CAT Solana historic exploit post-mortem rule {rule_id} ({category}). "
            "Verify the flagged pattern against real-world Sealevel exploit root causes and enforce strict sysvar, root-of-trust, oracle, CPI, or bounds validation."
        )
    if upper in NATIVE_SOLANA_RULES:
        return (
            f"LEAN CAT Native Solana / Pinocchio security rule {rule_id} ({category}). "
            "Enforce explicit signer, owner, writability, discriminator, bounds, and aliasing checks before mutating account data."
        )
    return (
        f"LEAN CAT Solana/Rust security rule {rule_id} ({category}). "
        "Review the flagged instruction, account constraint, or arithmetic path and enforce least-privilege validation."
    )


def render_sarif_report(audit_report: Dict[str, Any]) -> Dict[str, Any]:
    """Render leancat.audit.v1 findings as SARIF 2.1.0 for GitHub Code Scanning."""
    rules_list: List[Dict[str, Any]] = []
    rule_index_by_id: Dict[str, int] = {}
    results: List[Dict[str, Any]] = []

    for f in audit_report.get("findings", []):
        rule_id = _strip_ansi_and_controls(f["rule_id"])
        category = _strip_ansi_and_controls(f.get("category") or rule_id)
        if rule_id not in rule_index_by_id:
            rule_index_by_id[rule_id] = len(rules_list)
            rules_list.append({
                "id": rule_id,
                "name": category,
                "shortDescription": {"text": category},
                "help": {"text": _strip_ansi_and_controls(_sarif_rule_help(rule_id, category))},
                "properties": {"tags": _sarif_rule_tags(rule_id)},
            })

        evidence = f.get("evidence") or []
        locations: List[Dict[str, Any]] = []
        related_locations: List[Dict[str, Any]] = []

        if evidence:
            primary_ev = evidence[0]
            primary_file = _strip_ansi_and_controls(primary_ev["file"])
            primary_line = max(1, int(primary_ev["line"]))
            locations.append({
                "physicalLocation": {
                    "artifactLocation": {"uri": primary_file},
                    "region": {"startLine": primary_line},
                }
            })
            for rel_idx, ev in enumerate(evidence[1:], 1):
                rel_file = _strip_ansi_and_controls(ev["file"])
                rel_line = max(1, int(ev["line"]))
                rel_msg = _strip_ansi_and_controls(
                    ev.get("snippet") or f"Supporting evidence at {rel_file}:{rel_line}"
                )
                related_locations.append({
                    "id": rel_idx,
                    "physicalLocation": {
                        "artifactLocation": {"uri": rel_file},
                        "region": {"startLine": rel_line},
                    },
                    "message": {"text": rel_msg},
                })
        else:
            primary_file = ""
            primary_line = 0

        fp_seed = f"{rule_id}|{primary_file}|{primary_line}|{f.get('title', '')}".encode("utf-8")
        fp_hash = hashlib.sha256(fp_seed).hexdigest()[:32]

        result_entry: Dict[str, Any] = {
            "ruleId": rule_id,
            "ruleIndex": rule_index_by_id[rule_id],
            "level": SARIF_LEVELS.get(f.get("severity", "medium"), "warning"),
            "message": {
                "text": _strip_ansi_and_controls(
                    f"[{f['id']}] {f['title']} — {f['summary']} "
                    f"Recommendation: {f['recommendation']}"
                )
            },
            "locations": locations,
            "partialFingerprints": {
                "primaryLocationLineHash": fp_hash,
            },
            "properties": {
                "leancat_id": f["id"],
                "severity": f["severity"],
                "confidence": f["confidence"],
                "fv_recommendation": f["fv_recommendation"],
            },
        }
        if related_locations:
            result_entry["relatedLocations"] = related_locations
        results.append(result_entry)

    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "LEAN CAT",
                        "version": __version__,
                        "informationUri": "https://github.com/leancatharness/leancat",
                        "rules": rules_list,
                    }
                },
                "results": results,
            }
        ],
    }


def render_markdown_report(
    audit_report: Dict[str, Any],
    fv_proposal: Optional[Dict[str, Any]] = None,
    verify_result: Optional[Dict[str, Any]] = None,
    poc_suite: Optional[Dict[str, Any]] = None,
) -> str:
    """Render a client-ready Markdown Audit & Formal Verification Dossier."""
    target = audit_report["target"]
    summary = audit_report["summary"]
    by_sev = summary["by_severity"]
    llm = audit_report.get("llm") or {}
    lean_sum = audit_report.get("lean_summary") or {}
    surface = audit_report.get("attack_surface")
    roadmap = audit_report.get("remediation_roadmap")
    readiness = resolve_readiness(audit_report)

    langs = target.get("languages") or ["rust"]
    stack_label = " + ".join(str(lang).upper() for lang in langs)
    framework_label = resolve_framework_label(audit_report)
    if framework_label and framework_label not in ("Rust", "Lean 4", "Rootbit", "Rattle"):
        stack_label += f" ({framework_label.upper()})"
    if lean_sum.get("uses_lean_svm"):
        stack_label += " (LEAN-SVM SOLANA)"

    if llm.get("enabled"):
        llm_parts = [f"auditor={llm.get('provider')}/{llm.get('model')}"]
        if llm.get("skeptic_provider"):
            sk_m = llm.get("skeptic_model") or ""
            llm_parts.append(
                f"skeptic={llm.get('skeptic_provider')}/{sk_m}"
                if sk_m
                else f"skeptic={llm.get('skeptic_provider')}"
            )
        if llm.get("agentic"):
            llm_parts.append("agentic=enabled")
        llm_desc = f"enabled ({_md_prose(', '.join(llm_parts))})"
    else:
        llm_desc = "offline deterministic static pass"

    lines: List[str] = [
        "# LEAN CAT — Security Audit & Formal Verification Report",
        "",
        f"- **Target:** {_md_code(target['name'])} ({_md_code(target['source_kind'])} · {_md_code(stack_label)})",
        f"- **Origin:** {_md_code(target['origin'])}",
    ]
    if framework_label and framework_label != "Rust":
        lines.append(f"- **Framework:** {_md_code(framework_label)}")
    if target.get("commit_sha"):
        lines.append(f"- **Commit SHA:** {_md_code(target['commit_sha'])}")
    lines.extend([
        f"- **Audit Readiness:** {_md_code(readiness['grade'])} (Risk Score: **{readiness['risk_score']}/100**)",
        f"- **Audit Digest:** {_md_code(audit_report['audit_sha256'][:16])}",
        f"- **Files Audited:** {len(audit_report['source_sha256'])}",
        f"- **LLM Semantic Pass:** {llm_desc}",
        f"- **Scope:** {_md_code(audit_report['scope'])}",
        "",
        "## 1. Executive Summary",
        "",
        f"> **Readiness Verdict:** {_md_code(readiness['grade'])} · **Risk Score:** `{readiness['risk_score']}/100`"
        + (f" — {_md_prose(readiness['rationale'])}" if readiness.get("rationale") else ""),
        "",
        "| Critical | High | Medium | Low | Info | Total | Findings Flagged for Lean 4 |",
        "| :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
        f"| {by_sev.get('critical', 0)} | {by_sev.get('high', 0)} | {by_sev.get('medium', 0)} | {by_sev.get('low', 0)} | {by_sev.get('info', 0)} | **{summary['total_findings']}** | **{summary['recommended_for_lean']}** |",
        "",
    ])

    if int(lean_sum.get("lean_file_count", 0) or 0) > 0:
        tc = lean_sum.get("toolchain") or "unpinned"
        svm_tag = " · Lean-SVM Solana" if lean_sum.get("uses_lean_svm") else ""
        lines.extend([
            "### Lean 4 Codebase Metrics",
            "",
            "| Files | Theorems | `sorry` / `admit` | Custom Axioms | `partial def`s | Toolchain |",
            "| :---: | :---: | :---: | :---: | :---: | :--- |",
            f"| {lean_sum.get('lean_file_count', 0)} | {lean_sum.get('theorem_count', 0)} | {lean_sum.get('sorry_count', 0)} | {lean_sum.get('custom_axiom_count', 0)} | {lean_sum.get('partial_def_count', 0)} | {_md_code(tc, table_cell=True)}{svm_tag} |",
            "",
        ])

    rb_sum = audit_report.get("rootbit")
    if isinstance(rb_sum, dict) and int(rb_sum.get("files", rb_sum.get("rootbit_file_count", 0)) or 0) > 0:
        rb_files = int(rb_sum.get("files", rb_sum.get("rootbit_file_count", 0)) or 0)
        rb_progs_list = rb_sum.get("programs") if isinstance(rb_sum.get("programs"), list) else []
        rb_prog_cnt = int(rb_sum.get("program_count", len(rb_progs_list)) or 0)
        rb_accts = int(rb_sum.get("accounts", rb_sum.get("account_count", 0)) or 0)
        rb_contracts = int(rb_sum.get("contracts", rb_sum.get("contract_count", 0)) or 0)
        rb_invokes = int(rb_sum.get("invokes", rb_sum.get("invoke_count", 0)) or 0)
        rb_closes = int(rb_sum.get("closes", rb_sum.get("close_count", 0)) or 0)
        lines.extend([
            "### Rootbit Solana DSL Metrics",
            "",
            "| Files | Programs | Accounts | Formal Contracts | Invokes | Closes |",
            "| :---: | :---: | :---: | :---: | :---: | :---: |",
            f"| {rb_files} | {rb_prog_cnt} | {rb_accts} | **{rb_contracts}** | {rb_invokes} | {rb_closes} |",
            "",
        ])
        if rb_progs_list:
            prog_labels = [
                _md_code(
                    f"{p.get('name', '')} ({p.get('file', '')})"
                    if isinstance(p, dict) and p.get("file")
                    else str(p.get("name", p) if isinstance(p, dict) else p)
                )
                for p in rb_progs_list[:12]
            ]
            if prog_labels:
                lines.append("- **Rootbit Programs:** " + ", ".join(prog_labels))
                lines.append("")

    rat_sum = audit_report.get("rattle")
    if isinstance(rat_sum, dict) and _count_field(rat_sum, "files", "rattle_file_count") > 0:
        rat_files = _count_field(rat_sum, "files", "rattle_file_count")
        rat_fns = _count_field(rat_sum, "functions", "function_count")
        rat_contracts = _count_field(rat_sum, "contracts", "contract_count")
        rat_externs = _count_field(rat_sum, "externs", "extern_count")
        rat_unsafe = _count_field(rat_sum, "unsafe_blocks", "unsafe_count")
        rat_receipts = _count_field(rat_sum, "receipts", "receipt_count")
        lines.extend([
            "### Rattle Solana Kernel Metrics",
            "",
            "| Files | Functions | Contracts | Externs | Unsafe Blocks | Receipts |",
            "| :---: | :---: | :---: | :---: | :---: | :---: |",
            f"| {rat_files} | {rat_fns} | **{rat_contracts}** | {rat_externs} | {rat_unsafe} | {rat_receipts} |",
            "",
        ])

    aeneas_readiness = audit_report.get("aeneas_readiness")
    if isinstance(aeneas_readiness, dict) and int(aeneas_readiness.get("total_functions", 0) or 0) > 0:
        ae_total = int(aeneas_readiness.get("total_functions", 0) or 0)
        ae_ready = int(aeneas_readiness.get("ready_count", 0) or 0)
        ae_refac = int(aeneas_readiness.get("refactorable_count", 0) or 0)
        ae_incomp = int(aeneas_readiness.get("incompatible_count", 0) or 0)
        lines.extend([
            "### Aeneas Rust-to-Lean 4 Readiness",
            "",
            "| Rust Functions | Ready (Pure Rust) | Refactorable | Incompatible |",
            "| :---: | :---: | :---: | :---: |",
            f"| {ae_total} | **{ae_ready}** | {ae_refac} | {ae_incomp} |",
            "",
        ])
        ready_fns = [
            fn for fn in (aeneas_readiness.get("ready_functions") or []) if isinstance(fn, dict)
        ]
        if ready_fns:
            lines.append("- **Ready Functions:** " + ", ".join(
                _md_code(
                    f"{fn.get('name', '')} ({fn.get('file', '')}:{fn.get('line', '')})"
                    if fn.get("file")
                    else str(fn.get("name", ""))
                )
                for fn in ready_fns[:12]
            ))
        refac_cands = [
            rc for rc in (aeneas_readiness.get("refactor_candidates") or []) if isinstance(rc, dict)
        ]
        if refac_cands:
            lines.append("- **Functional-Core Refactor Hints:**")
            for rc in refac_cands[:10]:
                loc = f" ({rc.get('file', '')}:{rc.get('line', '')})" if rc.get("file") else ""
                hint = f" — {_md_prose(rc.get('hint', ''))}" if rc.get("hint") else ""
                lines.append(f"  - {_md_code(str(rc.get('name', '')) + loc)}{hint}")
        lines.append("")

    passes = llm.get("passes") if isinstance(llm, dict) else None
    if llm.get("enabled") and isinstance(passes, dict):
        specialists = ", ".join(str(s) for s in (passes.get("specialists_run") or [])) or "default"
        aud_prov = passes.get("auditor_provider") or llm.get("provider")
        aud_mod = passes.get("auditor_model") or llm.get("model")
        sk_prov = passes.get("skeptic_provider") or llm.get("skeptic_provider")
        sk_mod = passes.get("skeptic_model") or llm.get("skeptic_model")
        agentic_on = bool(llm.get("agentic"))
        agentic_steps = passes.get("agentic_steps")
        sk_part = (
            f" · **Skeptic:** {_md_code(f'{sk_prov}/{sk_mod}' if sk_mod else str(sk_prov))}"
            if sk_prov
            else ""
        )
        ag_steps_part = (
            f" ({int(agentic_steps)} step(s))"
            if agentic_on and agentic_steps is not None
            else ""
        )
        lines.extend([
            "### LLM Multi-Pass Adversarial Skeptic Summary",
            "",
            f"- **Auditor:** {_md_code(f'{aud_prov}/{aud_mod}')}{sk_part}",
            f"- **Agentic Investigation:** {'enabled' if agentic_on else 'disabled'}{ag_steps_part}",
            f"- **Specialists Run:** {_md_cell(specialists)}",
            f"- **Candidates Proposed:** {passes.get('candidates_proposed', 0)}",
            f"- **Skeptic Confirmed:** {passes.get('skeptic_confirmed', 0)} · **Downgraded:** {passes.get('skeptic_downgraded', 0)} · **Rejected (Pruned):** {passes.get('skeptic_rejected', 0)}",
        ])
        if passes.get("exploits_retrieved") is not None:
            ex_ids = ", ".join(str(x) for x in (passes.get("matched_exploit_ids") or []))
            ex_suffix = f" ({_md_prose(ex_ids)})" if ex_ids else ""
            lines.append(
                f"- **Exploit Playbooks Injected:** {int(passes.get('exploits_retrieved', 0) or 0)}{ex_suffix}"
            )
        lines.append("")

    sec_num = 2
    has_rust = "rust" in [str(lang).lower() for lang in langs]
    surface_ixs = (surface.get("instructions") or []) if isinstance(surface, dict) else []
    if isinstance(surface, dict) and surface and (has_rust or bool(surface_ixs)):
        priv = surface.get("privilege_summary") or {}
        ixs = surface_ixs
        mutations = surface.get("state_mutations") or []
        lines.extend([
            f"## {sec_num}. Attack-Surface & Privilege Matrix",
            "",
            f"- **Instructions:** {priv.get('total_instructions', len(ixs))} · "
            f"**Unsigned Mutators:** {priv.get('unsigned_mutators', 0)} · "
            f"**CPI Handlers:** {priv.get('cpi_instructions', 0)} · "
            f"**Pure Math Helpers:** {priv.get('pure_math_helpers', 0)}",
            "",
        ])
        if ixs:
            lines.extend([
                "| Instruction | Location | Signers | Mutable Accounts | CPIs | Linked Findings | Risk |",
                "| :--- | :--- | :--- | :--- | :--- | :--- | :---: |",
            ])
            for ix in ixs:
                if not isinstance(ix, dict):
                    continue
                loc = f"{ix.get('file', '')}:{ix.get('line', '')}" if ix.get("file") else "-"
                signers = ", ".join(ix.get("signers") or []) or "**NONE**"
                muts = ", ".join(ix.get("mut_accounts") or []) or "read-only"
                cpis = ", ".join(ix.get("cpis") or []) or "none"
                fids = ", ".join(ix.get("finding_ids") or []) or "clean"
                risk = str(ix.get("risk", "low")).upper()
                lines.append(
                    f"| {_md_code(ix.get('name', ''), table_cell=True)} | {_md_code(loc, table_cell=True)} | {_md_cell(signers)} | "
                    f"{_md_cell(muts)} | {_md_cell(cpis)} | {_md_cell(fids)} | **{risk}** |"
                )
            lines.append("")
        else:
            lines.append("No Solana/Anchor instruction handlers detected in parsed Rust IR.")
            lines.append("")

        if mutations:
            lines.extend([
                "### Cross-Instruction State Mutations",
                "",
                "| State Struct | Field | Writer Instructions | Pause-Guard Gap |",
                "| :--- | :--- | :--- | :---: |",
            ])
            for sm in mutations:
                if not isinstance(sm, dict):
                    continue
                writers = ", ".join(sm.get("writers") or []) or "none"
                gap = "**YES (GAP)**" if sm.get("has_pause_guard_gap") else "no"
                lines.append(
                    f"| {_md_code(sm.get('state', ''), table_cell=True)} | {_md_code(sm.get('field', ''), table_cell=True)} | {_md_cell(writers)} | {gap} |"
                )
            lines.append("")
        sec_num += 1

    wg = audit_report.get("workspace_graph")
    if isinstance(wg, dict):
        wg_edges = [e for e in (wg.get("cross_file_edges") or []) if isinstance(e, dict)]
        wg_shared = [s for s in (wg.get("shared_state_accounts") or []) if isinstance(s, dict)]
        wg_pdas = [p for p in (wg.get("pda_namespaces") or []) if isinstance(p, dict)]
        if wg_edges or wg_shared or wg_pdas:
            wg_files = int(wg.get("files_indexed", 0) or 0)
            wg_prop = int(wg.get("helper_checks_propagated", 0) or 0)
            lines.extend([
                f"## {sec_num}. Cross-File Workspace Graph",
                "",
                f"- **Files Indexed:** {wg_files} · "
                f"**Cross-File Call Edges:** {len(wg_edges)} · "
                f"**Shared State Accounts:** {len(wg_shared)} · "
                f"**PDA Namespaces:** {len(wg_pdas)} · "
                f"**Helper Guards Propagated:** {wg_prop}",
                "",
            ])
            if wg_edges:
                lines.extend([
                    "### Cross-File Call Edges",
                    "",
                    "| Caller | Location | Callee | Propagated Guards |",
                    "| :--- | :--- | :--- | :--- |",
                ])
                for edge in wg_edges:
                    caller_fn = str(edge.get("caller_fn") or "")
                    caller_file = str(edge.get("caller_file") or "")
                    caller_line = edge.get("caller_line", "")
                    loc = f"{caller_file}:{caller_line}" if caller_file and caller_line else caller_file or "-"
                    callee_fn = str(edge.get("callee_fn") or "")
                    callee_file = str(edge.get("callee_file") or "")
                    callee_lbl = f"{callee_file}::{callee_fn}" if callee_file else callee_fn
                    guards = ", ".join(str(g) for g in (edge.get("propagated_guards") or []) if str(g).strip()) or "none"
                    lines.append(
                        f"| {_md_code(caller_fn, table_cell=True)} "
                        f"| {_md_code(loc, table_cell=True)} "
                        f"| {_md_code(callee_lbl, table_cell=True)} "
                        f"| {_md_cell(guards)} |"
                    )
                lines.append("")
            if wg_shared:
                lines.extend([
                    "### Shared State Account Matrix",
                    "",
                    "| State Account | Location | Writers | Readers | Cross-File |",
                    "| :--- | :--- | :--- | :--- | :---: |",
                ])
                for st in wg_shared:
                    st_name = str(st.get("state") or "")
                    st_file = str(st.get("file") or "")
                    st_line = st.get("line", "")
                    loc = f"{st_file}:{st_line}" if st_file and st_line else st_file or "-"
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
                    writers_txt = ", ".join(w for w in writers if w.strip()) or "none"
                    readers_txt = ", ".join(r for r in readers if r.strip()) or "none"
                    cross_txt = "**yes**" if st.get("cross_file_access") else "no"
                    lines.append(
                        f"| {_md_code(st_name, table_cell=True)} "
                        f"| {_md_code(loc, table_cell=True)} "
                        f"| {_md_cell(writers_txt)} "
                        f"| {_md_cell(readers_txt)} "
                        f"| {cross_txt} |"
                    )
                lines.append("")
            if wg_pdas:
                lines.extend([
                    "### PDA Seed Namespaces",
                    "",
                    "| Account | Instruction / Struct | Domain Tag | Seed Signature | Bump | Location |",
                    "| :--- | :--- | :--- | :--- | :---: | :--- |",
                ])
                for pda in wg_pdas:
                    acct = str(pda.get("account_name") or pda.get("account_type") or "")
                    owner_ctx = str(pda.get("instruction") or pda.get("struct") or "-")
                    domain = str(pda.get("domain_tag") or "-")
                    seed_sig = str(pda.get("seed_signature") or ", ".join(str(x) for x in (pda.get("seeds_raw") or [])) or "-")
                    bump_txt = "yes" if pda.get("has_bump") else "**no**"
                    p_file = str(pda.get("file") or "")
                    p_line = pda.get("line", "")
                    loc = f"{p_file}:{p_line}" if p_file and p_line else p_file or "-"
                    lines.append(
                        f"| {_md_code(acct, table_cell=True)} "
                        f"| {_md_code(owner_ctx, table_cell=True)} "
                        f"| {_md_code(domain, table_cell=True)} "
                        f"| {_md_code(seed_sig, table_cell=True)} "
                        f"| {bump_txt} "
                        f"| {_md_code(loc, table_cell=True)} |"
                    )
                lines.append("")
            sec_num += 1

    matched_exploits = [
        e for e in (audit_report.get("matched_exploits") or []) if isinstance(e, dict)
    ]
    if matched_exploits:
        lines.extend([
            f"## {sec_num}. Historic Solana Exploit Intelligence",
            "",
            "The following real-world Solana post-mortem playbooks matched this repository's parsed attack surface:",
            "",
            "| Playbook | Incident | Loss | Linked Rules | Matched Signals | Root Cause |",
            "| :--- | :--- | :---: | :--- | :--- | :--- |",
        ])
        for ex in matched_exploits:
            ex_id = _md_code(ex.get("id", ""), table_cell=True)
            name = str(ex.get("name") or "")
            incident = str(ex.get("incident") or name or "")
            year = ex.get("year")
            if year and str(year) not in incident:
                incident = f"{incident} ({year})"
            loss = _format_loss_usd(ex.get("loss_usd"))
            rules = ", ".join(str(r) for r in (ex.get("rule_ids") or []) if str(r).strip()) or "-"
            signals = ", ".join(str(s) for s in (ex.get("matched_signals") or [])[:6] if str(s).strip()) or "-"
            root_cause = str(ex.get("root_cause") or name or "")
            lines.append(
                f"| {ex_id} | {_md_cell(incident)} | {_md_cell(loss)} | "
                f"{_md_code(rules, table_cell=True)} | {_md_cell(signals)} | {_md_cell(root_cause)} |"
            )
        lines.append("")
        sec_num += 1

    raw_contracts = [
        item for item in (
            _normalize_contract_item(c) for c in (audit_report.get("contracts") or [])
        )
        if item is not None
    ]
    if raw_contracts:
        lines.extend([
            f"## {sec_num}. Inline `@leancat` Contracts",
            "",
            "Inline `/// @leancat` specifications extracted from Rust functions and `#[account]` structs:",
            "",
            "| Target | Kind | Location | Requires | Ensures | Invariant | Total |",
            "| :--- | :--- | :--- | :--- | :--- | :--- | :---: |",
        ])
        for c in raw_contracts:
            loc = f"{c['file']}:{c['line']}" if c["file"] and c["line"] else (c["file"] or "-")
            req_txt = "; ".join(_md_cell(expr) for expr in c["requires"]) or "-"
            ens_txt = "; ".join(_md_cell(expr) for expr in c["ensures"]) or "-"
            inv_txt = "; ".join(_md_cell(expr) for expr in c["invariants"]) or "-"
            total_txt = "**yes**" if c["is_total"] else "no"
            lines.append(
                f"| {_md_code(c['target_name'], table_cell=True)} "
                f"| {_md_cell(c['target_kind'])} "
                f"| {_md_code(loc, table_cell=True)} "
                f"| {req_txt} "
                f"| {ens_txt} "
                f"| {inv_txt} "
                f"| {total_txt} |"
            )
        sigs = [c for c in raw_contracts if c.get("lean_signature")]
        if sigs:
            lines.append("")
            lines.append("### Compiled Lean 4 Contract Signatures")
            lines.append("")
            for c in sigs:
                lines.append(
                    f"- **{_md_prose(c['target_name'])}**: {_md_code(c['lean_signature'])}"
                )
        lines.append("")
        sec_num += 1

    findings = audit_report.get("findings", [])
    lines.append(f"## {sec_num}. Security Audit Findings & Recommendations")
    lines.append("")
    if not findings:
        lines.append("No deterministic vulnerabilities were flagged by the active Solana/Anchor, Rootbit, Rattle, and Lean 4 rule set.")
        lines.append("")
    else:
        for f in findings:
            lines.extend([
                f"### [{_md_prose(f['id'])}] ({_md_prose(str(f['severity']).upper())}) {_md_prose(f['title'])}",
                "",
                f"- **Rule / Category:** {_md_code(f['rule_id'])} · {_md_prose(f['category'])} (Confidence: {_md_code(f['confidence'])})",
                f"- **Formal Verification Triage:** {_md_code(f['fv_recommendation'])} — {_md_prose(f['fv_rationale'])}",
                f"- **Summary:** {_md_prose(f['summary'])}",
                f"- **Root Cause:** {_md_prose(f['root_cause'])}",
                f"- **Attack Scenario:** {_md_prose(f['attack_scenario'])}",
                f"- **Recommendation:** {_md_prose(f['recommendation'])}",
            ])
            if f.get("skeptic_note"):
                lines.append(f"- **Adversarial Skeptic Note:** {_md_prose(f['skeptic_note'])}")
            lines.append("- **Evidence:**")
            for ev in f.get("evidence", []):
                ev_loc = f"{ev['file']}:{ev['line']}"
                snip = f" — {_md_code(ev['snippet'])}" if ev.get("snippet") else ""
                lines.append(f"  - {_md_code(ev_loc)}{snip}")
            lines.append("")
    sec_num += 1

    if isinstance(roadmap, dict) and roadmap:
        lines.append(f"## {sec_num}. Prioritized Remediation Roadmap")
        lines.append("")
        roadmap_buckets = (
            ("p0_before_mainnet", "### P0 — Before Mainnet (Critical / High)"),
            ("p1_high_priority", "### P1 — High Priority (Medium)"),
            ("p2_hardening", "### P2 — Hardening & Hygiene (Low / Info)"),
        )
        for key, heading in roadmap_buckets:
            items = roadmap.get(key) or []
            lines.append(heading)
            lines.append("")
            if not items:
                lines.append("- None.")
                lines.append("")
                continue
            for item in items:
                if not isinstance(item, dict):
                    continue
                fv_tag = f" ({_md_code(item['fv_recommendation'])})" if item.get("fv_recommendation") else ""
                action = f" — {_md_prose(item['action'])}" if item.get("action") else ""
                lines.append(
                    f"- **[{_md_prose(item.get('id', ''))}]** ({_md_prose(str(item.get('severity', '')).upper())} · {_md_code(item.get('rule_id', ''))}){fv_tag} "
                    f"{_md_prose(item.get('title', ''))}{action}"
                )
            lines.append("")
        sec_num += 1

    if fv_proposal is not None:
        triage = fv_proposal["triage"]
        lang_set = {str(lang).lower() for lang in langs}
        present_src = [
            lbl
            for key, lbl in (("rust", "Rust"), ("rootbit", "Rootbit"), ("rattle", "Rattle"))
            if key in lang_set
        ]
        if len(present_src) == 1:
            patch_lang_md = present_src[0]
            ir_lang_md = present_src[0]
        elif len(present_src) > 1:
            patch_lang_md = "Source (" + " / ".join(present_src) + ")"
            ir_lang_md = "workspace"
        else:
            patch_lang_md = "Rust"
            ir_lang_md = "Rust"
        lines.extend([
            f"## {sec_num}. Proposed Formal Verification Plan (Lean 4)",
            "",
            f"- **Proposal Digest:** {_md_code(fv_proposal['proposal_sha256'][:16])}",
            f"- **Patch in {patch_lang_md} Only:** {triage['patch_only_count']} finding(s)",
            f"- **Proposed Lean 4 Targets:** {triage['lean_candidate_count']} property group(s)",
            "",
        ])
        if triage["patch_only_findings"]:
            lines.append(f"### Findings Best Fixed Directly in {patch_lang_md} (Not Worth Formal Proof Overhead)")
            lines.append("")
            for item in triage["patch_only_findings"]:
                lines.append(
                    f"- **{_md_prose(item['finding_id'])}** ({_md_prose(str(item['severity']).upper())}) — {_md_prose(item['title'])}: {_md_prose(item['reason'])}"
                )
            lines.append("")

        lines.append("### Recommended Properties to Formally Verify in Lean 4")
        lines.append("")
        cands = fv_proposal.get("candidates", [])
        if not cands:
            lines.append(f"No high-ROI Lean 4 candidates were inferred from the parsed {ir_lang_md} IR.")
            lines.append("")
        else:
            for c in cands:
                rel = ", ".join(c["related_findings"]) or "proactive invariant"
                lines.extend([
                    f"#### [{_md_prose(c['id'])}] ({_md_prose(c['priority'])}) {_md_prose(c['title'])}",
                    "",
                    f"- **Verification Tier:** {_md_code(c['verification_tier'])} · Effort: {_md_code(c['effort'])} · Linked Findings: {_md_code(rel)}",
                    f"- **Guarantee:** {_md_prose(c['guarantee'])}",
                    f"- **Why Lean 4:** {_md_prose(c['why_lean'])}",
                    f"- **Draft Lean Signature:** {_md_code(c['lean_signature'])}",
                    "- **Trust-Boundary Assumptions:**",
                ])
                for a in c.get("assumptions", []):
                    lines.append(f"  - {_md_prose(a)}")
                lines.append("")
        sec_num += 1

    if verify_result is not None:
        verdict = str(verify_result.get("verdict") or classify_verdict(verify_result))
        lines.extend([
            f"## {sec_num}. Lean 4 Verification Results",
            "",
            f"- **Verdict Receipt:** {_md_code(verdict)} ({_md_code('leancat.verdict.axioms.v1')})",
            f"- **Toolchain:** {_md_code(verify_result['lean_toolchain'])}",
            f"- **Implementation Link:** {_md_code(verify_result['implementation_link'])}",
            f"- **Lean Model SHA-256:** {_md_code(verify_result['lean_model_sha256'][:16])}",
            "",
            "| Candidate | Theorem | Outcome | Axioms |",
            "| :---: | :--- | :--- | :--- |",
        ])
        for r in verify_result.get("results", []):
            axioms = ", ".join(r["axioms"]) if r["axioms"] else "none"
            lines.append(
                f"| {_md_code(r['candidate_id'], table_cell=True)} | {_md_code(r['theorem'], table_cell=True)} | "
                f"**{_md_cell(r['status'])}**: {_md_cell(r['conclusion'])} | {_md_code(axioms, table_cell=True)} |"
            )
        lines.extend([
            "",
            "> **Scope Disclosure:** Not claimed: " + ", ".join(_md_code(x) for x in verify_result.get("not_claimed", [])),
            "",
        ])
        sec_num += 1

    effective_poc = poc_suite if poc_suite is not None else audit_report.get("poc_suite")
    if isinstance(effective_poc, dict) and effective_poc.get("pocs"):
        pocs = [p for p in (effective_poc.get("pocs") or []) if isinstance(p, dict)]
        if pocs:
            harness = str(effective_poc.get("harness") or "litesvm")
            note = str(effective_poc.get("note") or "")
            lines.extend([
                f"## {sec_num}. Exploit PoC Harnesses",
                "",
                f"- **Harness:** {_md_code(harness)} · **Generated PoCs:** {len(pocs)}",
            ])
            if note:
                lines.append(f"- **Scope / Safety:** {_md_prose(note)}")
            lines.extend([
                "",
                "| Finding | Rule | Severity | Handler | File | Status |",
                "| :--- | :--- | :---: | :--- | :--- | :--- |",
            ])
            for p in pocs:
                lines.append(
                    f"| {_md_code(p.get('finding_id', ''), table_cell=True)} "
                    f"| {_md_code(p.get('rule_id', ''), table_cell=True)} "
                    f"| **{_md_cell(str(p.get('severity', '')).upper())}** "
                    f"| {_md_code(p.get('handler', ''), table_cell=True)} "
                    f"| {_md_code(p.get('filename', ''), table_cell=True)} "
                    f"| {_md_code(p.get('verification_status', 'generated_unexecuted_template'), table_cell=True)} |"
                )
            lines.append("")
            for p in pocs:
                fid = _md_prose(p.get("finding_id") or "")
                rid = _md_prose(p.get("rule_id") or "")
                title = _md_prose(p.get("title") or "")
                loc = f"{p.get('file') or ''}:{p.get('line', '')}" if p.get("file") else "-"
                lines.extend([
                    f"### [{fid}] {rid} — {title}",
                    "",
                    f"- **PoC File:** {_md_code(p.get('filename', ''))} · **Handler:** {_md_code(p.get('handler', ''))} ({_md_code(loc)})",
                ])
                if p.get("expected_assertion"):
                    lines.append(f"- **Expected Assertion:** {_md_prose(p.get('expected_assertion'))}")
                steps = [s for s in (p.get("attack_steps") or []) if str(s).strip()]
                if steps:
                    lines.append("- **Attack Steps:**")
                    for idx, step in enumerate(steps, 1):
                        lines.append(f"  {idx}. {_md_prose(step)}")
                rust_code = str(p.get("rust_code") or "")
                if rust_code:
                    lines.append("")
                    lines.append(_md_fence_block(rust_code, "rust"))
                lines.append("")
            sec_num += 1

    return "\n".join(lines).rstrip() + "\n"


def render_terminal_audit(view: View, audit_report: Dict[str, Any]) -> None:
    target = audit_report["target"]
    summary = audit_report["summary"]
    by_sev = summary["by_severity"]
    lean_sum = audit_report.get("lean_summary") or {}
    llm = audit_report.get("llm") or {}
    readiness = resolve_readiness(audit_report)
    readiness_tone = READINESS_TONES.get(readiness["grade"], "amber")

    langs = target.get("languages") or ["rust"]
    stack_label = " + ".join(l.upper() for l in langs)
    framework_label = resolve_framework_label(audit_report)
    if framework_label and framework_label not in ("Rust", "Lean 4", "Rootbit", "Rattle"):
        stack_label += f" ({framework_label.upper()})"
    if lean_sum.get("uses_lean_svm"):
        stack_label += " (LEAN-SVM SOLANA)"
    mode = "STATIC + LLM" if llm.get("enabled") else "DETERMINISTIC STATIC"
    view.header(
        f"01 · {stack_label} AUDIT ({mode})",
        f"{target['name']}  /  {len(audit_report['source_sha256'])} file(s)  ·  digest {audit_report['audit_sha256'][:12]}",
    )
    view.para(
        f"READINESS: {readiness['grade']}  ·  Risk Score {readiness['risk_score']}/100",
        readiness_tone,
        2,
    )
    if readiness.get("rationale"):
        view.para(readiness["rationale"], "gray", 2)
    counts_line = "  ·  ".join(
        f"{by_sev.get(s, 0)} {s}" for s in ("critical", "high", "medium", "low", "info")
    )
    view.para(counts_line, "white", 2)
    aeneas_readiness = audit_report.get("aeneas_readiness")
    if isinstance(aeneas_readiness, dict) and int(aeneas_readiness.get("total_functions", 0) or 0) > 0:
        view.para(
            f"Aeneas Rust->Lean 4: {int(aeneas_readiness.get('ready_count', 0) or 0)} ready · "
            f"{int(aeneas_readiness.get('refactorable_count', 0) or 0)} refactorable · "
            f"{int(aeneas_readiness.get('incompatible_count', 0) or 0)} incompatible",
            "blue",
            2,
        )
    passes = llm.get("passes") if isinstance(llm, dict) else None
    if llm.get("enabled") and isinstance(passes, dict):
        view.para(
            f"LLM Multi-Pass Skeptic: {passes.get('candidates_proposed', 0)} proposed · "
            f"{passes.get('skeptic_confirmed', 0)} confirmed · "
            f"{passes.get('skeptic_downgraded', 0)} downgraded · "
            f"{passes.get('skeptic_rejected', 0)} pruned",
            "blue",
            2,
        )
    if lean_sum.get("lean_file_count", 0) > 0:
        tc = lean_sum.get("toolchain") or "unpinned"
        view.para(
            f"Lean 4: {lean_sum['lean_file_count']} files · {lean_sum['theorem_count']} theorems · "
            f"{lean_sum['sorry_count']} sorry · {lean_sum['custom_axiom_count']} custom axioms · "
            f"{lean_sum['partial_def_count']} partial defs · toolchain {tc}",
            "blue",
            2,
        )
    rb_sum = audit_report.get("rootbit")
    if isinstance(rb_sum, dict) and int(rb_sum.get("files", rb_sum.get("rootbit_file_count", 0)) or 0) > 0:
        rb_files = int(rb_sum.get("files", rb_sum.get("rootbit_file_count", 0)) or 0)
        rb_progs_list = rb_sum.get("programs") if isinstance(rb_sum.get("programs"), list) else []
        rb_prog_cnt = int(rb_sum.get("program_count", len(rb_progs_list)) or 0)
        rb_accts = int(rb_sum.get("accounts", rb_sum.get("account_count", 0)) or 0)
        rb_contracts = int(rb_sum.get("contracts", rb_sum.get("contract_count", 0)) or 0)
        rb_invokes = int(rb_sum.get("invokes", rb_sum.get("invoke_count", 0)) or 0)
        rb_closes = int(rb_sum.get("closes", rb_sum.get("close_count", 0)) or 0)
        view.para(
            f"Rootbit DSL: {rb_files} file(s) · {rb_prog_cnt} program(s) · "
            f"{rb_accts} account(s) · {rb_contracts} contract(s) · "
            f"{rb_invokes} invoke(s) · {rb_closes} close(s)",
            "blue",
            2,
        )
    rat_sum = audit_report.get("rattle")
    if isinstance(rat_sum, dict) and _count_field(rat_sum, "files", "rattle_file_count") > 0:
        rat_files = _count_field(rat_sum, "files", "rattle_file_count")
        rat_fns = _count_field(rat_sum, "functions", "function_count")
        rat_contracts = _count_field(rat_sum, "contracts", "contract_count")
        rat_externs = _count_field(rat_sum, "externs", "extern_count")
        rat_unsafe = _count_field(rat_sum, "unsafe_blocks", "unsafe_count")
        rat_receipts = _count_field(rat_sum, "receipts", "receipt_count")
        view.para(
            f"Rattle (.rt): {rat_files} file(s) · {rat_fns} fn(s) · "
            f"{rat_contracts} contract(s) · {rat_externs} extern(s) · "
            f"{rat_unsafe} unsafe · {rat_receipts} receipt(s)",
            "blue",
            2,
        )
    if target.get("commit_sha"):
        view.para(f"Commit {target['commit_sha'][:12]}  ·  {target['origin']}", "gray", 2)

    wg = audit_report.get("workspace_graph")
    if isinstance(wg, dict):
        wg_files = int(wg.get("files_indexed", 0) or 0)
        wg_edges = wg.get("cross_file_edges") or []
        wg_shared = wg.get("shared_state_accounts") or []
        wg_pdas = wg.get("pda_namespaces") or []
        wg_prop = int(wg.get("helper_checks_propagated", 0) or 0)
        if wg_files > 1 or wg_edges:
            view.para(
                f"Workspace Graph: {wg_files} file(s) · {len(wg_edges)} cross-file edge(s) · "
                f"{len(wg_shared)} shared state(s) · {len(wg_pdas)} PDA namespace(s) · "
                f"{wg_prop} helper guard(s) propagated",
                "blue",
                2,
            )

    matched_exploits = [
        e for e in (audit_report.get("matched_exploits") or []) if isinstance(e, dict)
    ]
    if matched_exploits:
        ex_labels = ", ".join(
            f"{safe(e.get('id', ''))} ({safe(e.get('incident') or e.get('name') or '')})"
            for e in matched_exploits[:4]
        )
        more = f" +{len(matched_exploits) - 4} more" if len(matched_exploits) > 4 else ""
        view.para(
            f"Exploit Intelligence: {len(matched_exploits)} matched — {ex_labels}{more}",
            "amber",
            2,
        )

    inline_contracts = [
        item for item in (
            _normalize_contract_item(c) for c in (audit_report.get("contracts") or [])
        )
        if item is not None
    ]
    if inline_contracts:
        c_names = ", ".join(safe(c["target_name"]) for c in inline_contracts[:6])
        c_more = f" +{len(inline_contracts) - 6} more" if len(inline_contracts) > 6 else ""
        view.para(
            f"Inline @leancat Contracts: {len(inline_contracts)} annotated — {c_names}{c_more}",
            "blue",
            2,
        )

    findings = audit_report.get("findings", [])
    if not findings:
        view.write()
        view.note("Zero issues detected by the active Solana/Lean 4 static rule set.", "green")
        return

    for f in findings:
        tone = SEV_TONES.get(f["severity"], "gray")
        view.write()
        view.para(
            f"{f['id']}  {f['severity'].upper()}  [{f['rule_id']}]  ({f['fv_recommendation']})",
            tone,
            2,
        )
        view.para(f["title"], "white")
        view.para(f["summary"])
        cited = " · ".join(f"{e['file']}:{e['line']}" for e in f.get("evidence", []))
        if cited:
            view.para(cited, "blue")
        view.para("Fix: " + f["recommendation"], "green")


def render_terminal_attack_surface(view: View, audit_report: Dict[str, Any]) -> None:
    """Display the Solana Attack-Surface Privilege Matrix & Readiness Verdict in the terminal."""
    target = audit_report.get("target") or {}
    readiness = resolve_readiness(audit_report)
    readiness_tone = READINESS_TONES.get(readiness["grade"], "amber")
    surface = audit_report.get("attack_surface")

    view.header(
        "ATTACK-SURFACE & PRIVILEGE MATRIX",
        f"{target.get('name', 'unknown')}  /  Readiness: {readiness['grade']} ({readiness['risk_score']}/100)",
    )
    view.para(
        f"READINESS: {readiness['grade']}  ·  Risk Score {readiness['risk_score']}/100",
        readiness_tone,
        2,
    )
    if readiness.get("rationale"):
        view.para(readiness["rationale"], "gray", 2)

    if not isinstance(surface, dict) or not surface:
        view.write()
        view.note("No attack-surface privilege matrix was recorded for this audit.", "gray")
        return

    priv = surface.get("privilege_summary") or {}
    ixs = surface.get("instructions") or []
    mutations = surface.get("state_mutations") or []

    view.para(
        f"Instructions: {priv.get('total_instructions', len(ixs))}  ·  "
        f"Unsigned Mutators: {priv.get('unsigned_mutators', 0)}  ·  "
        f"CPI Handlers: {priv.get('cpi_instructions', 0)}  ·  "
        f"Pure Math: {priv.get('pure_math_helpers', 0)}",
        "white",
        2,
    )

    if not ixs:
        view.write()
        view.note("No Solana/Anchor instruction handlers found in parsed Rust IR.", "gray")
    else:
        for ix in ixs:
            if not isinstance(ix, dict):
                continue
            risk = str(ix.get("risk", "low")).lower()
            tone = SEV_TONES.get(risk, "gray")
            loc = f"{ix.get('file', '')}:{ix.get('line', '')}" if ix.get("file") else ""
            signers = ", ".join(ix.get("signers") or []) or "NONE"
            muts = ", ".join(ix.get("mut_accounts") or []) or "read-only"
            cpis = ", ".join(ix.get("cpis") or []) or "none"
            fids = ", ".join(ix.get("finding_ids") or []) or "clean"
            view.write()
            view.para(
                f"{ix.get('name', 'unknown')}  [{risk.upper()}]" + (f"  ({loc})" if loc else ""),
                tone,
                2,
            )
            signer_tone = "red" if (ix.get("mut_accounts") and not ix.get("signers")) else "white"
            view.para(f"Signers: {signers}", signer_tone)
            view.para(f"Mutable: {muts}  ·  CPIs: {cpis}", "gray")
            view.para(f"Findings: {fids}", "blue" if ix.get("finding_ids") else "green")

    if mutations:
        view.write()
        view.para("STATE MUTATIONS & PAUSE COVERAGE", "blue", 2)
        for sm in mutations:
            if not isinstance(sm, dict):
                continue
            writers = ", ".join(sm.get("writers") or []) or "none"
            gap = bool(sm.get("has_pause_guard_gap"))
            suffix = "  [PAUSE GUARD GAP]" if gap else ""
            view.para(
                f"{sm.get('state', '')}.{sm.get('field', '')}  <-  {writers}{suffix}",
                "red" if gap else "gray",
                4,
            )


def render_terminal_finding_detail(view: View, finding: Dict[str, Any]) -> None:
    tone = SEV_TONES.get(finding["severity"], "gray")
    view.header(f"FINDING {finding['id']}", finding["title"])
    view.para(
        f"{finding['severity'].upper()}  ·  {finding['rule_id']}  ·  {finding['category']}  ·  confidence {finding['confidence']}",
        tone,
        2,
    )
    view.write()
    view.para("Root cause: " + finding["root_cause"], "white", 2)
    view.para("Attack scenario: " + finding["attack_scenario"], "amber", 2)
    view.para("Recommendation: " + finding["recommendation"], "green", 2)
    view.para(
        f"Lean 4 triage ({finding['fv_recommendation']}): " + finding["fv_rationale"],
        "blue",
        2,
    )
    if finding.get("skeptic_note"):
        view.para("Adversarial skeptic note: " + str(finding["skeptic_note"]), "blue", 2)
    view.write()
    for ev in finding.get("evidence", []):
        view.para(f"{ev['file']}:{ev['line']}", "blue", 2)
        if ev.get("snippet"):
            view.para(ev["snippet"], "white")


def render_terminal_proposal(
    view: View,
    proposal: Dict[str, Any],
    *,
    approved: bool = False,
) -> None:
    triage = proposal["triage"]
    prop_langs = {
        str(x).lower() for x in ((proposal.get("target") or {}).get("languages") or [])
    }
    present_prop = [
        lbl
        for key, lbl in (("rust", "Rust"), ("rootbit", "Rootbit"), ("rattle", "Rattle"))
        if key in prop_langs
    ]
    if len(present_prop) == 1:
        patch_only_lbl = f"{present_prop[0]}-only"
    elif len(present_prop) > 1:
        patch_only_lbl = "source-only"
    else:
        patch_only_lbl = "Rust-only"
    view.header(
        "02 · PROPOSED LEAN 4 VERIFICATION PLAN",
        f"{proposal['target']['name']}  /  {triage['lean_candidate_count']} Lean target(s)  ·  "
        f"{triage['patch_only_count']} {patch_only_lbl} patch(es)",
    )
    view.para(
        f"Proposal {proposal['proposal_sha256'][:12]}   ·   {'APPROVED' if approved else 'AWAITING APPROVAL'}",
        "green" if approved else "amber",
        2,
    )
    cands = proposal.get("candidates", [])
    if not cands:
        view.note("No Lean 4 verification candidates inferred from this codebase.", "gray")
        return

    for c in cands:
        mark = "[x]" if c.get("selected", True) else "[ ]"
        view.write()
        view.para(
            f"{mark} {c['id']}  {c['priority']}  ·  {c['verification_tier']}  (effort: {c['effort']})",
            "blue" if c.get("selected", True) else "gray",
            2,
        )
        view.para(c["title"], "white")
        view.para(c["guarantee"])
        view.para("Why Lean: " + c["why_lean"], "gray")
        view.para("Draft: " + c["lean_signature"], "amber")


def render_terminal_verify(view: View, result: Dict[str, Any]) -> None:
    view.header(
        "03 · LEAN 4 VERIFICATION RESULT",
        f"Toolchain {result['lean_toolchain']}  /  link: {result['implementation_link']}",
    )
    verdict = str(result.get("verdict") or classify_verdict(result))
    verdict_tone = (
        "green"
        if verdict == "VERIFIED_NO_SORRY"
        else ("amber" if verdict == "COUNTEREXAMPLE_PROVED" else "red")
    )
    verdict_path = result.get("verdict_axioms_path")
    verdict_line = f"Verdict Receipt: {safe(verdict)} (leancat.verdict.axioms.v1)"
    if verdict_path:
        verdict_line += f"  ·  saved to {safe(verdict_path)}"
    view.para(verdict_line, verdict_tone, 2)
    for item in result.get("results", []):
        tone = "green" if item["status"] == "proved" else "red"
        view.write()
        view.para(f"{item['candidate_id']}  {item['status'].upper()}", tone, 2)
        view.para(item["conclusion"], "white")
        view.para(item["theorem"], "blue")
        view.para("Axioms: " + (", ".join(item["axioms"]) or "none"))
    view.write()
    view.para(
        f"Tied to proposal {result['proposal_sha256'][:12]} · model {result['lean_model_sha256'][:12]}. "
        "Abstract model verification does not certify BPF runtime or deployment.",
        "gray",
        2,
    )


def render_terminal_aeneas(
    view: View,
    readiness: Dict[str, Any],
    toolchain: Optional[Dict[str, Any]] = None,
    *,
    impl_verification: Optional[Dict[str, Any]] = None,
) -> None:
    """Display Aeneas Rust-to-Lean 4 extraction readiness, refactor hints, toolchain, and implementation proof status."""
    raw_report = readiness if isinstance(readiness, dict) else {}
    actual_readiness = (
        raw_report.get("readiness")
        if isinstance(raw_report.get("readiness"), dict)
        else raw_report
    )
    actual_toolchain = (
        toolchain
        if toolchain is not None
        else (
            raw_report.get("toolchain")
            if isinstance(raw_report.get("toolchain"), dict)
            else None
        )
    )
    actual_impl = impl_verification
    if actual_impl is None:
        if isinstance(raw_report.get("implementation_verification"), dict):
            actual_impl = raw_report["implementation_verification"]
        elif any(
            k in raw_report
            for k in (
                "implementation_link",
                "verdict",
                "refinement",
                "core_crate_sha256",
                "extracted_lean_sha256",
            )
        ):
            actual_impl = raw_report

    total = int(actual_readiness.get("total_functions", 0) or 0)
    ready_cnt = int(actual_readiness.get("ready_count", 0) or 0)
    refac_cnt = int(actual_readiness.get("refactorable_count", 0) or 0)
    incomp_cnt = int(actual_readiness.get("incompatible_count", 0) or 0)

    if total == 0 and isinstance(actual_impl, dict) and "total_functions" not in actual_readiness:
        header_detail = (
            f"verdict: {safe(actual_impl.get('verdict', 'UNKNOWN'))}  ·  "
            f"link: {safe(actual_impl.get('implementation_link', 'unknown'))}"
        )
    else:
        header_detail = (
            f"{ready_cnt} ready  ·  {refac_cnt} refactorable  ·  "
            f"{incomp_cnt} incompatible  ({total} Rust function(s))"
        )

    view.header(
        "AENEAS RUST-TO-LEAN 4 READINESS",
        header_detail,
    )

    if isinstance(actual_toolchain, dict) and actual_toolchain:
        view.para("TOOLCHAIN STATUS", "blue", 2)
        for key, label in (
            ("charon", "Charon"),
            ("aeneas", "Aeneas"),
            ("cargo", "Cargo"),
            ("rustc", "Rustc"),
        ):
            info = actual_toolchain.get(key) or {}
            if info.get("available"):
                ver = safe(info.get("version") or "installed")
                view.para(f"{label:<8} OK · {ver}", "green", 4)
            else:
                view.para(f"{label:<8} not installed", "gray", 4)
        ext_ready = bool(actual_toolchain.get("ready_for_extraction"))
        view.para(
            "Extraction pipeline: READY (charon + aeneas + cargo available)"
            if ext_ready
            else "Extraction pipeline: EXPORT-ONLY (install charon & aeneas to run Lean extraction)",
            "green" if ext_ready else "amber",
            2,
        )
        view.write()

    if total == 0:
        if not isinstance(actual_impl, dict):
            view.note("No Rust functions found in the loaded workspace.", "gray")
            return
    else:
        ready_fns = [
            fn for fn in (actual_readiness.get("ready_functions") or []) if isinstance(fn, dict)
        ]
        view.para(
            f"READY FOR AENEAS EXTRACTION ({ready_cnt})",
            "green" if ready_fns else "gray",
            2,
        )
        if ready_fns:
            for fn in ready_fns:
                loc = (
                    f"{safe(fn.get('file', ''))}:{safe(fn.get('line', ''))}"
                    if fn.get("file")
                    else ""
                )
                params = safe(fn.get("params", ""))
                ret = safe(fn.get("return_type", ""))
                sig = f"({params}) -> {ret}" if ret else f"({params})"
                view.para(
                    f"{safe(fn.get('name', 'unknown'))}{sig}" + (f"  [{loc}]" if loc else ""),
                    "white",
                    4,
                )
        else:
            view.para(
                "None yet. Extract pure arithmetic/accounting logic into a pure Rust module.",
                "gray",
                4,
            )

        refac_cands = [
            rc for rc in (actual_readiness.get("refactor_candidates") or []) if isinstance(rc, dict)
        ]
        if refac_cands:
            view.write()
            view.para(f"REFACTORABLE HANDLERS — FUNCTIONAL CORE HINTS ({refac_cnt})", "amber", 2)
            for rc in refac_cands:
                loc = (
                    f"{safe(rc.get('file', ''))}:{safe(rc.get('line', ''))}"
                    if rc.get("file")
                    else ""
                )
                view.para(
                    f"{safe(rc.get('name', 'unknown'))}" + (f"  [{loc}]" if loc else ""),
                    "white",
                    4,
                )
                if rc.get("hint"):
                    view.para("Hint: " + safe(rc["hint"]), "blue", 6)

        blockers = actual_readiness.get("blockers_summary") or {}
        if isinstance(blockers, dict) and blockers:
            view.write()
            parts = [
                f"{safe(k)}: {int(v)}"
                for k, v in sorted(blockers.items(), key=lambda kv: (-int(kv[1]), str(kv[0])))
            ]
            view.para("Top blockers: " + "  ·  ".join(parts), "gray", 2)

    if isinstance(actual_impl, dict) and actual_impl:
        status = safe(actual_impl.get("status") or "unknown")
        verdict = safe(actual_impl.get("verdict") or "FAILED")
        impl_link = safe(actual_impl.get("implementation_link") or "unknown")
        core_sha = safe(str(actual_impl.get("core_crate_sha256") or ""))
        extracted_sha = safe(str(actual_impl.get("extracted_lean_sha256") or ""))
        lean_tc = safe(str(actual_impl.get("lean_toolchain") or ""))
        refinement = actual_impl.get("refinement")
        results = [r for r in (actual_impl.get("results") or []) if isinstance(r, dict)]

        if verdict == "VERIFIED_NO_SORRY" and status == "proved":
            status_tone = "green"
        elif status == "toolchain_unavailable":
            status_tone = "amber"
        else:
            status_tone = "red"

        view.write()
        view.para("AENEAS IMPLEMENTATION PROOF STATUS", "blue", 2)
        view.para(
            f"Verdict: {verdict}  ·  Status: {status}  ·  Link: {impl_link}",
            status_tone,
            4,
        )
        hash_parts: List[str] = []
        if core_sha:
            hash_parts.append(f"core_crate_sha256={core_sha[:16]}")
        if extracted_sha:
            hash_parts.append(f"extracted_lean_sha256={extracted_sha[:16]}")
        if lean_tc:
            hash_parts.append(f"toolchain={lean_tc}")
        if hash_parts:
            view.para("  ·  ".join(hash_parts), "gray", 4)

        if isinstance(refinement, dict):
            matched_fns = [
                safe(fn) for fn in (refinement.get("matched_functions") or []) if str(fn).strip()
            ]
            unmatched_core = [
                safe(fn)
                for fn in (refinement.get("unmatched_core_functions") or [])
                if str(fn).strip()
            ]
            drift_detected = bool(refinement.get("drift_detected"))
            ref_tone = "red" if drift_detected else "green"
            ref_label = "DRIFT DETECTED" if drift_detected else "ALIGNED"
            view.para(
                f"Refinement: {ref_label}  ·  matched {len(matched_fns)} core function(s)"
                + (f" ({', '.join(matched_fns[:8])})" if matched_fns else "")
                + (f"  ·  unmatched: {', '.join(unmatched_core[:6])}" if unmatched_core else ""),
                ref_tone,
                4,
            )
            for reason in (refinement.get("drift_reasons") or [])[:10]:
                view.para("- " + safe(reason), "red", 6)

        if results:
            proved_cnt = sum(
                1 for r in results if str(r.get("status", "")).lower() == "proved"
            )
            view.para(
                f"Implementation Theorems: {proved_cnt}/{len(results)} proved",
                "green" if proved_cnt == len(results) else "red",
                4,
            )
            for item in results:
                thm_status = safe(item.get("status") or "unknown").upper()
                thm_name = safe(item.get("theorem") or "unknown")
                axioms = [safe(a) for a in (item.get("axioms") or []) if str(a).strip()]
                ax_str = ", ".join(axioms) if axioms else "none"
                view.para(
                    f"{thm_status}  {thm_name}  (axioms: {ax_str})",
                    "green" if thm_status == "PROVED" else "red",
                    6,
                )

        if actual_impl.get("error"):
            view.para("Error: " + safe(actual_impl["error"]), "red", 4)

        for step in (actual_impl.get("next_steps") or []):
            if str(step).strip():
                view.para("Next: " + safe(step), "amber", 4)

        if actual_impl.get("verdict_axioms_path"):
            view.para(
                "Verdict receipt saved: " + safe(actual_impl["verdict_axioms_path"]),
                "green",
                4,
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


def _normalize_contract_item(item: Any) -> Optional[Dict[str, Any]]:
    raw = item.to_dict() if hasattr(item, "to_dict") and callable(item.to_dict) else item
    if not isinstance(raw, dict):
        return None
    lean_spec = raw.get("lean_spec") if isinstance(raw.get("lean_spec"), dict) else {}
    lean_sig = str(raw.get("lean_signature") or lean_spec.get("lean_signature") or "").strip()
    return {
        "target_name": str(raw.get("target_name") or raw.get("name") or "unknown"),
        "target_kind": str(raw.get("target_kind") or "function"),
        "file": str(raw.get("file") or ""),
        "line": raw.get("line", ""),
        "is_total": bool(raw.get("is_total", False)),
        "requires": _extract_contract_exprs(raw.get("requires") or raw.get("requires_exprs") or []),
        "ensures": _extract_contract_exprs(raw.get("ensures") or raw.get("ensures_exprs") or []),
        "invariants": _extract_contract_exprs(raw.get("invariants") or raw.get("invariant_exprs") or []),
        "lean_signature": lean_sig,
    }


def render_terminal_contracts(
    view: View,
    contracts: Sequence[Any],
    *,
    title: str = "INLINE @LEANCAT CONTRACTS",
) -> None:
    """Display parsed inline /// @leancat contracts and compiled Lean 4 signatures."""
    items = [
        item for item in (_normalize_contract_item(c) for c in (contracts or []))
        if item is not None
    ]
    view.header(
        safe(title),
        f"{len(items)} inline @leancat contract(s)",
    )
    if not items:
        view.write()
        view.note("No inline /// @leancat contracts found in the target Rust files.", "gray")
        return

    for c in items:
        target_name = safe(c["target_name"])
        target_kind = safe(c["target_kind"])
        loc = f"{safe(c['file'])}:{safe(c['line'])}" if c["file"] and c["line"] else safe(c["file"])
        total_tag = "  ·  @leancat total" if c["is_total"] else ""
        loc_tag = f"  ({loc})" if loc else ""
        view.write()
        view.para(f"{target_name}  [{target_kind}]{total_tag}{loc_tag}", "blue", 2)
        for expr in c["requires"]:
            view.para(f"requires  {{ {safe(expr)} }}", "amber", 4)
        for expr in c["ensures"]:
            view.para(f"ensures   {{ {safe(expr)} }}", "green", 4)
        for expr in c["invariants"]:
            view.para(f"invariant {{ {safe(expr)} }}", "white", 4)
        if c["is_total"] and not (c["requires"] or c["ensures"] or c["invariants"]):
            view.para("total     (terminating / non-vacuous handler)", "green", 4)
        if c["lean_signature"]:
            view.para("Lean 4:   " + safe(c["lean_signature"]), "gray", 4)


def render_terminal_exploits(
    view: View,
    playbooks: Sequence[Dict[str, Any]],
    *,
    title: str = "SOLANA EXPLOIT KNOWLEDGE BASE",
) -> None:
    """Display historic Solana exploit playbooks cleanly in the terminal."""
    items = [p for p in (playbooks or []) if isinstance(p, dict)]
    view.header(
        safe(title),
        f"{len(items)} historic Solana exploit playbook(s)",
    )
    if not items:
        view.write()
        view.note("No matching historic Solana exploit playbooks found.", "gray")
        return

    for pb in items:
        pb_id = safe(pb.get("id", "EXP-UNKNOWN"))
        name = safe(pb.get("name", ""))
        incident = safe(pb.get("incident", ""))
        year = pb.get("year")
        loss = safe(_format_loss_usd(pb.get("loss_usd")))
        rules = [safe(r) for r in (pb.get("rule_ids") or []) if str(r).strip()]
        rules_str = ", ".join(rules) if rules else "none"
        score = pb.get("match_score")
        signals = [safe(s) for s in (pb.get("matched_signals") or []) if str(s).strip()]

        meta_parts = [pb_id]
        if incident:
            inc_str = f"{incident} ({safe(year)})" if year and str(year) not in incident else incident
            meta_parts.append(inc_str)
        if loss and loss != "N/A":
            meta_parts.append(f"Loss: {loss}" if loss.startswith("$") else loss)
        if score is not None:
            meta_parts.append(f"Match: {safe(score)}")

        view.write()
        view.para("  ·  ".join(meta_parts), "amber", 2)
        if name:
            view.para(name, "white", 4)
        view.para(f"Linked rules: {rules_str}", "blue", 4)
        if signals:
            view.para("Matched signals: " + ", ".join(signals[:8]), "gray", 4)
        root_cause = safe(pb.get("root_cause", ""))
        if root_cause:
            view.para("Root cause: " + root_cause, "white", 4)
        checklist = [safe(item) for item in (pb.get("audit_checklist") or []) if str(item).strip()]
        if checklist:
            view.para("Audit checklist:", "green", 4)
            for chk in checklist:
                view.para("- " + chk, "gray", 6)
        guardrails = [safe(item) for item in (pb.get("false_positive_guardrails") or []) if str(item).strip()]
        if guardrails:
            view.para("False-positive guardrails (safe patterns):", "blue", 4)
            for gr in guardrails:
                view.para("- " + gr, "gray", 6)
        lean_inv = safe(pb.get("lean_invariant", ""))
        if lean_inv:
            view.para("Lean 4 invariant: " + lean_inv, "gray", 4)


def render_terminal_workspace_graph(
    view: View,
    graph: Dict[str, Any],
    *,
    title: str = "CROSS-FILE WORKSPACE CALL GRAPH",
) -> None:
    """Display the cross-file Solana workspace call graph, shared state, PDA namespaces, and helper guards."""
    g = graph if isinstance(graph, dict) else {}
    files_indexed = int(g.get("files_indexed", 0) or 0)
    edges = [e for e in (g.get("cross_file_edges") or []) if isinstance(e, dict)]
    shared = [s for s in (g.get("shared_state_accounts") or []) if isinstance(s, dict)]
    pdas = [p for p in (g.get("pda_namespaces") or []) if isinstance(p, dict)]
    helpers = [h for h in (g.get("helper_functions") or []) if isinstance(h, dict)]
    propagated = int(g.get("helper_checks_propagated", 0) or 0)

    view.header(
        safe(title),
        f"{files_indexed} file(s) indexed  ·  {len(edges)} cross-file edge(s)  ·  "
        f"{len(shared)} shared state(s)  ·  {len(pdas)} PDA namespace(s)",
    )
    view.para(
        f"Files: {files_indexed}  ·  Cross-file edges: {len(edges)}  ·  "
        f"Shared states: {len(shared)}  ·  PDA namespaces: {len(pdas)}  ·  "
        f"Helper guards propagated: {propagated}",
        "white",
        2,
    )

    if edges:
        view.write()
        view.para(f"CROSS-FILE CALL EDGES ({len(edges)})", "blue", 2)
        for edge in edges:
            caller_fn = safe(edge.get("caller_fn", "unknown"))
            caller_file = safe(edge.get("caller_file", ""))
            caller_line = safe(edge.get("caller_line", ""))
            callee_fn = safe(edge.get("callee_fn", "unknown"))
            callee_file = safe(edge.get("callee_file", ""))
            guards = [safe(x) for x in (edge.get("propagated_guards") or []) if str(x).strip()]
            caller_loc = f"{caller_file}:{caller_line}" if caller_file and caller_line else caller_file
            guard_note = f"  [guards: {', '.join(guards)}]" if guards else ""
            view.para(
                f"{caller_fn} ({caller_loc})  ->  {callee_fn} ({callee_file}){guard_note}",
                "green" if guards else "white",
                4,
            )
    else:
        view.write()
        view.note("No cross-file helper call edges detected in this workspace.", "gray")

    guarded_helpers = [
        h for h in helpers
        if (h.get("guards") or h.get("invokes_cpi") or h.get("checks_pda"))
    ]
    if guarded_helpers:
        view.write()
        view.para(f"INDEXED HELPER FUNCTIONS & GUARDS ({len(guarded_helpers)})", "blue", 2)
        for h in guarded_helpers:
            h_name = safe(h.get("name", "unknown"))
            h_file = safe(h.get("file", ""))
            h_line = safe(h.get("line", ""))
            h_loc = f"{h_file}:{h_line}" if h_file and h_line else h_file
            tags: List[str] = [safe(x) for x in (h.get("guards") or []) if str(x).strip()]
            if h.get("invokes_cpi"):
                tags.append("cpi_verified" if h.get("verifies_cpi_program_id") else "cpi_unverified")
            if h.get("checks_pda"):
                tags.append("pda_check")
            if h.get("checked_math"):
                tags.append("checked_math")
            tag_str = ", ".join(tags) if tags else "none"
            view.para(f"{h_name} ({h_loc})  ·  {tag_str}", "gray", 4)

    if shared:
        view.write()
        view.para(f"SHARED STATE ACCOUNTS ({len(shared)})", "blue", 2)
        for st in shared:
            st_name = safe(st.get("state", "unknown"))
            st_file = safe(st.get("file", ""))
            st_line = safe(st.get("line", ""))
            st_loc = f"{st_file}:{st_line}" if st_file and st_line else st_file
            cross_tag = "  [CROSS-FILE]" if st.get("cross_file_access") else ""
            view.para(f"{st_name} ({st_loc}){cross_tag}", "amber" if st.get("cross_file_access") else "white", 4)
            writers = [w for w in (st.get("writers") or []) if isinstance(w, dict)]
            readers = [r for r in (st.get("readers") or []) if isinstance(r, dict)]
            if writers:
                w_parts = []
                for w in writers:
                    w_name = safe(w.get("instruction", ""))
                    w_file = safe(w.get("file", ""))
                    w_guards = [safe(x) for x in (w.get("guards") or []) if str(x).strip()]
                    g_suffix = f"[{', '.join(w_guards)}]" if w_guards else "[no guards]"
                    w_parts.append(f"{w_name}@{w_file} {g_suffix}" if w_file else f"{w_name} {g_suffix}")
                view.para("Writers: " + "; ".join(w_parts), "gray", 6)
            if readers:
                r_parts = [
                    f"{safe(r.get('instruction', ''))}@{safe(r.get('file', ''))}"
                    if r.get("file")
                    else safe(r.get("instruction", ""))
                    for r in readers
                ]
                view.para("Readers: " + ", ".join(r_parts), "gray", 6)

    if pdas:
        view.write()
        view.para(f"PDA NAMESPACES ({len(pdas)})", "blue", 2)
        for pda in pdas:
            acct = safe(pda.get("account_name") or pda.get("account_type") or "pda")
            ctx = safe(pda.get("instruction") or pda.get("struct") or "")
            domain = safe(pda.get("domain_tag") or "-")
            sig = safe(pda.get("seed_signature") or ", ".join(str(x) for x in (pda.get("seeds_raw") or [])) or "-")
            bump = "bump" if pda.get("has_bump") else "NO BUMP"
            p_file = safe(pda.get("file", ""))
            p_line = safe(pda.get("line", ""))
            p_loc = f"{p_file}:{p_line}" if p_file and p_line else p_file
            view.para(
                f"{acct} ({ctx})  ·  domain={domain}  ·  seeds=[{sig}]  ·  {bump}  [{p_loc}]",
                "white" if pda.get("has_bump") else "amber",
                4,
            )


def render_terminal_poc(
    view: View,
    poc_suite: Dict[str, Any],
    *,
    written_paths: Optional[Sequence[Any]] = None,
) -> None:
    """Display generated offline Solana exploit PoC harnesses in the terminal."""
    suite = poc_suite if isinstance(poc_suite, dict) else {}
    target = safe(suite.get("target") or "unknown")
    harness = safe(suite.get("harness") or "litesvm")
    framework = safe(suite.get("framework") or "anchor")
    digest_short = safe(str(suite.get("audit_digest") or "")[:12])
    pocs = [p for p in (suite.get("pocs") or []) if isinstance(p, dict)]
    poc_count = int(suite.get("poc_count", len(pocs)) or len(pocs))

    view.header(
        f"EXPLOIT POC HARNESSES ({harness.upper()})",
        f"{target}  /  {poc_count} PoC(s)  ·  {framework}  ·  digest {digest_short or 'n/a'}",
    )
    note = safe(suite.get("note") or "")
    if note:
        view.para(note, "amber", 2)

    if not pocs:
        view.write()
        view.note(
            "No exploit PoC templates generated for the selected findings/severities. "
            "Pass --finding LC-001 (or /poc LC-001) to target a specific finding.",
            "gray",
        )
    else:
        for p in pocs:
            fid = safe(p.get("finding_id") or "LC-000")
            rid = safe(p.get("rule_id") or "")
            sev = safe(str(p.get("severity") or "high").lower())
            tone = SEV_TONES.get(sev, "amber")
            fname = safe(p.get("filename") or "")
            title = safe(p.get("title") or "")
            handler = safe(p.get("handler") or "")
            p_file = safe(p.get("file") or "")
            p_line = safe(p.get("line") or "")
            loc = f"{p_file}:{p_line}" if p_file and p_line else p_file
            status = safe(p.get("verification_status") or "generated_unexecuted_template")

            view.write()
            view.para(f"{fid}  {sev.upper()}  [{rid}]  ·  {fname}", tone, 2)
            if title:
                view.para(title, "white", 4)
            view.para(
                f"Handler: {handler or 'unknown'}"
                + (f" ({loc})" if loc else "")
                + f"  ·  harness: {harness}  ·  {status}",
                "blue",
                4,
            )
            steps = [safe(s) for s in (p.get("attack_steps") or []) if str(s).strip()]
            if steps:
                for idx, step in enumerate(steps, 1):
                    view.para(f"{idx}. {step}", "gray", 6)
            assertion = safe(p.get("expected_assertion") or "")
            if assertion:
                view.para("Expected assertion: " + assertion, "green", 4)

    if written_paths:
        paths_clean = [safe(str(p)) for p in written_paths]
        view.write()
        view.note(
            f"Wrote {len(paths_clean)} PoC file(s): " + ", ".join(paths_clean),
            "green",
        )


def render_terminal_bench(view: View, bench_result: Dict[str, Any]) -> None:
    """Display Solana Security & Lean 4 benchmark metrics cleanly in the terminal."""
    data = bench_result if isinstance(bench_result, dict) else {}
    summary = data.get("summary") if isinstance(data.get("summary"), dict) else {}
    by_suite = data.get("by_suite") if isinstance(data.get("by_suite"), dict) else {}
    lean_ver = data.get("lean_verification")
    suites = [safe(s) for s in (data.get("suites") or []) if str(s).strip()]
    cases = [c for c in (data.get("cases") or []) if isinstance(c, dict)]

    mode = safe(data.get("mode") or "deterministic")
    provider = safe(data.get("provider") or "")
    model = safe(data.get("model") or "")
    mode_lbl = (
        f"{mode} ({provider or 'default'}/{model or 'default'})"
        if mode == "byok_llm" and (provider or model)
        else mode
    )

    total_cases = int(summary.get("total_cases", len(cases)) or 0)
    tp = int(summary.get("tp", 0) or 0)
    fn = int(summary.get("fn", 0) or 0)
    fp = int(summary.get("fp", 0) or 0)
    tn = int(summary.get("tn", 0) or 0)
    prec = float(summary.get("precision", 0.0) or 0.0) * 100.0
    rec = float(summary.get("recall", 0.0) or 0.0) * 100.0
    f1 = float(summary.get("f1", 0.0) or 0.0) * 100.0
    fpr = float(summary.get("false_positive_rate", 0.0) or 0.0) * 100.0
    total_ms = float(summary.get("total_duration_ms", 0.0) or 0.0)
    avg_ms = float(summary.get("avg_duration_ms", 0.0) or 0.0)

    suites_str = ", ".join(suites) if suites else "none"
    view.header(
        "SOLANA SECURITY BENCHMARK",
        f"{total_cases} case(s)  ·  mode: {mode_lbl}  ·  suites: {suites_str}",
    )

    headline_tone = "green" if (total_cases > 0 and fn == 0 and fp == 0) else "amber"
    view.para(
        f"Precision: {prec:.1f}%  ·  Recall: {rec:.1f}%  ·  F1: {f1:.1f}%  ·  FPR: {fpr:.1f}%",
        headline_tone,
        2,
    )
    view.para(
        f"TP: {tp}  ·  FN: {fn}  ·  FP: {fp}  ·  TN: {tn}  ·  "
        f"Latency: {total_ms:.1f} ms ({avg_ms:.1f} ms/case)",
        "white",
        2,
    )

    if isinstance(lean_ver, dict):
        checked = int(lean_ver.get("cases_checked", 0) or 0)
        proved_ce = int(lean_ver.get("proved_or_counterexample", 0) or 0)
        vns = int(lean_ver.get("verified_no_sorry", 0) or 0)
        cep = int(lean_ver.get("counterexample_proved", 0) or 0)
        failed = int(lean_ver.get("failed", 0) or 0)
        thms = int(lean_ver.get("total_theorems", 0) or 0)
        zero_sorry = bool(lean_ver.get("zero_sorry_all", False))
        proof_rate = float(lean_ver.get("proof_rate", 0.0) or 0.0) * 100.0
        lean_ms = float(lean_ver.get("total_duration_ms", 0.0) or 0.0)
        lean_tone = "green" if (failed == 0 and zero_sorry) else "red"

        view.write()
        view.para("LEAN 4 VERIFICATION BENCHMARK", "blue", 2)
        view.para(
            f"{proved_ce}/{checked} proved/counterexample ({proof_rate:.1f}%)  ·  "
            f"VERIFIED_NO_SORRY: {vns}  ·  COUNTEREXAMPLE_PROVED: {cep}  ·  Failed: {failed}",
            lean_tone,
            4,
        )
        view.para(
            f"Theorems: {thms}  ·  Zero sorryAx all: {'YES' if zero_sorry else 'NO'}  ·  "
            f"Lean time: {lean_ms:.1f} ms",
            "gray",
            4,
        )

    if by_suite:
        view.write()
        view.para("PER-SUITE BREAKDOWN", "blue", 2)
        ordered_suites = [s for s in (data.get("suites") or []) if s in by_suite] + [
            s for s in by_suite if s not in (data.get("suites") or [])
        ]
        for s_name in ordered_suites:
            sm = by_suite.get(s_name) or {}
            sc = int(sm.get("total_cases", 0) or 0)
            stp = int(sm.get("tp", 0) or 0)
            sfn = int(sm.get("fn", 0) or 0)
            sfp = int(sm.get("fp", 0) or 0)
            stn = int(sm.get("tn", 0) or 0)
            sprec = float(sm.get("precision", 0.0) or 0.0) * 100.0
            srec = float(sm.get("recall", 0.0) or 0.0) * 100.0
            sfpr = float(sm.get("false_positive_rate", 0.0) or 0.0) * 100.0
            savg = float(sm.get("avg_duration_ms", 0.0) or 0.0)
            s_tone = "green" if (sfn == 0 and sfp == 0) else "amber"
            view.para(
                f"{safe(s_name):<12} {sc:>2} case(s)  ·  "
                f"TP={stp} FN={sfn} FP={sfp} TN={stn}  ·  "
                f"Prec={sprec:.1f}% Rec={srec:.1f}% FPR={sfpr:.1f}%  ·  {savg:.1f} ms/case",
                s_tone,
                4,
            )

    mismatches = [c for c in cases if str(c.get("outcome", "")).upper() in ("FN", "FP")]
    if mismatches:
        view.write()
        view.para(f"MISCLASSIFIED CASES ({len(mismatches)})", "red", 2)
        for c in mismatches:
            cid = safe(c.get("id") or c.get("name") or "unknown")
            outcome = safe(c.get("outcome") or "")
            rules = ", ".join(safe(r) for r in (c.get("rule_ids") or []) if str(r).strip()) or "none"
            view.para(f"{outcome}  {cid}  (rules: {rules})", "red", 4)
    elif total_cases > 0:
        view.write()
        view.note(
            f"All {total_cases} benchmark case(s) classified cleanly (0 false negatives, 0 false positives).",
            "green",
        )


def render_terminal_equiv(view: View, equiv_result: Dict[str, Any]) -> None:
    """Display cross-language Lean 4 equivalence check results cleanly in the terminal."""
    data = equiv_result if isinstance(equiv_result, dict) else {}
    verdict = safe(data.get("verdict") or "UNKNOWN")
    left = data.get("left") if isinstance(data.get("left"), dict) else {}
    right = data.get("right") if isinstance(data.get("right"), dict) else {}
    left_k = left.get("kernel") if isinstance(left.get("kernel"), dict) else {}
    right_k = right.get("kernel") if isinstance(right.get("kernel"), dict) else {}
    comparison = data.get("comparison") if isinstance(data.get("comparison"), dict) else {}

    left_lbl = f"{safe(left.get('language') or left_k.get('language') or '?')}:{safe(left.get('filename') or left.get('path') or left.get('target') or '?')}"
    right_lbl = f"{safe(right.get('language') or right_k.get('language') or '?')}:{safe(right.get('filename') or right.get('path') or right.get('target') or '?')}"
    verdict_upper = verdict.upper()
    tone = (
        "green"
        if "EQUIVALENT" in verdict_upper
        else ("amber" if "DIVERGENCE" in verdict_upper else "red")
    )
    view.header(
        "CROSS-LANGUAGE EQUIVALENCE (LEAN 4)",
        f"{left_lbl}  <=>  {right_lbl}",
    )
    view.para(f"Verdict: {verdict}", tone, 2)
    left_fam = safe(
        left_k.get("family")
        or left_k.get("operation_family")
        or left.get("family")
        or left.get("operation_family")
        or "unknown"
    )
    right_fam = safe(
        right_k.get("family")
        or right_k.get("operation_family")
        or right.get("family")
        or right.get("operation_family")
        or "unknown"
    )
    left_fn = safe(
        left_k.get("fn_name")
        or left_k.get("function")
        or left.get("fn_name")
        or left.get("function")
        or "?"
    )
    right_fn = safe(
        right_k.get("fn_name")
        or right_k.get("function")
        or right.get("fn_name")
        or right.get("function")
        or "?"
    )
    view.para(
        f"Left:  {left_fn} [{left_fam}]  ·  Right: {right_fn} [{right_fam}]",
        "white",
        2,
    )
    if data.get("lean_toolchain"):
        view.para(f"Toolchain: {safe(data['lean_toolchain'])}", "gray", 2)
    div_reasons = comparison.get("divergence_reasons")
    if isinstance(div_reasons, list) and div_reasons:
        for reason in div_reasons:
            if str(reason).strip():
                view.para(f"Divergence: {safe(reason)}", "amber", 2)
    else:
        summary = data.get("summary") or data.get("divergence_reason") or data.get("reason")
        if summary:
            view.para(safe(summary), "white", 2)
    witness = (
        comparison.get("witness")
        if comparison.get("witness") is not None
        else (data.get("counterexample") or data.get("witness"))
    )
    if witness:
        if isinstance(witness, dict):
            w_str = ", ".join(f"{safe(k)}={safe(v)}" for k, v in witness.items())
        else:
            w_str = safe(witness)
        view.para(f"Counterexample witness: {w_str}", "amber", 2)
    results = [r for r in (data.get("results") or []) if isinstance(r, dict)]
    if results:
        view.write()
        for item in results:
            st = safe(item.get("status") or "unknown").upper()
            st_tone = "green" if st == "PROVED" else "amber"
            view.para(f"{st}  {safe(item.get('theorem') or '')}", st_tone, 2)
            if item.get("conclusion") or item.get("summary"):
                view.para(safe(item.get("conclusion") or item.get("summary")), "white", 4)
            axioms = [safe(a) for a in (item.get("axioms") or []) if str(a).strip()]
            view.para("Axioms: " + (", ".join(axioms) if axioms else "none"), "gray", 4)
