"""Attack-surface privilege matrix, state-mutation graph, and mainnet readiness grading."""
from __future__ import annotations

import re
from collections import Counter
from typing import Any, Dict, List, Set

from leancat.analyze.deep_detectors import _account_aliases, _find_pause_guard_gaps
from leancat.analyze.detectors import AuditFinding, SEVERITY_ORDER
from leancat.analyze.rust_parser import FunctionItem, ProgramIR

CPI_EXTRACT_RE = re.compile(
    r"\b("
    r"invoke_signed|invoke|"
    r"(?:anchor_spl::)?(?:token|token_2022|token_interface|spl_token|spl_token_2022)::"
    r"(?:transfer_checked|transfer|mint_to|burn|close_account|approve|revoke|set_authority|sync_native)|"
    r"system_program::(?:transfer|create_account|allocate|assign)|"
    r"associated_token::(?:create|create_idempotent)"
    r")\s*\("
)

RISK_WEIGHTS = {
    "critical": 50,
    "high": 25,
    "medium": 12,
    "low": 4,
    "info": 1,
}


def _extract_cpis(masked_body: str) -> List[str]:
    found: List[str] = []
    seen: Set[str] = set()
    for m in CPI_EXTRACT_RE.finditer(masked_body):
        name = m.group(1)
        if name.startswith("anchor_spl::"):
            name = name[len("anchor_spl::") :]
        if name not in seen:
            seen.add(name)
            found.append(name)
    if not found and "CpiContext::new" in masked_body:
        found.append("CpiContext::new")
    return found


def _finding_links_to_instruction(
    finding: AuditFinding, fn: FunctionItem, ir: ProgramIR
) -> bool:
    struct = ir.accounts_structs.get(fn.context_struct or "")
    if finding.evidence:
        primary = finding.evidence[0]
        if primary.file == fn.file and fn.start_line <= primary.line <= fn.end_line:
            return True
        if struct and primary.file == struct.file and struct.start_line <= primary.line <= struct.end_line:
            return True
        # If primary evidence belongs to a different instruction body, do not attribute to this instruction
        primary_in_other_fn = any(
            other is not fn
            and primary.file == other.file
            and other.start_line <= primary.line <= other.end_line
            for other in ir.instructions
        )
        if primary_in_other_fn:
            return False
        for ev in finding.evidence[1:]:
            if ev.file == fn.file and fn.start_line <= ev.line <= fn.end_line:
                return True
            if struct and ev.file == struct.file and struct.start_line <= ev.line <= struct.end_line:
                return True
    if f"`{fn.name}`" in finding.title:
        return True
    if struct and f"`{struct.name}`" in finding.title:
        return True
    return False


def _compute_state_mutations(ir: ProgramIR) -> List[Dict[str, Any]]:
    # Compute pause-guard gaps per (state_name) -> set of unchecked mutator instruction names
    gap_writers_by_state: Dict[str, Set[str]] = {}
    for state, _pf, _checked, unchecked in _find_pause_guard_gaps(ir):
        gap_writers_by_state.setdefault(state.name, set()).update(fn.name for fn in unchecked)

    mutations: List[Dict[str, Any]] = []
    for state in sorted(ir.state_structs.values(), key=lambda s: (s.name, s.file)):
        unchecked_for_state = gap_writers_by_state.get(state.name, set())
        for sf in state.fields:
            writers: List[str] = []
            for fn in ir.instructions:
                if not fn.context_struct:
                    continue
                struct = ir.accounts_structs.get(fn.context_struct)
                if not struct:
                    continue
                mut_fields = [
                    af
                    for af in struct.fields
                    if af.inner_type == state.name and af.is_mut
                ]
                if not mut_fields:
                    continue

                aliases = _account_aliases(fn.masked_body)
                wrote = False
                for af in mut_fields:
                    names = [af.name] + aliases.get(af.name, [])
                    name_alt = "|".join(re.escape(n) for n in dict.fromkeys(names))
                    if re.search(
                        rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.{re.escape(sf.name)}\s*"
                        rf"(?:=(?!=)|\+=|-=|\*=|/=)",
                        fn.masked_body,
                    ):
                        wrote = True
                        break
                    if re.search(
                        rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.{re.escape(sf.name)}\."
                        rf"(?:push|pop|insert|remove|clear|extend|copy_from_slice)\s*\(",
                        fn.masked_body,
                    ):
                        wrote = True
                        break
                    if re.search(
                        rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.set_inner\s*\(",
                        fn.masked_body,
                    ):
                        wrote = True
                        break
                if wrote and fn.name not in writers:
                    writers.append(fn.name)

            if writers:
                mutations.append(
                    {
                        "state": state.name,
                        "field": sf.name,
                        "writers": writers,
                        "has_pause_guard_gap": any(w in unchecked_for_state for w in writers),
                    }
                )
    return mutations


def _compute_readiness(findings: List[AuditFinding]) -> Dict[str, Any]:
    counts = Counter(f.severity for f in findings)
    crit = counts.get("critical", 0)
    high = counts.get("high", 0)
    med = counts.get("medium", 0)
    low = counts.get("low", 0)
    info = counts.get("info", 0)

    raw_score = (
        crit * RISK_WEIGHTS["critical"]
        + high * RISK_WEIGHTS["high"]
        + med * RISK_WEIGHTS["medium"]
        + low * RISK_WEIGHTS["low"]
        + info * RISK_WEIGHTS["info"]
    )
    risk_score = min(100, max(0, raw_score))

    if crit >= 1 or high >= 2:
        grade = "BLOCK_MAINNET"
        rationale = (
            f"Deployment blocked: {crit} critical and {high} high severity finding(s) detected "
            f"(risk score {risk_score}/100)."
        )
    elif high >= 1 or med >= 3:
        grade = "NEEDS_REMEDIATION"
        rationale = (
            f"Remediation required before mainnet: {high} high and {med} medium severity finding(s) "
            f"detected (risk score {risk_score}/100)."
        )
    elif med >= 1 or low >= 1:
        grade = "CONDITIONAL_PASS"
        rationale = (
            f"No critical or high findings; {med} medium and {low} low severity finding(s) require "
            f"review (risk score {risk_score}/100)."
        )
    else:
        grade = "PASS_STATIC_GATE"
        rationale = (
            "Zero critical, high, medium, or low static vulnerabilities detected "
            "(passes deterministic static gate; not a formal proof of correctness)."
        )

    return {
        "grade": grade,
        "risk_score": risk_score,
        "rationale": rationale,
    }


def build_attack_surface(ir: ProgramIR, findings: List[AuditFinding]) -> Dict[str, Any]:
    """Build instruction privilege matrix, state-mutation map, privilege summary, and readiness verdict."""
    instruction_rows: List[Dict[str, Any]] = []
    unsigned_mutators = 0
    cpi_instructions = 0

    for fn in ir.instructions:
        struct = ir.accounts_structs.get(fn.context_struct or "")
        signers = [f.name for f in struct.fields if f.is_signer] if struct else []
        mut_accounts = [f.name for f in struct.fields if f.is_mut] if struct else []
        cpis = _extract_cpis(fn.masked_body)

        if mut_accounts and not signers:
            unsigned_mutators += 1
        if cpis:
            cpi_instructions += 1

        linked_findings = [
            f for f in findings if _finding_links_to_instruction(f, fn, ir)
        ]
        finding_ids: List[str] = []
        seen_ids: Set[str] = set()
        for lf in linked_findings:
            fid = lf.id or lf.rule_id
            if fid not in seen_ids:
                seen_ids.add(fid)
                finding_ids.append(fid)

        if linked_findings:
            risk = min(
                (lf.severity for lf in linked_findings),
                key=lambda sev: SEVERITY_ORDER.get(sev, 9),
            )
        else:
            risk = "low"

        instruction_rows.append(
            {
                "name": fn.name,
                "file": fn.file,
                "line": fn.start_line,
                "signers": signers,
                "mut_accounts": mut_accounts,
                "cpis": cpis,
                "finding_ids": finding_ids,
                "risk": risk,
            }
        )

    state_mutations = _compute_state_mutations(ir)
    pure_math_helpers = sum(1 for fn in ir.functions if fn.is_pure_math)
    privilege_summary = {
        "total_instructions": len(ir.instructions),
        "unsigned_mutators": unsigned_mutators,
        "cpi_instructions": cpi_instructions,
        "pure_math_helpers": pure_math_helpers,
    }
    readiness = _compute_readiness(findings)

    return {
        "instructions": instruction_rows,
        "state_mutations": state_mutations,
        "privilege_summary": privilege_summary,
        "readiness": readiness,
    }
