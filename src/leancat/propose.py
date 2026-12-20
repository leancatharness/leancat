"""Formal Verification Triage & Lean 4 Proposal Engine (leancat.fv-plan.v1)."""
from __future__ import annotations

import re
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat.aeneas import analyze_aeneas_readiness
from leancat.analyze.contracts import compile_contract_to_lean_spec, parse_leancat_contracts
from leancat.analyze.detectors import (
    has_distinct_accounts_guard,
    has_tail_return_expr,
    is_authority_strictly_bound,
)
from leancat.analyze.rust_parser import AccountField, AccountsStruct, FunctionItem, ProgramIR
from leancat.common import fingerprint, safe_parse_int
from leancat.rattle_verify import build_rattle_fv_candidates
from leancat.rootbit_verify import build_rootbit_fv_candidates

BALANCE_NAMES = ("balance", "amount", "shares", "assets", "deposited", "staked", "supply", "reserve")
AUTHORITY_NAMES = (
    "authority",
    "owner",
    "admin",
    "governor",
    "operator",
    "pending_authority",
    "pending_owner",
    "pending_admin",
)

LEAN4_RESERVED_IDENTS = frozenset({
    "open", "end", "match", "with", "from", "return", "def", "theorem", "lemma",
    "axiom", "structure", "inductive", "namespace", "section", "variable", "variables",
    "universe", "universes", "import", "export", "private", "protected", "public",
    "partial", "unsafe", "opaque", "noncomputable", "abbrev", "instance", "class",
    "where", "extends", "deriving", "let", "have", "show", "by", "in", "do", "if",
    "then", "else", "for", "while", "try", "catch", "finally", "fun", "forall",
    "exists", "Prop", "Type", "Sort", "true", "false", "sorry", "admit", "attribute",
    "set_option", "example", "mutual", "macro", "syntax", "elab", "notation",
    "local", "scoped", "include", "omit", "State", "Vault", "ProtocolState", "ContractState",
    "AuditMetrics", "SvmBoundaryMetrics", "U64_MAX", "U64_MOD",
})

DEPOSIT_HANDLER_RE = re.compile(
    r"(?:^|_)(?:deposit|credit|stake|supply|mint|add_liquidity|fund|top_up)(?:$|_)",
    re.IGNORECASE,
)


def _extract_inclusive_range(body: str) -> Optional[Tuple[int, int]]:
    m = re.search(r"\(\s*(\d+)\s*\.\.=\s*(\d+)\s*\)\.contains\b", body)
    if m:
        lo_v = safe_parse_int(m.group(1))
        hi_v = safe_parse_int(m.group(2))
        if lo_v is not None and hi_v is not None:
            return lo_v, hi_v

    # Only pair lower (>=) and upper (<=) bounds that constrain the SAME variable
    lower_bounds: Dict[str, int] = {}
    upper_bounds: Dict[str, int] = {}

    for lm in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_.]*)\s*>=\s*(\d+)\b", body):
        v = safe_parse_int(lm.group(2))
        if v is not None:
            lower_bounds.setdefault(lm.group(1), v)
    for lm in re.finditer(r"\b(\d+)\s*<=\s*([A-Za-z_][A-Za-z0-9_.]*)\b", body):
        v = safe_parse_int(lm.group(1))
        if v is not None:
            lower_bounds.setdefault(lm.group(2), v)
    for lm in re.finditer(r"\brequire_gte!\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*(\d+)\b", body):
        v = safe_parse_int(lm.group(2))
        if v is not None:
            lower_bounds.setdefault(lm.group(1), v)

    for hm in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_.]*)\s*<=\s*(\d+)\b", body):
        v = safe_parse_int(hm.group(2))
        if v is not None:
            upper_bounds.setdefault(hm.group(1), v)
    for hm in re.finditer(r"\b(\d+)\s*>=\s*([A-Za-z_][A-Za-z0-9_.]*)\b", body):
        v = safe_parse_int(hm.group(1))
        if v is not None:
            upper_bounds.setdefault(hm.group(2), v)
    for hm in re.finditer(r"\brequire_lte!\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*(\d+)\b", body):
        v = safe_parse_int(hm.group(2))
        if v is not None:
            upper_bounds.setdefault(hm.group(1), v)

    for var, lo in lower_bounds.items():
        if var in upper_bounds:
            return lo, upper_bounds[var]
    return None


def _is_vacuous_handler(fn: FunctionItem) -> bool:
    body = fn.masked_body
    has_ok = bool(re.search(r"\bOk\s*\(", body)) or has_tail_return_expr(body)
    has_err = bool(re.search(r"\bErr\s*\(|err!\s*\(", body))
    has_req_false = bool(re.search(r"\brequire!\s*\(\s*false\b", body))
    rng = _extract_inclusive_range(body)
    inverted = rng is not None and rng[0] > rng[1]
    return (has_err and not has_ok) or has_req_false or inverted


def _has_authority_check(
    ir: ProgramIR,
    struct: AccountsStruct,
    field: AccountField,
    auth_field_names: Sequence[str],
    body: str,
) -> Tuple[bool, bool]:
    """Return (has_signer, has_authority_binding) using strict equality binding."""
    signers = [f for f in struct.fields if f.is_signer]
    has_signer = bool(signers) or bool(re.search(r"\.is_signer\b", body))
    if not has_signer:
        return False, False
    has_binding = is_authority_strictly_bound(struct, field, auth_field_names, body)
    return True, has_binding


def _has_sol008_on_fn(findings: Sequence[Dict[str, Any]], fn: FunctionItem) -> bool:
    for f in findings:
        if f.get("rule_id") != "SOL-008":
            continue
        for e in f.get("evidence", []):
            if e.get("file") == fn.file and fn.start_line <= int(e.get("line", 0)) <= fn.end_line:
                return True
    return False


def _is_balance_increasing_handler(fn: FunctionItem) -> bool:
    if DEPOSIT_HANDLER_RE.search(fn.name):
        return True
    body = fn.masked_body
    has_add = bool(re.search(r"\.(?:checked_add|saturating_add)\s*\(|\+=", body))
    has_sub = bool(re.search(r"\.(?:checked_sub|saturating_sub)\s*\(|-=", body))
    return has_add and not has_sub


def _related_finding_ids(findings: Sequence[Dict[str, Any]], file: str, line_lo: int, line_hi: int, rules: Sequence[str] = ()) -> List[str]:
    matched: List[str] = []
    for f in findings:
        if rules and f.get("rule_id") in rules:
            if any(e.get("file") == file for e in f.get("evidence", [])):
                matched.append(str(f["id"]))
                continue
        for e in f.get("evidence", []):
            if e.get("file") == file and line_lo <= int(e.get("line", 0)) <= line_hi:
                matched.append(str(f["id"]))
                break
    return sorted(set(matched))


def _sanitized_lean_ident(name: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not cleaned or cleaned[0].isdigit() or cleaned in LEAN4_RESERVED_IDENTS:
        cleaned = "fn_" + cleaned
    return cleaned


def _find_enclosing_function(ir: ProgramIR, finding: Dict[str, Any]) -> Optional[FunctionItem]:
    for ev in finding.get("evidence", []):
        efile = ev.get("file")
        eline = int(ev.get("line", 0))
        for fn in ir.functions:
            if fn.file == efile and fn.start_line <= eline <= fn.end_line:
                return fn
    return None


def build_fv_proposal(
    audit_report: Dict[str, Any],
    ir: ProgramIR,
) -> Dict[str, Any]:
    """Triage audit findings into Rust-only fixes vs. high-ROI Lean 4 verification candidates."""
    findings = audit_report.get("findings", [])
    aeneas_readiness = audit_report.get("aeneas_readiness")
    if not isinstance(aeneas_readiness, dict):
        aeneas_readiness = analyze_aeneas_readiness(ir)
    ready_fn_keys = {
        (str(r.get("file", "")), int(r.get("line", 0)), str(r.get("name", "")))
        for r in aeneas_readiness.get("ready_functions", [])
        if isinstance(r, dict)
    }
    refactor_hint_by_fn = {
        (str(r.get("file", "")), int(r.get("line", 0)), str(r.get("name", ""))): str(r.get("hint", ""))
        for r in aeneas_readiness.get("refactor_candidates", [])
        if isinstance(r, dict) and r.get("hint")
    }
    patch_only = [
        {
            "finding_id": f["id"],
            "rule_id": f["rule_id"],
            "severity": f["severity"],
            "title": f["title"],
            "reason": f.get("fv_rationale") or "Mechanical Solana/Anchor check best enforced directly in Rust.",
        }
        for f in findings
        if f.get("fv_recommendation") == "patch_only"
    ]

    candidates: List[Dict[str, Any]] = []
    seen_keys = set()

    def add_candidate(key: str, item: Dict[str, Any]) -> None:
        if key in seen_keys:
            return
        seen_keys.add(key)
        item["id"] = f"FV-{len(candidates) + 1:03d}"
        item["selected"] = True
        candidates.append(item)

    # 0. Developer-authored inline `/// @leancat` contracts -> P0 exact Lean 4 candidates
    contracts = parse_leancat_contracts(ir)
    contract_fn_keys = set()
    for contract in contracts:
        spec = compile_contract_to_lean_spec(contract, ir)
        model_spec = dict(spec)
        if model_spec.get("fn_name") in LEAN4_RESERVED_IDENTS:
            model_spec["fn_name"] = _sanitized_lean_ident(str(model_spec["fn_name"]))
        if isinstance(model_spec.get("bounds"), tuple) and len(model_spec["bounds"]) == 2:
            b0 = safe_parse_int(model_spec["bounds"][0])
            b1 = safe_parse_int(model_spec["bounds"][1])
            if b0 is not None and b1 is not None:
                model_spec["bounds"] = [b0, b1]
            else:
                model_spec.pop("bounds", None)

        clause_parts: List[str] = []
        if spec["requires_exprs"]:
            clause_parts.append("requires: " + " && ".join(spec["requires_exprs"]))
        if spec["ensures_exprs"]:
            clause_parts.append("ensures: " + " && ".join(spec["ensures_exprs"]))
        if spec["invariant_exprs"]:
            clause_parts.append("invariant: " + " && ".join(spec["invariant_exprs"]))
        if spec["is_total"]:
            clause_parts.append("total (non-vacuous progress)")
        guarantee = (
            f"Developer-authored `@leancat` contract for `{contract.target_name}`: "
            + ("; ".join(clause_parts) if clause_parts else "specified contract holds")
            + "."
        )

        ev_seen = set()
        ev_list: List[Dict[str, Any]] = []
        for cl in list(contract.requires) + list(contract.ensures) + list(contract.invariants):
            ek = (cl.file, int(cl.line))
            if ek not in ev_seen:
                ev_seen.add(ek)
                ev_list.append({"file": cl.file, "line": int(cl.line)})
        if (contract.file, int(contract.line)) not in ev_seen:
            ev_list.append({"file": contract.file, "line": int(contract.line)})

        line_lo = min(e["line"] for e in ev_list) if ev_list else contract.line
        line_hi = max(contract.line + 40, max(e["line"] for e in ev_list) if ev_list else contract.line)
        rel = _related_finding_ids(
            findings,
            contract.file,
            line_lo,
            line_hi,
            ("CONTRACT-001", "CONTRACT-002", "CONTRACT-003"),
        )
        add_candidate(
            f"inline_contract:{contract.file}:{contract.target_kind}:{contract.target_name}:{contract.line}",
            {
                "priority": "P0",
                "title": f"Inline `@leancat` contract for `{contract.target_name}` (`{contract.target_kind}`)",
                "guarantee": guarantee,
                "why_lean": (
                    "Developer-authored inline `@leancat` contracts declare exact protocol safety and liveness "
                    "properties right beside Rust code; Lean 4 machine-checks them with zero `sorryAx`."
                ),
                "related_findings": rel,
                "verification_tier": "inline_contract",
                "effort": "low",
                "lean_signature": str(spec["lean_signature"]),
                "assumptions": [
                    f"Inline `@leancat` contract declared at `{contract.file}:{contract.line}`.",
                    "Solana/Anchor runtime enforces transaction signatures and account ownership semantics.",
                ],
                "evidence": ev_list,
                "model_spec": model_spec,
            },
        )
        if contract.target_kind != "state_struct" and (
            contract.requires or contract.ensures or contract.invariants
        ):
            contract_fn_keys.add((contract.file, contract.target_name))

    # 1. Inspect every instruction for authorization, bounds, aliasing, vault accounting, and vacuity
    for fn in ir.instructions:
        struct = ir.accounts_structs.get(fn.context_struct or "")
        vacuous = _is_vacuous_handler(fn)
        rng = _extract_inclusive_range(fn.masked_body)
        fn_ident = _sanitized_lean_ident(fn.name)
        fn_refactor_hint = refactor_hint_by_fn.get((fn.file, fn.start_line, fn.name))
        has_inline_contract = (fn.file, fn.name) in contract_fn_keys

        def _with_refactor_hint(item: Dict[str, Any], hint: Optional[str] = fn_refactor_hint) -> Dict[str, Any]:
            if hint:
                item["aeneas_refactor_hint"] = hint
            return item

        if struct is not None:
            # Check for two mutable accounts of the same state type (transfer / aliasing conservation)
            mut_by_type: Dict[str, List[Any]] = {}
            for af in struct.fields:
                if af.is_mut and af.wrapper_type in {"Account", "InterfaceAccount"} and af.inner_type:
                    mut_by_type.setdefault(af.inner_type, []).append(af)
            for inner_type, afs in mut_by_type.items():
                if len(afs) >= 2:
                    n1, n2 = afs[0].name, afs[1].name
                    guards_distinct = has_distinct_accounts_guard(
                        n1, afs[0].constraints, n2, afs[1].constraints, fn.masked_body
                    )
                    uses_checked = not _has_sol008_on_fn(findings, fn)
                    rel = _related_finding_ids(findings, struct.file, struct.start_line, struct.end_line, ("SOL-004", "SOL-008"))
                    add_candidate(
                        f"transfer:{fn.name}:{inner_type}",
                        _with_refactor_hint({
                            "priority": "P0",
                            "title": f"Balance conservation & anti-aliasing for `{fn.name}` ({inner_type})",
                            "guarantee": (
                                f"For every valid transfer in `{fn.name}`, total `{inner_type}` balance across "
                                f"`{n1}` and `{n2}` is conserved (`from' + to' = from + to`) and no account aliasing inflates supply."
                            ),
                            "why_lean": (
                                "Universal conservation across all u64 balances and account-aliasing states is a "
                                "mathematical invariant that unit tests cannot exhaustively cover."
                            ),
                            "related_findings": rel,
                            "verification_tier": "abstract_state_model",
                            "effort": "low",
                            "lean_signature": (
                                f"theorem {fn_ident}_conserves_total "
                                f"(fromBal toBal amt : Nat) (distinct : Bool) : ..."
                            ),
                            "assumptions": [
                                "Anchor account deserialization and serialization follow Solana runtime semantics.",
                                "Accounts are initialized and owned by this program.",
                            ],
                            "evidence": [
                                {"file": fn.file, "line": fn.start_line},
                                {"file": struct.file, "line": afs[0].line},
                            ],
                            "model_spec": {
                                "kind": "transfer_conservation",
                                "fn_name": fn_ident,
                                "guards_distinct": guards_distinct,
                                "uses_checked_math": uses_checked,
                                "vacuous": vacuous,
                            },
                        }),
                    )

            # Check for single mutable state account with authority and/or balance or bounded field
            for af in struct.fields:
                if has_inline_contract:
                    break
                if not af.is_mut or af.is_init:
                    continue
                state = ir.state_structs.get(af.inner_type or "")
                if not state:
                    continue
                auth_fields = [sf for sf in state.fields if sf.name.lower() in AUTHORITY_NAMES]
                bal_fields = [sf for sf in state.fields if any(b in sf.name.lower() for b in BALANCE_NAMES)]

                if auth_fields:
                    auth_name = auth_fields[0].name
                    has_signer, has_binding = _has_authority_check(
                        ir, struct, af, [sf.name for sf in auth_fields], fn.masked_body
                    )
                    uses_checked = not _has_sol008_on_fn(findings, fn)
                    rel = _related_finding_ids(
                        findings,
                        struct.file,
                        struct.start_line,
                        struct.end_line,
                        ("SOL-001", "SOL-003", "SOL-012"),
                    )
                    if bal_fields:
                        is_deposit = _is_balance_increasing_handler(fn)
                        if is_deposit:
                            vault_guarantee = (
                                f"Only the stored `{auth_name}` signing for `{fn.name}` may credit `{state.name}.{bal_fields[0].name}`, "
                                f"balances never overflow, and every eligible positive deposit succeeds (non-vacuous)."
                            )
                        else:
                            vault_guarantee = (
                                f"Only the stored `{auth_name}` signing for `{fn.name}` may reduce `{state.name}.{bal_fields[0].name}`, "
                                f"balances never underflow, and every eligible positive request succeeds (non-vacuous)."
                            )
                        # Vault / withdrawal or deposit authorization + solvency + non-vacuity
                        add_candidate(
                            f"vault:{fn.name}:{state.name}",
                            _with_refactor_hint({
                                "priority": "P0",
                                "title": f"Vault authorization, solvency & non-vacuity for `{fn.name}` (`{state.name}`)",
                                "guarantee": vault_guarantee,
                                "why_lean": (
                                    "Pairs authorization safety with eligible progress so vacuous guards or missing "
                                    "authority bindings are caught with machine-checked proof or counterexample."
                                ),
                                "related_findings": rel,
                                "verification_tier": "abstract_state_model",
                                "effort": "low",
                                "lean_signature": (
                                    f"theorem {fn_ident}_only_authorized_and_progress "
                                    f"(s : {state.name}State) (caller amt : Nat) : ..."
                                ),
                                "assumptions": [
                                    f"`{af.name}` is an already-initialized `{state.name}` account owned by this program.",
                                    "Solana runtime enforces transaction signature validity for `Signer<'info>` accounts.",
                                    "No external CPI re-entrancy or Token-2022 transfer hooks alter vault balances.",
                                ],
                                "evidence": [
                                    {"file": fn.file, "line": fn.start_line},
                                    {"file": struct.file, "line": af.line},
                                    {"file": state.file, "line": auth_fields[0].line},
                                ],
                                "model_spec": {
                                    "kind": "vault_accounting",
                                    "fn_name": fn_ident,
                                    "state_name": _sanitized_lean_ident(state.name),
                                    "has_signer": has_signer,
                                    "has_authority_binding": has_binding,
                                    "vacuous": vacuous,
                                    "uses_checked_math": uses_checked,
                                },
                            }),
                        )
                    else:
                        # Authority-controlled config / limit update (only claim [lo, hi] when actually extracted)
                        if rng is not None:
                            lo, hi = rng
                            upd_title = f"Authority, bounds & non-vacuous progress for `{fn.name}` (`{state.name}`)"
                            upd_guarantee = (
                                f"Only `{state.name}.{auth_name}` signing `{fn.name}` can update the stored value "
                                f"within [{lo}, {hi}], and every authorized in-range call succeeds and stores the exact requested value."
                            )
                            upd_why = (
                                "Verifies all three coupled properties simultaneously: signer-to-stored-authority binding, "
                                "inclusive boundary preservation, and non-vacuous reachability for valid inputs."
                            )
                        else:
                            lo, hi = 0, 0
                            upd_title = f"Authority & non-vacuous progress for `{fn.name}` (`{state.name}`)"
                            upd_guarantee = (
                                f"Only `{state.name}.{auth_name}` signing `{fn.name}` can update `{state.name}`, "
                                f"and every authorized call succeeds (non-vacuous)."
                            )
                            upd_why = (
                                "Verifies signer-to-stored-authority binding together with non-vacuous reachability "
                                "for authorized updates."
                            )
                        add_candidate(
                            f"auth_update:{fn.name}:{state.name}",
                            _with_refactor_hint({
                                "priority": "P0",
                                "title": upd_title,
                                "guarantee": upd_guarantee,
                                "why_lean": upd_why,
                                "related_findings": rel,
                                "verification_tier": "abstract_state_model",
                                "effort": "low",
                                "lean_signature": (
                                    f"theorem {fn_ident}_authorized_and_bounded "
                                    f"(cfg : {state.name}State) (caller next : Nat) : ..."
                                ),
                                "assumptions": [
                                    f"`{af.name}` is an already-initialized valid `{state.name}` account.",
                                    "PDA uniqueness and account initialization instructions are outside supplied scope.",
                                    "Anchor `has_one` and `Signer` macro semantics hold at runtime.",
                                ],
                                "evidence": [
                                    {"file": fn.file, "line": fn.start_line},
                                    {"file": struct.file, "line": af.line},
                                    {"file": state.file, "line": auth_fields[0].line},
                                ],
                                "model_spec": {
                                    "kind": "bounded_authority_update",
                                    "fn_name": fn_ident,
                                    "state_name": _sanitized_lean_ident(state.name),
                                    "lo": lo,
                                    "hi": hi,
                                    "has_range_guard": rng is not None,
                                    "has_signer": has_signer,
                                    "has_authority_binding": has_binding,
                                    "vacuous": vacuous,
                                },
                            }),
                        )

        # Standalone vacuity check if not already covered
        if vacuous and not any(c["model_spec"].get("fn_name") == fn_ident for c in candidates):
            add_candidate(
                f"vacuous:{fn.name}",
                _with_refactor_hint({
                    "priority": "P0",
                    "title": f"Non-vacuity / reachability check for `{fn.name}`",
                    "guarantee": f"Instruction `{fn.name}` admits at least one eligible input that returns `Ok(())`.",
                    "why_lean": "Prevents vacuous safety theorems where authorization 'holds' only because every call fails.",
                    "related_findings": _related_finding_ids(findings, fn.file, fn.start_line, fn.end_line, ("SOL-012",)),
                    "verification_tier": "abstract_state_model",
                    "effort": "low",
                    "lean_signature": f"theorem {fn_ident}_progress_witness : ∃ x, {fn_ident}Model x = some _",
                    "assumptions": ["Abstract transition model of handler return paths."],
                    "evidence": [{"file": fn.file, "line": fn.start_line}],
                    "model_spec": {
                        "kind": "vacuous_check",
                        "fn_name": fn_ident,
                        "vacuous": True,
                    },
                }),
            )

    # 2. Pure Rust math helpers -> Tier 2 Aeneas/Charon candidates!
    for fn in ir.functions:
        if not fn.is_pure_math:
            continue
        fn_ident = _sanitized_lean_ident(fn.name)
        rel = _related_finding_ids(findings, fn.file, fn.start_line, fn.end_line, ("SOL-008", "SOL-010"))
        has_checked = "checked_" in fn.masked_body or "try_from" in fn.masked_body
        has_lossy_cast = bool(re.search(r"\bas\s+(u8|u16|u32|u64|i32|i64)\b", fn.masked_body))
        is_aeneas_ready = (fn.file, fn.start_line, fn.name) in ready_fn_keys
        math_item: Dict[str, Any] = {
            "priority": "P1" if not rel else "P0",
            "title": f"Pure Rust arithmetic & bounds verification for `{fn.name}` (Aeneas-ready)",
            "guarantee": (
                f"Pure Rust helper `{fn.name}` never overflows, divides by zero, or silently truncates "
                f"across its valid input domain and rounds conservatively."
            ),
            "why_lean": (
                "Pure numeric Rust functions without Anchor macro boilerplate can be translated directly "
                "to Lean 4 via Charon + Aeneas for compiler-backed code-to-proof linkage."
            ),
            "related_findings": rel,
            "verification_tier": "aeneas_rust_core_candidate",
            "aeneas_ready": is_aeneas_ready,
            "effort": "medium",
            "lean_signature": f"theorem {fn_ident}_no_overflow_and_bounded (a b : Nat) : ...",
            "assumptions": [
                "Tier 1 checks a bounded arithmetic model; Tier 2 links directly to Rust MIR via Charon + Aeneas.",
            ],
            "evidence": [{"file": fn.file, "line": fn.start_line}],
            "model_spec": {
                "kind": "math_bounds",
                "fn_name": fn_ident,
                "uses_checked_math": has_checked,
                "has_lossy_cast": has_lossy_cast,
            },
        }
        math_hint = refactor_hint_by_fn.get((fn.file, fn.start_line, fn.name))
        if math_hint:
            math_item["aeneas_refactor_hint"] = math_hint
        add_candidate(f"math:{fn.file}:{fn.name}", math_item)

    # 2b. Newly detected DeFi/math & cross-instruction protocol invariants
    #     (SOL-019, SOL-020, SOL-022, SOL-025, SOL-035, SOL-041)
    for f in findings:
        rule_id = str(f.get("rule_id", ""))
        if rule_id not in {"SOL-019", "SOL-020", "SOL-022", "SOL-025", "SOL-035", "SOL-041"}:
            continue
        enclosing = _find_enclosing_function(ir, f)
        ev_list = [
            {"file": e["file"], "line": int(e["line"])}
            for e in f.get("evidence", [])
            if isinstance(e, dict) and "file" in e and "line" in e
        ]
        if rule_id == "SOL-019":
            fn_label = enclosing.name if enclosing else "div_mul_calc"
            fn_ident = _sanitized_lean_ident(fn_label)
            add_candidate(
                f"defi:div_mul:{fn_ident}",
                {
                    "priority": "P0",
                    "title": f"Division-before-multiplication precision audit for `{fn_label}`",
                    "guarantee": (
                        f"Multiplying before dividing in `{fn_label}` strictly dominates `(a / b) * c ≤ (a * c) / b` "
                        f"and prevents integer truncation to zero on small/mid-size inputs."
                    ),
                    "why_lean": (
                        "Universal integer rounding inequalities across all `Nat` inputs and concrete precision-loss "
                        "counterexamples are cleanly machine-checked in Lean 4."
                    ),
                    "related_findings": [str(f["id"])],
                    "verification_tier": "abstract_state_model",
                    "effort": "low",
                    "lean_signature": (
                        f"theorem {fn_ident}_mul_before_div_dominates (a b c : Nat) : "
                        f"(a / b) * c ≤ (a * c) / b"
                    ),
                    "assumptions": [
                        "Intermediate product `a * c` is widened (e.g. `u128`) and checked against overflow in Rust.",
                        "Denominator `b > 0` is enforced before division.",
                    ],
                    "evidence": ev_list or [{"file": enclosing.file, "line": enclosing.start_line}] if enclosing else ev_list,
                    "model_spec": {
                        "kind": "div_before_mul_precision",
                        "fn_name": fn_ident,
                        "has_div_before_mul": True,
                    },
                },
            )
        elif rule_id == "SOL-020":
            fn_label = enclosing.name if enclosing else "vault_deposit"
            fn_ident = _sanitized_lean_ident(fn_label)
            add_candidate(
                f"defi:share_inflation:{fn_ident}",
                {
                    "priority": "P0",
                    "title": f"Vault share inflation & non-zero share minting for `{fn_label}`",
                    "guarantee": (
                        f"Share calculation in `{fn_label}` resists first-depositor donation rounding attacks "
                        f"via virtual offset and strictly rejects any zero-share mint (`shares > 0`)."
                    ),
                    "why_lean": (
                        "Proves both the exact first-depositor zero-share attack counterexample on unprotected math "
                        "and the strict positivity invariant of the virtual-offset guarded formula."
                    ),
                    "related_findings": [str(f["id"])],
                    "verification_tier": "abstract_state_model",
                    "effort": "low",
                    "lean_signature": (
                        f"theorem {fn_ident}_protected_shares_nonzero "
                        f"(deposit totalSupply totalAssets virtualOffset out : Nat) : 0 < out"
                    ),
                    "assumptions": [
                        "Vault accounting tracks `total_assets` and `total_supply` monotonically across deposits.",
                        "ERC-4626-style virtual offset and `require!(shares > 0, ...)` are enforced in Rust.",
                    ],
                    "evidence": ev_list,
                    "model_spec": {
                        "kind": "share_inflation_guard",
                        "fn_name": fn_ident,
                        "has_inflation_vuln": True,
                    },
                },
            )
        elif rule_id == "SOL-022":
            fn_label = enclosing.name if enclosing else "token2022_deposit"
            fn_ident = _sanitized_lean_ident(fn_label)
            add_candidate(
                f"defi:token2022_fee:{fn_ident}",
                {
                    "priority": "P0",
                    "title": f"Token-2022 transfer-fee balance conservation for `{fn_label}`",
                    "guarantee": (
                        f"Accounting in `{fn_label}` credits only actual vault balance delta `post - pre` "
                        f"(`preBal + credited = postBal`), preventing insolvency under Token-2022 transfer fees."
                    ),
                    "why_lean": (
                        "Formally contrasts nominal-amount over-crediting insolvency against exact post-minus-pre "
                        "delta conservation across arbitrary transfer amounts and fee rates."
                    ),
                    "related_findings": [str(f["id"])],
                    "verification_tier": "abstract_state_model",
                    "effort": "low",
                    "lean_signature": (
                        f"theorem {fn_ident}_delta_credit_conserves_solvency "
                        f"(preBal postBal credited : Nat) : preBal + credited = postBal"
                    ),
                    "assumptions": [
                        "Vault token account is reloaded via `.reload()?` after the `token_interface` transfer CPI.",
                        "No concurrent mutation alters the vault balance between pre- and post-transfer reads.",
                    ],
                    "evidence": ev_list,
                    "model_spec": {
                        "kind": "token2022_fee_conservation",
                        "fn_name": fn_ident,
                        "credits_nominal": True,
                    },
                },
            )
        elif rule_id == "SOL-025":
            fn_label = enclosing.name if enclosing else "paused_handler"
            fn_ident = _sanitized_lean_ident(fn_label)
            add_candidate(
                f"defi:pause_invariant:{fn_ident}",
                {
                    "priority": "P0",
                    "title": f"Cross-instruction emergency pause invariant for `{fn_label}`",
                    "guarantee": (
                        f"Every fund-moving/mutating instruction including `{fn_label}` strictly rejects "
                        f"execution whenever protocol state has `paused = true`."
                    ),
                    "why_lean": (
                        "Cross-instruction invariants must hold across the entire state-transition system, "
                        "not only on a subset of handlers."
                    ),
                    "related_findings": [str(f["id"])],
                    "verification_tier": "abstract_state_model",
                    "effort": "low",
                    "lean_signature": (
                        f"theorem {fn_ident}_guarded_blocks_when_paused "
                        f"(s s' : ProtocolState) (amt : Nat) : s.paused = false"
                    ),
                    "assumptions": [
                        "Emergency pause flag lives on the canonical protocol state account validated by Anchor.",
                    ],
                    "evidence": ev_list,
                    "model_spec": {
                        "kind": "cross_instruction_pause",
                        "fn_name": fn_ident,
                        "missing_pause_guard": True,
                    },
                },
            )
        elif rule_id == "SOL-035":
            fn_label = enclosing.name if enclosing else "spot_price_quote"
            fn_ident = _sanitized_lean_ident(fn_label)
            add_candidate(
                f"defi:spot_oracle:{fn_ident}",
                {
                    "priority": "P0",
                    "title": f"Flash-loan spot-oracle manipulation bound for `{fn_label}`",
                    "guarantee": (
                        f"Valuation in `{fn_label}` resists single-transaction spot-reserve flash-loan "
                        f"inflation and enforces bounded oracle deviation (`spot * 10000 ≤ twap * (10000 + maxBps)`)."
                    ),
                    "why_lean": (
                        "Proves both a concrete single-transaction flash-loan reserve-skew counterexample "
                        "on spot reserve pricing and the bounded-deviation safety invariant of a TWAP/oracle guard."
                    ),
                    "related_findings": [str(f["id"])],
                    "verification_tier": "abstract_state_model",
                    "effort": "low",
                    "lean_signature": (
                        f"theorem {fn_ident}_guarded_price_within_band "
                        f"(spot twap maxBps out : Nat) : "
                        f"0 < out ∧ out = twap ∧ spot * 10000 ≤ out * (10000 + maxBps)"
                    ),
                    "assumptions": [
                        "Spot pool reserves can be atomically skewed within a single transaction via flash loans.",
                        "TWAP or external oracle (Pyth / Switchboard) feeds enforce freshness and confidence bounds.",
                    ],
                    "evidence": ev_list or ([{"file": enclosing.file, "line": enclosing.start_line}] if enclosing else []),
                    "model_spec": {
                        "kind": "spot_oracle_manipulation",
                        "fn_name": fn_ident,
                        "uses_spot_reserves": True,
                    },
                },
            )
        elif rule_id == "SOL-041":
            fn_label = enclosing.name if enclosing else "vec_handler"
            fn_ident = _sanitized_lean_ident(fn_label)
            add_candidate(
                f"liveness:bounded_vec:{fn_ident}",
                {
                    "priority": "P0",
                    "title": f"Bounded Vec capacity & CU-liveness invariant for `{fn_label}`",
                    "guarantee": (
                        f"On-chain `Vec` mutations in `{fn_label}` enforce a strict capacity cap (`len < maxLen`) "
                        f"so per-instruction iteration cost remains within Solana's compute-unit budget "
                        f"(`len' * stepCu ≤ maxCu`)."
                    ),
                    "why_lean": (
                        "Proves both a concrete CU-exhaustion lockup counterexample on unbounded `Vec` growth "
                        "and the universal capacity-bounded liveness invariant under Solana compute limits."
                    ),
                    "related_findings": [str(f["id"])],
                    "verification_tier": "abstract_state_model",
                    "effort": "low",
                    "lean_signature": (
                        f"theorem {fn_ident}_bounded_push_preserves_cu_budget "
                        f"(len maxLen stepCu maxCu len' : Nat) : "
                        f"len' ≤ maxLen ∧ {fn_ident}LoopCost len' stepCu ≤ maxCu"
                    ),
                    "assumptions": [
                        "Each loop iteration over a `Vec` element consumes at most `stepCu` sBPF compute units.",
                        "Configured capacity cap `maxLen` satisfies `maxLen * stepCu ≤ maxCu`.",
                    ],
                    "evidence": ev_list or ([{"file": enclosing.file, "line": enclosing.start_line}] if enclosing else []),
                    "model_spec": {
                        "kind": "bounded_vec_liveness",
                        "fn_name": fn_ident,
                        "unbounded_vec": True,
                    },
                },
            )

    # 3. Lean 4 native codebase proposals (e.g., Lean-SVM Solana programs, Lean 4 proof repos)
    lean_ir = getattr(ir, "lean_ir", None)
    if lean_ir is not None and getattr(lean_ir, "files", None):
        lsum = lean_ir.summary_dict()
        sorry_cnt = int(lsum["sorry_count"])
        ax_cnt = int(lsum["custom_axiom_count"])
        esc_cnt = (
            int(lsum["native_decide_count"])
            + int(lsum["implemented_by_count"])
            + int(lsum["extern_count"])
            + int(lsum["unsafe_count"])
        )
        thm_cnt = int(lsum["theorem_count"])
        lean_findings = [f["id"] for f in findings if str(f.get("rule_id", "")).startswith("LEAN-")]
        first_lean_file = sorted(lean_ir.files.keys())[0]

        add_candidate(
            "lean:soundness_audit",
            {
                "priority": "P0",
                "title": (
                    f"Lean 4 soundness & axiom-boundary audit "
                    f"({thm_cnt} theorems across {len(lean_ir.files)} files)"
                ),
                "guarantee": (
                    "Every headline theorem typechecks cleanly with zero `sorryAx`, zero unreviewed custom "
                    "axioms, and zero unverified `@[implemented_by]`/`unsafe`/`native_decide` kernel escapes."
                ),
                "why_lean": (
                    "Even a large Lean 4 proof suite can lose soundness if a single `sorry`, inconsistent custom "
                    "axiom, or `@[implemented_by]` override slips into a transitive dependency."
                ),
                "related_findings": lean_findings,
                "verification_tier": "lean4_native_audit",
                "effort": "low" if sorry_cnt == 0 else "medium",
                "lean_signature": (
                    "theorem repo_soundness_gate (sorryCount escapeCount customAxioms : Nat) : "
                    "sorryCount = 0 ∧ escapeCount = 0"
                ),
                "assumptions": [
                    f"Target repo toolchain: `{lean_ir.toolchain or 'unpinned'}`.",
                    "Static source scan checks all ingested .lean files; full `lake build` requires the repo's pinned toolchain and dependencies.",
                ],
                "evidence": [{"file": first_lean_file, "line": 1}],
                "model_spec": {
                    "kind": "lean_repo_audit",
                    "theorem_count": thm_cnt,
                    "sorry_count": sorry_cnt,
                    "custom_axiom_count": ax_cnt,
                    "escape_count": esc_cnt,
                    "partial_def_count": int(lsum["partial_def_count"]),
                    "print_axioms_count": int(lsum["print_axioms_count"]),
                },
            },
        )

        if lsum.get("uses_lean_svm"):
            add_candidate(
                "lean:svm_trust_boundary",
                {
                    "priority": "P0" if (ax_cnt > 0 or int(lsum["partial_def_count"]) > 0) else "P1",
                    "title": "Lean-SVM Solana entrypoint termination & `#print axioms` hygiene audit",
                    "guarantee": (
                        "Every Lean-SVM sBPF definition is total (zero `partial def`s), zero kernel escapes "
                        "cross the sBPF boundary, and headline theorems enforce `#print axioms` hygiene."
                    ),
                    "why_lean": (
                        "For Solana programs compiled from Lean 4 (lean-svm), the highest residual risk sits at "
                        "the boundary between total verified transitions, `partial def` termination gaps, "
                        "kernel escapes, and transitive axiom hygiene."
                    ),
                    "related_findings": [
                        f["id"]
                        for f in findings
                        if f.get("rule_id") in {"LEAN-002", "LEAN-003", "LEAN-004", "LEAN-006"}
                    ],
                    "verification_tier": "lean4_svm_boundary",
                    "effort": "medium",
                    "lean_signature": (
                        "theorem svm_total_termination_and_axiom_hygiene : "
                        "partialDefCount = 0 ∧ kernelEscapeCount = 0 ∧ printAxiomsCount > 0"
                    ),
                    "assumptions": [
                        "Requires reviewing `lean-svm` compiler version, termination measures, and `#print axioms` outputs.",
                    ],
                    "evidence": [{"file": first_lean_file, "line": 1}],
                    "model_spec": {
                        "kind": "lean_svm_boundary",
                        "theorem_count": thm_cnt,
                        "sorry_count": sorry_cnt,
                        "custom_axiom_count": ax_cnt,
                        "escape_count": esc_cnt,
                        "partial_def_count": int(lsum["partial_def_count"]),
                        "print_axioms_count": int(lsum["print_axioms_count"]),
                    },
                },
            )

    # 4. Rootbit (.root) Solana DSL proposals (contracts & RB-001..RB-007 exploit counterexamples)
    rootbit_ir = getattr(ir, "rootbit_ir", None)
    if rootbit_ir is not None and getattr(rootbit_ir, "files", None):
        rb_candidates = build_rootbit_fv_candidates(rootbit_ir, findings)
        for rbc in rb_candidates:
            rb_spec = rbc.get("model_spec") if isinstance(rbc.get("model_spec"), dict) else {}
            rb_key = (
                f"rootbit:{rbc.get('template') or rb_spec.get('kind', 'rb')}:"
                f"{rbc.get('source_file', '')}:{rbc.get('target_name', '')}:"
                f"{rb_spec.get('rule_id', '')}:{rbc.get('title', '')}"
            )
            add_candidate(rb_key, dict(rbc))

    # 5. Rattle (.rt) Solana proposals (contracts & RAT-001..RAT-008 exploit counterexamples)
    rattle_ir = getattr(ir, "rattle_ir", None)
    if rattle_ir is not None and getattr(rattle_ir, "files", None):
        rat_candidates = build_rattle_fv_candidates(rattle_ir, findings)
        for ratc in rat_candidates:
            rat_spec = ratc.get("model_spec") if isinstance(ratc.get("model_spec"), dict) else {}
            rat_key = (
                f"rattle:{ratc.get('template') or rat_spec.get('kind', 'rat')}:"
                f"{ratc.get('source_file', '')}:{ratc.get('target_name', '')}:"
                f"{rat_spec.get('rule_id', '')}:{ratc.get('title', '')}"
            )
            add_candidate(rat_key, dict(ratc))

    proposal: Dict[str, Any] = {
        "format": "leancat.fv-plan.v1",
        "stage": "draft",
        "scope": "verification_proposal_not_formal_proof",
        "target": audit_report["target"],
        "audit_sha256": audit_report["audit_sha256"],
        "source_sha256": audit_report["source_sha256"],
        "triage": {
            "patch_only_count": len(patch_only),
            "lean_candidate_count": len(candidates),
            "patch_only_findings": patch_only,
            "aeneas_ready_count": int(aeneas_readiness.get("ready_count", 0)),
            "aeneas_refactorable_count": int(aeneas_readiness.get("refactorable_count", 0)),
        },
        "candidates": candidates,
        "not_claimed": [
            "formal_proof_completed",
            "source_to_model_equivalence",
        ],
    }
    proposal["proposal_sha256"] = compute_proposal_digest(proposal)
    return proposal


def compute_proposal_digest(proposal: Dict[str, Any]) -> str:
    canonical = {k: v for k, v in proposal.items() if k != "proposal_sha256"}
    return fingerprint(canonical)


def make_fv_approval(proposal: Dict[str, Any], selected_ids: Optional[Sequence[str]] = None) -> Dict[str, Any]:
    proposal_sha = compute_proposal_digest(proposal)
    if selected_ids is None:
        chosen = [c["id"] for c in proposal.get("candidates", []) if c.get("selected", True)]
    else:
        valid_ids = {c["id"] for c in proposal.get("candidates", [])}
        missing = [cid for cid in selected_ids if cid not in valid_ids]
        if missing:
            raise ValueError(f"unknown candidate id(s): {', '.join(missing)}")
        chosen = list(selected_ids)
    if not chosen:
        raise ValueError("select at least one Lean verification candidate to approve")
    return {
        "format": "leancat.fv-approval.v1",
        "scope": "review_approval_not_a_proof",
        "proposal_sha256": proposal_sha,
        "audit_sha256": proposal["audit_sha256"],
        "source_sha256": proposal["source_sha256"],
        "approved_candidates": chosen,
    }


def verify_fv_approval(
    proposal: Dict[str, Any],
    approval: Dict[str, Any],
    current_source_hashes: Dict[str, str],
) -> List[str]:
    if proposal.get("format") != "leancat.fv-plan.v1":
        raise ValueError("expected a leancat.fv-plan.v1 proposal")
    if approval.get("format") != "leancat.fv-approval.v1":
        raise ValueError("expected a leancat.fv-approval.v1 approval receipt")
    if proposal.get("source_sha256") != current_source_hashes:
        raise ValueError("source files changed since the verification proposal was created")
    expected_sha = compute_proposal_digest(proposal)
    if approval.get("proposal_sha256") != expected_sha:
        raise ValueError("approval digest does not match the current verification proposal")
    if approval.get("source_sha256") != current_source_hashes:
        raise ValueError("approval source hashes do not match current files")
    approved = approval.get("approved_candidates", [])
    if not isinstance(approved, list) or not approved:
        raise ValueError("approval contains no approved candidates")
    valid_ids = {c["id"] for c in proposal.get("candidates", [])}
    if any(cid not in valid_ids for cid in approved):
        raise ValueError("approval references unknown candidate IDs")
    return list(approved)
