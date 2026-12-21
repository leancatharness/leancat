"""Deterministic Solana Rattle (`.rt`) & AnTT security and formal-contract detectors (`RAT-001`–`RAT-008`)."""
from __future__ import annotations

import re
from pathlib import PurePosixPath
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from leancat.analyze.detectors import AuditFinding, EvidenceRef
from leancat.analyze.rattle_parser import (
    RattleContract,
    RattleEscape,
    RattleFn,
    RattleIR,
    RattleProgram,
    RattleReceipt,
    _HEX64_RE,
    _find_matching,
    _infer_sibling_rt_key,
    _parse_int_literal,
)

RATTLE_RULE_TAXONOMY: Dict[str, Tuple[str, str]] = {
    "RAT-001": ("CWE-754", "Rattle: Unproven or Contradicted Native Formal Contract"),
    "RAT-002": ("CWE-285", "Rattle: Unverified Solana Extern Syscall or Account Boundary"),
    "RAT-003": ("CWE-345", "Rattle: Sentinel State-Zeroing or Missing Tag Discriminant Guard"),
    "RAT-004": ("CWE-682", "Rattle: Unchecked Fixed-Width Arithmetic or Division-Before-Multiplication"),
    "RAT-005": ("CWE-354", "Rattle: AnTT Soundness Escape or Receipt SHA-256 Drift"),
    "RAT-006": ("CWE-787", "Rattle: Unsafe Pointer Cast, Unbounded Loop, or sBPF Stack Overflow"),
    "RAT-007": ("CWE-840", "Rattle: Protocol-Level Economic Vulnerability Beyond Local Contracts"),
    "RAT-008": ("CWE-570", "Rattle: Vacuous Precondition or Deadlocked Total Function"),
}

_U64_MAX = (1 << 64) - 1
_TYPE_MAX: Dict[str, int] = {
    "u8": (1 << 8) - 1,
    "u16": (1 << 16) - 1,
    "u32": (1 << 32) - 1,
    "u64": _U64_MAX,
    "u128": (1 << 128) - 1,
    "usize": _U64_MAX,
}
_UNSIGNED_TYPES = frozenset(_TYPE_MAX.keys())

_PURE_LOG_SYSCALLS = frozenset({
    "sol_log",
    "sol_log_",
    "sol_log_64",
    "sol_log_64_",
    "sol_log_compute_units",
    "sol_log_compute_units_",
    "sol_log_slice",
    "sol_log_pubkey",
    "sol_log_data",
    "log",
    "log_u64",
    "log_64",
})

# Low-level `rattle-svm` runtime intrinsics (logging, abort, clock, rent, raw memory, PDA math)
# that are NOT themselves Solana CPI/account authorization boundaries.
_NON_BOUNDARY_SOL_CALLS = _PURE_LOG_SYSCALLS | frozenset({
    "abort",
    "sol_abort",
    "slot",
    "rent",
    "clock",
    "load_u8",
    "load_u16",
    "load_u32",
    "load_u64",
    "load_u128",
    "store_u8",
    "store_u16",
    "store_u32",
    "store_u64",
    "store_u128",
    "memcpy",
    "memmove",
    "memset",
    "source_hash",
    "source_sha256",
    "try_find_program_address",
    "create_program_address",
    "sol_try_find_program_address",
    "sol_create_program_address",
})

_HEAP_PTR_BASE_RE = re.compile(
    r"\b(?:HEAP|CPI_IX|CPI_METAS|CPI_INFOS|CPI_DATA|CPI_SEEDS|CPI_SIGNERS|CPI_ADDRESS|CPI_BUMP|"
    r"META_DATA|LAUNCH_ACCOUNTS|SEGMENTS|ACC_[A-Z0-9_]+)\b"
)

_SAFE_MATH_MARKERS = (
    "checked_add",
    "checked_sub",
    "checked_mul",
    "checked_div",
    "checked_rem",
    "saturating_add",
    "saturating_sub",
    "saturating_mul",
    "wide_mul",
    "mul_div",
    "muldiv",
    "as u128",
    ": u128",
    "u128::from",
)

_ATOM_RE_STR = r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*(?:\[\s*[0-9A-Za-z_]+\s*\])?"
_ATOM_RE = re.compile(rf"^{_ATOM_RE_STR}$")


def _snippet(files: Dict[str, str], relpath: str, line: int) -> str:
    lines = files.get(relpath, "").splitlines()
    if 1 <= line <= len(lines):
        return lines[line - 1].strip()
    return ""


def _normalize_unicode_ops(expr: str) -> str:
    """Normalize Rattle/AnTT Unicode logic & comparison operators to ASCII equivalents."""
    s = expr
    replacements = (
        ("∧", " && "),
        ("∨", " || "),
        ("¬", "!"),
        ("≡", " == "),
        ("≠", " != "),
        ("≤", " <= "),
        ("≥", " >= "),
        ("⇒", " => "),
        ("→", " => "),
    )
    for src, dst in replacements:
        s = s.replace(src, dst)
    return s


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        wraps = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level_logical(expr: str, op: str) -> List[str]:
    """Split `expr` on top-level `&&` or `||` outside parens/brackets/braces."""
    s = _strip_outer_parens(expr)
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    i = 0
    n = len(s)
    olen = len(op)
    while i < n:
        ch = s[i]
        if ch in "([{":
            depth += 1
            cur.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
            i += 1
        elif depth == 0 and s.startswith(op, i):
            item = "".join(cur).strip()
            if item:
                parts.append(_strip_outer_parens(item))
            cur = []
            i += olen
        else:
            cur.append(ch)
            i += 1
    tail = "".join(cur).strip()
    if tail:
        parts.append(_strip_outer_parens(tail))
    return parts


def _split_top_level_cmp(expr: str) -> Optional[Tuple[str, str, str]]:
    """Split a comparison expression on the first top-level relational operator."""
    s = _strip_outer_parens(_normalize_unicode_ops(expr))
    ops = ("==", "!=", "<=", ">=", "<", ">")
    depth = 0
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            # Skip `=>` and `->`
            if s.startswith("=>", i) or s.startswith("->", i):
                i += 2
                continue
            for op in ops:
                if s.startswith(op, i):
                    if op == "<" and i + 1 < n and s[i + 1] == "=":
                        continue
                    if op == ">" and ((i + 1 < n and s[i + 1] == "=") or (i > 0 and s[i - 1] in "=-")):
                        continue
                    lhs = _strip_outer_parens(s[:i])
                    rhs = _strip_outer_parens(s[i + len(op) :])
                    return lhs, op, rhs
        i += 1
    return None


def _parse_num_or_const(tok: str, consts: Dict[str, int]) -> Optional[int]:
    s = _strip_outer_parens(tok).strip()
    if s in ("u8::MAX", "U8_MAX"):
        return _TYPE_MAX["u8"]
    if s in ("u16::MAX", "U16_MAX"):
        return _TYPE_MAX["u16"]
    if s in ("u32::MAX", "U32_MAX"):
        return _TYPE_MAX["u32"]
    if s in ("u64::MAX", "U64_MAX"):
        return _TYPE_MAX["u64"]
    if s in ("u128::MAX", "U128_MAX"):
        return _TYPE_MAX["u128"]
    if s.startswith("-") and s[1:].strip().isdigit():
        return -int(s[1:].strip())
    v = _parse_int_literal(s)
    if v is not None:
        return v
    return consts.get(s)


def _negate_op(op: str) -> str:
    return {
        "==": "!=",
        "!=": "==",
        "<": ">=",
        "<=": ">",
        ">": "<=",
        ">=": "<",
    }.get(op, op)


def _flip_op(op: str) -> str:
    return {
        "==": "==",
        "!=": "!=",
        "<": ">",
        "<=": ">=",
        ">": "<",
        ">=": "<=",
    }.get(op, op)


def _canonical_atom(expr: str) -> str:
    return re.sub(r"\s+", "", _strip_outer_parens(expr))


def _strip_contracts_from_masked_body(masked_body: str) -> str:
    """Blank out `requires [name] { ... }`, `ensures [name] { ... }`, `invariant [name] { ... }` in masked body."""
    chars = list(masked_body)
    n = len(masked_body)
    kw_re = re.compile(r"\b(?:requires|ensures|invariant)\b")
    pos = 0
    while pos < n:
        m = kw_re.search(masked_body, pos)
        if not m:
            break
        if m.start() > 0 and masked_body[m.start() - 1] in ".:":
            pos = m.end()
            continue
        cur = m.end()
        if cur < n and masked_body[cur] == "!":
            pos = m.end()
            continue
        while cur < n and masked_body[cur].isspace():
            cur += 1
        if cur < n and masked_body[cur] == "[":
            c_end = _find_matching(masked_body, cur, "[", "]")
            if c_end != -1:
                cur = c_end + 1
                while cur < n and masked_body[cur].isspace():
                    cur += 1
        if cur < n and masked_body[cur] == "{":
            b_end = _find_matching(masked_body, cur, "{", "}")
            if b_end != -1:
                for k in range(m.start(), b_end + 1):
                    if chars[k] != "\n":
                        chars[k] = " "
                pos = b_end + 1
                continue
        pos = m.end()
    return "".join(chars)


# ---------------------------------------------------------------------------
# Receipt matching helpers (shared by RAT-001 and RAT-005)
# ---------------------------------------------------------------------------


def _resolve_receipt_targets(
    receipt: RattleReceipt,
    ir: RattleIR,
) -> List[Tuple[str, str, Optional[RattleProgram]]]:
    """Map each `(ref_key, expected_hash)` in `receipt.source_hashes` to a `RattleProgram` (if present)."""
    progs_by_path = {p.file: p for p in ir.programs}
    progs_by_name: Dict[str, List[RattleProgram]] = {}
    progs_by_stem: Dict[str, List[RattleProgram]] = {}
    for p in ir.programs:
        pp = PurePosixPath(p.file)
        progs_by_name.setdefault(pp.name, []).append(p)
        progs_by_stem.setdefault(pp.stem, []).append(p)

    rdir = PurePosixPath(receipt.file).parent
    rprefix = "" if str(rdir) in ("", ".") else f"{rdir}/"
    sibling_path = _infer_sibling_rt_key(receipt.file)

    resolved: List[Tuple[str, str, Optional[RattleProgram]]] = []
    for ref_key, expected_hash in sorted(receipt.source_hashes.items()):
        prog: Optional[RattleProgram] = None
        if ref_key in progs_by_path:
            prog = progs_by_path[ref_key]
        elif f"{rprefix}{ref_key}" in progs_by_path:
            prog = progs_by_path[f"{rprefix}{ref_key}"]
        elif ref_key == sibling_path and sibling_path in progs_by_path:
            prog = progs_by_path[sibling_path]
        else:
            ref_p = PurePosixPath(ref_key)
            cands = progs_by_name.get(ref_p.name, [])
            if len(cands) == 1:
                prog = cands[0]
            else:
                scands = progs_by_stem.get(ref_p.stem, [])
                if len(scands) == 1:
                    prog = scands[0]
                elif len(ir.programs) == 1 and ref_p.suffix == ".rt":
                    prog = ir.programs[0]
        resolved.append((ref_key, expected_hash, prog))
    return resolved


def _program_receipt_status(
    prog: RattleProgram,
    ir: RattleIR,
) -> Tuple[bool, bool, Optional[RattleReceipt]]:
    """Return `(has_clean_matching_receipt, has_any_receipt_for_prog, matched_receipt)`."""
    has_any = False
    fallback_receipt: Optional[RattleReceipt] = None
    sibling_stems = {PurePosixPath(prog.file).stem}
    prog_dir = str(PurePosixPath(prog.file).parent)

    for r in ir.receipts:
        if r.kind == "project" and not r.source_hashes and r.verdict == "unknown":
            continue
        targets = _resolve_receipt_targets(r, ir)
        matched_hash: Optional[str] = None
        for _, expected_hash, tprog in targets:
            if tprog is not None and tprog.file == prog.file:
                matched_hash = expected_hash
                break

        # Sibling receipt with no hashes at all (e.g. a verdict-only `.verdict` file)
        r_p = PurePosixPath(r.file)
        is_sibling = str(r_p.parent) == prog_dir and r_p.stem in sibling_stems

        if matched_hash is not None or is_sibling:
            has_any = True
            if fallback_receipt is None:
                fallback_receipt = r
            is_clean = (
                r.verdict == "verified"
                and not r.has_holes
                and not r.has_custom_axioms
                and not r.parse_error
                and not prog.escapes
                and matched_hash is not None
                and bool(_HEX64_RE.fullmatch(matched_hash))
                and matched_hash.lower() == prog.sha256.lower()
            )
            if is_clean:
                return True, True, r

    return False, has_any, fallback_receipt


# ---------------------------------------------------------------------------
# RAT-001: Unproven / dropped or contradicted native contracts
# ---------------------------------------------------------------------------


def _ensures_contradicted_by_body(fn: RattleFn) -> Optional[Tuple[RattleContract, int, str]]:
    """Detect when a function returns raw zero/sentinel while `ensures` unconditionally requires positive/preserved output."""
    if not fn.contracts:
        return None
    ensures_list = [c for c in fn.contracts if c.kind == "ensures"]
    if not ensures_list:
        return None

    zero_returns: List[Tuple[int, str]] = list(fn.sentinel_returns)
    for rline, rexpr in fn.return_exprs:
        s = rexpr.strip()
        if re.fullmatch(r"0(?:u8|u16|u32|u64|u128|usize)?", s):
            zero_returns.append((rline, s))
    if not zero_returns:
        return None

    for c in ensures_list:
        norm = _normalize_unicode_ops(c.expr)
        # If ensures has a disjunction or implication (e.g. error/sentinel branch allowed), skip contradiction check
        if "||" in norm or "=>" in norm or "Err" in norm or "None" in norm:
            continue
        conjuncts = _split_top_level_logical(norm, "&&")
        for conj in conjuncts:
            cmp_parts = _split_top_level_cmp(conj)
            if not cmp_parts:
                continue
            lhs, op, rhs = cmp_parts
            l_can = _canonical_atom(lhs)
            r_can = _canonical_atom(rhs)
            # Case 1: `result > 0` / `result >= 1` / `0 < result` while body returns `0`
            requires_pos = (
                (l_can == "result" and op == ">" and r_can == "0")
                or (l_can == "result" and op == ">=" and r_can == "1")
                or (r_can == "result" and op == "<" and l_can == "0")
                or (r_can == "result" and op == "<=" and l_can == "1")
            )
            if requires_pos:
                for rline, rexpr in zero_returns:
                    if not rexpr.startswith("["):
                        return c, rline, rexpr
            # Case 2: `result[0] == <nonzero>` / `result[0] == state[0]` / `result[0] > 0` while body returns `[0; N]`
            requires_nonzero_tag = (
                (l_can == "result[0]" and op == "==" and r_can not in ("0", "0u64"))
                or (r_can == "result[0]" and op == "==" and l_can not in ("0", "0u64"))
                or (l_can == "result[0]" and op in (">", ">=") and r_can in ("0", "1"))
                or (l_can == "result[0]" and op == "!=" and r_can == "0")
                or (l_can == "state.new[0]" and op == "==" and r_can == "state.old[0]")
            )
            if requires_nonzero_tag and fn.sentinel_returns:
                rline, rexpr = fn.sentinel_returns[0]
                return c, rline, rexpr
    return None


def _check_rat001_contracts(
    prog: RattleProgram,
    ir: RattleIR,
    files: Dict[str, str],
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    has_contracts_or_total = bool(prog.contracts) or any(fn.is_total for fn in prog.functions)
    if not has_contracts_or_total:
        return findings

    # 1. Body directly contradicts declared `ensures`
    contradicted_fns: Set[str] = set()
    for fn in prog.functions:
        contra = _ensures_contradicted_by_body(fn)
        if contra is not None:
            contract, rline, rexpr = contra
            contradicted_fns.add(fn.name)
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-001",
                    title=f"Function `{fn.name}` contradicts declared `ensures` contract via `{rexpr}` return",
                    severity="critical",
                    category="Formal Verification / Broken Contract",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Function `{fn.name}` declares `{contract.raw[:100]}` but returns `{rexpr}` "
                        f"at line {rline}, violating the postcondition."
                    ),
                    root_cause=(
                        "Rattle `requires`/`ensures` clauses are only enforced when discharged by AnTT/`rattlec`; "
                        "returning a zero/sentinel value on an unchecked branch breaks the stated postcondition."
                    ),
                    attack_scenario=(
                        f"Callers or downstream composability contracts relying on `{fn.name}`'s `ensures` "
                        f"guarantee receive `{rexpr}` instead of a valid post-state or explicit revert."
                    ),
                    recommendation=(
                        f"Either return an explicit error / preserve state invariants on all paths or discharge "
                        f"the exact contract with AnTT and commit the matching `.axioms`/`.verdict` receipt."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale="Prove the concrete counterexample violating `ensures` and verify the patched kernel in Lean 4.",
                    evidence=[
                        EvidenceRef(contract.file, contract.line, _snippet(files, contract.file, contract.line)),
                        EvidenceRef(fn.file, rline, _snippet(files, fn.file, rline)),
                    ],
                )
            )

    # 2. Native contracts / `#[total]` declared with NO clean matching receipt
    has_clean_receipt, has_any_receipt, matched_receipt = _program_receipt_status(prog, ir)
    if not has_clean_receipt:
        # Avoid redundant RAT-001 when RAT-005 will report escape hatches or SHA-256 drift on the existing receipt,
        # unless the receipt itself explicitly says `unverified`/`failed` with no escapes/drift, OR there is no receipt at all.
        receipt_has_rat005_issue = False
        if matched_receipt is not None:
            if (
                matched_receipt.has_holes
                or matched_receipt.has_custom_axioms
                or matched_receipt.parse_error
                or bool(prog.escapes)
            ):
                receipt_has_rat005_issue = True
            else:
                for _, expected_hash, tprog in _resolve_receipt_targets(matched_receipt, ir):
                    if tprog is not None and tprog.file == prog.file and expected_hash.lower() != prog.sha256.lower():
                        receipt_has_rat005_issue = True
                        break

        if not has_any_receipt or (not receipt_has_rat005_issue and not contradicted_fns):
            first_line = (
                prog.contracts[0].line
                if prog.contracts
                else next((fn.line for fn in prog.functions if fn.is_total), 1)
            )
            detail = (
                f"no matching `.verdict`/`.axioms` verification receipt covers `{prog.file}`"
                if not has_any_receipt
                else f"receipt `{matched_receipt.file}` has verdict `{matched_receipt.verdict}` without a verified SHA-256 match"
            )
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-001",
                    title=f"Unproven native Rattle contracts in `{prog.file}` (missing verified AnTT receipt)",
                    severity="high",
                    category="Formal Verification / Unproven Contract",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"`{prog.file}` declares {len(prog.contracts)} formal contract clause(s) "
                        f"and {sum(1 for fn in prog.functions if fn.is_total)} `#[total]` function(s), "
                        f"but {detail}."
                    ),
                    root_cause=(
                        "Native `requires`/`ensures`/`#[total]` annotations in `.rt` files are erased before sBPF "
                        "execution and provide zero runtime protection unless backed by a clean, hash-matched "
                        "AnTT `.verdict`/`.axioms` proof receipt."
                    ),
                    attack_scenario=(
                        "A modified or unverified `.rt` program can ship with stale or dropped specifications "
                        "that were never proved, giving false assurance while executing unchecked sBPF bytecode."
                    ),
                    recommendation=(
                        "Run AnTT/`rattlec` verification with zero holes and zero custom axioms, commit the "
                        "matching `.axioms`/`.verdict` receipt with the exact SHA-256 of the `.rt` file, or "
                        "independently verify the contract in Lean 4 via `leancat verify`."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale="Independently discharge the Rattle `requires`/`ensures` contract in Lean 4 (`0 sorryAx`).",
                    evidence=[EvidenceRef(prog.file, first_line, _snippet(files, prog.file, first_line))],
                )
            )

    return findings


# ---------------------------------------------------------------------------
# Workspace context helpers (shared across multi-file Rattle programs)
# ---------------------------------------------------------------------------


def _collect_workspace_consts(prog: RattleProgram, ir: Optional[RattleIR]) -> Dict[str, int]:
    """Merge integer constants from `prog` and sibling programs in `ir` (including `BASE + OFF`)."""
    consts: Dict[str, int] = {}
    progs = list(ir.programs) if ir is not None else [prog]
    for p in progs:
        consts.update(p.consts)
    consts.update(prog.consts)
    # Resolve simple derived `const NAME: u64 = BASE + OFFSET;` declarations
    derived_re = re.compile(
        r"\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*[A-Za-z0-9_]+\s*=\s*"
        r"([A-Za-z_][A-Za-z0-9_]*)\s*\+\s*([0-9][0-9_]*|0x[0-9a-fA-F_]+)\s*;"
    )
    for p in progs:
        for m in derived_re.finditer(p.masked_source):
            name, base_tok, off_tok = m.group(1), m.group(2), m.group(3)
            if name not in consts and base_tok in consts:
                off = _parse_int_literal(off_tok)
                if off is not None:
                    consts[name] = consts[base_tok] + off
    return consts


def _collect_workspace_field_bounds(
    prog: RattleProgram,
    ir: Optional[RattleIR],
    consts: Dict[str, int],
) -> Tuple[Dict[str, Tuple[Optional[int], Optional[int]]], Dict[str, int]]:
    """Infer validated `(lo, hi)` bounds on struct fields and upper bounds on `d + FIELD` offsets."""
    field_bounds: Dict[str, Tuple[Optional[int], Optional[int]]] = {}
    offset_uppers: Dict[str, int] = {}
    progs = list(ir.programs) if ir is not None else [prog]

    for p in progs:
        # Infer `MAX_<FIELD>` upper bounds when `<field>` is validated against `MAX_<FIELD>`
        for cname, cval in p.consts.items():
            if cname.startswith("MAX_") and cval >= 0:
                base_field = cname[4:]
                if base_field in consts and re.search(
                    rf">\s*{re.escape(cname)}\b", p.masked_source
                ):
                    prev = offset_uppers.get(base_field)
                    if prev is None or cval < prev:
                        offset_uppers[base_field] = cval

        # Track validated assignments `cfg.<field> = <var>;` where `<var>` has dominating bounds
        for fn in p.functions:
            fn_facts = _build_fn_domain_facts(fn, consts)
            for am in re.finditer(
                r"\b[A-Za-z_][A-Za-z0-9_]*\.([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*;",
                fn.masked_body,
            ):
                fld, rhs_var = am.group(1), am.group(2)
                lo = fn_facts.get_lower(rhs_var)
                hi = fn_facts.get_upper(rhs_var)
                if lo is not None or hi is not None:
                    if fld not in field_bounds:
                        field_bounds[fld] = (lo, hi)
                    else:
                        plo, phi = field_bounds[fld]
                        nlo = min(plo, lo) if (plo is not None and lo is not None) else None
                        nhi = max(phi, hi) if (phi is not None and hi is not None) else None
                        field_bounds[fld] = (nlo, nhi)

    return field_bounds, offset_uppers


def _collect_caller_param_bounds(
    prog: RattleProgram,
    consts: Dict[str, int],
) -> Dict[str, Dict[int, Tuple[Optional[int], Optional[int]]]]:
    """For non-pub/internal functions in `prog`, propagate sound `(lo, hi)` bounds held at ALL call sites."""
    fn_by_name = {fn.name: fn for fn in prog.functions}
    call_sites: Dict[str, List[List[Tuple[Optional[int], Optional[int]]]]] = {}

    for caller in prog.functions:
        caller_facts = _build_fn_domain_facts(caller, consts)
        clean = _strip_contracts_from_masked_body(caller.masked_body)
        if_spans = _collect_if_branch_spans(clean)
        for cm in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", clean):
            callee = cm.group(1)
            if callee not in fn_by_name or callee == caller.name:
                continue
            target_fn = fn_by_name[callee]
            if target_fn.is_pub or target_fn.is_entrypoint or target_fn.is_extern:
                continue
            open_p = cm.end() - 1
            close_p = _find_matching(clean, open_p, "(", ")")
            if close_p == -1:
                continue
            arg_str = clean[open_p + 1 : close_p]
            raw_args = _split_top_level_args(arg_str)
            if len(raw_args) != len(target_fn.params):
                continue
            local_facts = _facts_at_body_offset(cm.start(), caller_facts, if_spans)
            arg_bounds: List[Tuple[Optional[int], Optional[int]]] = []
            for a in raw_args:
                arg_bounds.append((local_facts.get_lower(a), local_facts.get_upper(a)))
            call_sites.setdefault(callee, []).append(arg_bounds)

    out: Dict[str, Dict[int, Tuple[Optional[int], Optional[int]]]] = {}
    for callee, sites in call_sites.items():
        if not sites:
            continue
        arity = len(sites[0])
        pbounds: Dict[int, Tuple[Optional[int], Optional[int]]] = {}
        for idx in range(arity):
            los = [s[idx][0] for s in sites]
            his = [s[idx][1] for s in sites]
            lo = min(los) if all(v is not None for v in los) else None
            hi = max(his) if all(v is not None for v in his) else None
            if lo is not None or hi is not None:
                pbounds[idx] = (lo, hi)
        if pbounds:
            out[callee] = pbounds
    return out


def _split_top_level_args(text: str) -> List[str]:
    """Split comma-separated function call arguments at nesting depth 0."""
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in text:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail or parts:
        parts.append(tail)
    return parts


# ---------------------------------------------------------------------------
# RAT-002: Unverified Solana extern / sol_* syscall & account boundaries
# ---------------------------------------------------------------------------

_SIGNER_CHECK_RE = re.compile(
    r"\.(?:is_signer|signer)\b"
    r"|\b(?:is_signer|signer|check_signer|require_signer|assert_signer|verify_signer|has_signer)\s*\("
    r"|\bSigner\s*<"
    r"|\b(?:ACC_IS_SIGNER|IS_SIGNER)\b"
)

_OWNER_CHECK_RE = re.compile(
    r"\.owner\b"
    r"|\b(?:check_owner|require_owner|assert_owner|verify_owner|owner_eq)\s*\("
    r"|\b(?:ACC_OWNER|TA_OWNER)\b"
    r"|\+\s*OWNER\b"
)

_CPI_PROG_OR_PDA_RE = re.compile(
    r"\b(?:find_program_address|create_program_address|sol_create_program_address|"
    r"sol_try_find_program_address|try_find_program_address|derive_pda|check_pda|verify_pda|"
    r"pda|program_id|TOKEN_PROGRAM_ID|SYSTEM_PROGRAM_ID|expected_program|program\.key|callee\.key)\b"
    r"|\b(?:token_program_id|system_program_id|metadata_program_id|pool_program_id|"
    r"cpmm_program_id|associated_token_program_id|is_found_address|cpi_find_address|"
    r"authority_seeds|check_cpmm_accounts|check_token_accounts|check_curve_accounts|"
    r"token_account_of)\s*\("
)

_ACCOUNT_INFO_SIG_RE = re.compile(r"\b(?:AccountInfo|ProgramResult|Context\s*<|Signer\s*<)\b")


def _extract_called_fn_names(masked_body: str) -> Set[str]:
    return {m.group(1) for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", masked_body)}


def _transitive_check_flags(
    fn: RattleFn,
    fn_lookup: Dict[str, RattleFn],
    max_hops: int = 2,
) -> Tuple[bool, bool, bool]:
    """Return `(has_signer, has_owner, has_prog_or_pda)` across `fn` and up to `max_hops` callees."""
    visited: Set[str] = {fn.name}
    frontier: List[RattleFn] = [fn]
    has_signer = False
    has_owner = False
    has_prog_or_pda = False

    for hop in range(max_hops + 1):
        next_frontier: List[RattleFn] = []
        for cur in frontier:
            blob = "\n".join([cur.masked_body, cur.raw_params] + [c.expr for c in cur.contracts])
            if not has_signer and _SIGNER_CHECK_RE.search(blob):
                has_signer = True
            if not has_owner and _OWNER_CHECK_RE.search(blob):
                has_owner = True
            if not has_prog_or_pda and _CPI_PROG_OR_PDA_RE.search(blob):
                has_prog_or_pda = True
            if hop < max_hops:
                for cname in _extract_called_fn_names(cur.masked_body):
                    if cname not in visited and cname in fn_lookup:
                        visited.add(cname)
                        next_frontier.append(fn_lookup[cname])
        if has_signer and has_owner and has_prog_or_pda:
            break
        frontier = next_frontier
        if not frontier:
            break

    return has_signer, has_owner, has_prog_or_pda


def _transitive_boundary_ops(
    fn: RattleFn,
    fn_lookup: Dict[str, RattleFn],
    explicit_extern_names: Set[str],
    max_hops: int = 2,
) -> Tuple[bool, bool]:
    """Return `(does_boundary_op, does_cpi)` across `fn` and up to `max_hops` callees."""
    visited: Set[str] = {fn.name}
    frontier: List[RattleFn] = [fn]
    does_op = False
    does_cpi = False

    for hop in range(max_hops + 1):
        next_frontier: List[RattleFn] = []
        for cur in frontier:
            cur_boundary_calls = [
                c
                for c in cur.extern_calls
                if (c.split("::")[-1] in explicit_extern_names)
                or (c.split("::")[-1].lower() not in _NON_BOUNDARY_SOL_CALLS)
            ]
            if cur_boundary_calls or re.search(
                r"\b(?:invoke|invoke_signed|sol_invoke|sol_invoke_signed|sol_invoke_c|transfer|"
                r"borrow_mut_data|try_borrow_mut_data|set_lamports|write_account|sol_memcpy|"
                r"sol_set_return_data|accounts\s*\[)\b|\.(?:lamports|data)\b",
                cur.masked_body,
            ):
                does_op = True
            if re.search(
                r"\b(?:sol_invoke|sol_invoke_signed|sol_invoke_c|invoke|invoke_signed|cpi::)\b",
                cur.masked_body,
            ) or any("invoke" in c.lower() or "cpi" in c.lower() for c in cur_boundary_calls):
                does_cpi = True
                does_op = True
            if hop < max_hops:
                for cname in _extract_called_fn_names(cur.masked_body):
                    if cname not in visited and cname in fn_lookup:
                        visited.add(cname)
                        next_frontier.append(fn_lookup[cname])
        if does_op and does_cpi:
            break
        frontier = next_frontier
        if not frontier:
            break

    return does_op, does_cpi


def _check_rat002_extern_boundaries(
    prog: RattleProgram,
    files: Dict[str, str],
    ir: Optional[RattleIR] = None,
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    has_sol_import = any(imp.is_sol for imp in prog.imports)
    non_log_extern_decls = [e for e in prog.externs if e.name.lower() not in _PURE_LOG_SYSCALLS]
    explicit_extern_names = {e.name for e in non_log_extern_decls}

    # Build lookup of intra-file functions (+ workspace public functions for multi-file modules)
    fn_lookup: Dict[str, RattleFn] = {}
    if ir is not None:
        for other in ir.programs:
            if other.file != prog.file:
                for ofn in other.functions:
                    if ofn.is_pub:
                        fn_lookup.setdefault(ofn.name, ofn)
    for fn in prog.functions:
        fn_lookup[fn.name] = fn

    entrypoints = [fn for fn in prog.functions if fn.is_entrypoint]
    has_entrypoint = bool(entrypoints)
    dispatched_handlers: Set[str] = set()
    for ep in entrypoints:
        for cname in _extract_called_fn_names(ep.masked_body):
            if cname in fn_lookup and cname not in ("account", "accounts_ok", "check_accounts", "next_account", "program_id_at", "ix_data_at"):
                dispatched_handlers.add(cname)

    flagged_any_fn = False
    for fn in prog.functions:
        boundary_calls = [
            c
            for c in fn.extern_calls
            if (c.split("::")[-1] in explicit_extern_names)
            or (c.split("::")[-1].lower() not in _NON_BOUNDARY_SOL_CALLS)
        ]
        # Combine masked body + contract expressions + params for boundary check detection
        check_blob = "\n".join(
            [fn.masked_body, fn.raw_params] + [c.expr for c in fn.contracts]
        )
        sig_blob = f"{fn.raw_params} -> {fn.return_type}"
        has_account_info_sig = bool(_ACCOUNT_INFO_SIG_RE.search(sig_blob))
        calls_explicit_extern = any(c.split("::")[-1] in explicit_extern_names for c in boundary_calls)

        # Skip pure math / syscall-wrapper / C-ABI helper functions that are NOT entrypoints,
        # NOT dispatched instruction handlers, do NOT take AccountInfo/ProgramResult, and do NOT
        # invoke explicit `extern "sol"` declarations.
        if not fn.is_entrypoint and not fn.is_extern and not has_account_info_sig and not calls_explicit_extern:
            if has_entrypoint and fn.name not in dispatched_handlers:
                continue
            if not has_entrypoint and not non_log_extern_decls:
                # Helper library module (e.g., `v3/cpi.rt`, `v3/curve.rt`) with raw u64 C-ABI wrappers
                if all(
                    pt.strip().lstrip("&").replace("mut ", "").strip() in _UNSIGNED_TYPES | {"bool", ""}
                    for _, pt in fn.params
                ):
                    continue

        is_dispatched_handler = fn.name in dispatched_handlers
        trans_boundary_op = False
        trans_cpi = False
        if is_dispatched_handler:
            trans_boundary_op, trans_cpi = _transitive_boundary_ops(
                fn, fn_lookup, explicit_extern_names, max_hops=2
            )

        uses_sol_boundary = (
            fn.is_entrypoint
            or fn.is_extern
            or bool(boundary_calls)
            or trans_boundary_op
            or (
                has_sol_import
                and bool(
                    re.search(
                        r"\b(?:AccountInfo|accounts|invoke|invoke_signed|transfer|borrow_mut_data|sol_)\b",
                        check_blob,
                    )
                )
            )
        )
        if not uses_sol_boundary:
            continue

        # Detect whether this function actually touches accounts/CPI/storage/externs
        direct_cpi_or_mut = bool(boundary_calls) or bool(
            re.search(
                r"\b(?:invoke|invoke_signed|sol_invoke|sol_invoke_signed|sol_invoke_c|transfer|"
                r"borrow_mut_data|try_borrow_mut_data|set_lamports|write_account|sol_memcpy|"
                r"sol_set_return_data|accounts\s*\[)\b|\.(?:lamports|data)\b",
                fn.masked_body,
            )
        )
        does_boundary_op = direct_cpi_or_mut or trans_boundary_op or fn.is_entrypoint or fn.is_extern
        if not does_boundary_op:
            continue

        # Check direct + transitive (up to 2 hops) authorization checks
        has_signer, has_owner, has_prog_or_pda = _transitive_check_flags(fn, fn_lookup, max_hops=2)

        does_cpi = (
            trans_cpi
            or bool(
                re.search(
                    r"\b(?:sol_invoke|sol_invoke_signed|sol_invoke_c|invoke|invoke_signed|cpi::)\b",
                    fn.masked_body,
                )
            )
            or any("invoke" in c.lower() or "cpi" in c.lower() for c in boundary_calls)
        )

        # For `#[entrypoint]` dispatchers that validate accounts and delegate to intra-file
        # handlers (without performing direct unguarded CPI/mutations in the dispatcher body),
        # require ALL dispatched handlers to enforce signer & owner checks (never let one guarded
        # sibling mask an unguarded sibling).
        if fn.is_entrypoint and not direct_cpi_or_mut:
            ep_validates_accounts = bool(
                re.search(r"\b(?:check_accounts|accounts_ok)\s*\(", fn.masked_body)
            )
            ep_handlers = [
                fn_lookup[cname]
                for cname in _extract_called_fn_names(fn.masked_body)
                if cname in fn_lookup and cname in dispatched_handlers
            ]
            if ep_validates_accounts and ep_handlers:
                h_flags = [_transitive_check_flags(hfn, fn_lookup, max_hops=2) for hfn in ep_handlers]
                if all(hs for hs, _, _ in h_flags):
                    has_signer = True
                if all(ho for _, ho, _ in h_flags):
                    has_owner = True
                if all(hp for _, _, hp in h_flags):
                    has_prog_or_pda = True

        missing: List[str] = []
        if not has_signer:
            missing.append("signer validation (`is_signer`)")
        if not has_owner:
            missing.append("account owner validation (`.owner == program_id`)")
        if does_cpi and not has_prog_or_pda:
            missing.append("CPI target program ID / PDA derivation validation")

        if missing:
            flagged_any_fn = True
            severity = "critical" if (not has_signer and not has_owner) or (does_cpi and not has_prog_or_pda) else "high"
            ev_list = [EvidenceRef(fn.file, fn.line, _snippet(files, fn.file, fn.line))]
            if non_log_extern_decls:
                e0 = non_log_extern_decls[0]
                ev_list.append(EvidenceRef(e0.file, e0.line, _snippet(files, e0.file, e0.line)))
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-002",
                    title=f"Unverified Solana extern/account boundary in `{fn.name}`",
                    severity=severity,
                    category="Access Control / Unverified FFI & Account Boundary",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Solana boundary function `{fn.name}` invokes extern/account/CPI operations "
                        f"({', '.join(boundary_calls[:4]) or 'entrypoint account access'}) without "
                        f"{', '.join(missing)}."
                    ),
                    root_cause=(
                        "Rattle/AnTT proofs treat `extern \"sol\"` syscalls and raw `AccountInfo` inputs as "
                        "unverified axioms; missing runtime signer, owner, writable, or PDA/program-ID checks "
                        "cannot be caught by local functional contracts alone."
                    ),
                    attack_scenario=(
                        f"An attacker supplies forged or attacker-owned accounts (or an arbitrary CPI target "
                        f"program) to `{fn.name}` to bypass authorization and drain program-controlled funds."
                    ),
                    recommendation=(
                        "Explicitly verify `.is_signer`, `.owner == program_id`, `.is_writable`, and canonical "
                        "PDA / pinned CPI program IDs before any account mutation or `extern` syscall."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "Model the Solana account authorization boundary in Lean 4 and prove unauthorized "
                        "callers or forged accounts are rejected."
                    ),
                    evidence=ev_list,
                )
            )

    # Standalone `extern` declarations not exercised by any checked function
    if non_log_extern_decls and not flagged_any_fn and not prog.functions:
        e0 = non_log_extern_decls[0]
        findings.append(
            AuditFinding(
                id="",
                rule_id="RAT-002",
                title=f"Unconstrained Solana `extern` syscall declaration `{e0.name}`",
                severity="high",
                category="Access Control / Unverified FFI & Account Boundary",
                confidence="high",
                source="static_analyzer",
                summary=f"`{prog.file}` declares `extern \"{e0.abi}\" fn {e0.name}` with no verified wrapper or boundary checks.",
                root_cause="Raw `extern` declarations introduce unverified foreign trust assumptions into the Rattle module.",
                attack_scenario="Callers invoking raw FFI syscalls without boundary checks can pass unvalidated accounts or pointers.",
                recommendation="Wrap `extern` calls in a validated Solana boundary function enforcing signer, owner, writable, and PDA checks.",
                fv_recommendation="patch_only",
                fv_rationale="Enforce explicit runtime account boundary checks around every `extern` syscall.",
                evidence=[EvidenceRef(e0.file, e0.line, _snippet(files, e0.file, e0.line))],
            )
        )

    return findings


# ---------------------------------------------------------------------------
# RAT-003: Sentinel state-zeroing & weak tag/discriminant guard
# ---------------------------------------------------------------------------


def _find_state_array_param(fn: RattleFn) -> Optional[Tuple[str, int]]:
    """Return `(param_name, array_len)` if `fn` takes a fixed-size state array `[u64; N]`/`[u8; N]`."""
    for pname, ptype in fn.params:
        m = re.search(r"\[\s*(?:u64|u8|u32|u128)\s*;\s*([0-9_]+)\s*\]", ptype)
        if not m:
            continue
        arr_len = _parse_int_literal(m.group(1))
        if arr_len is None or arr_len < 2:
            continue
        low = pname.lower()
        if any(k in low for k in ("state", "acct", "account", "vault", "pool", "ledger")):
            return pname, arr_len
    return None


def _has_explicit_error_return_type(ret_type: str) -> bool:
    rt = ret_type.strip()
    if not rt:
        return False
    if re.match(r"^(?:Result|Option|ProgramResult|sol::ProgramResult)\b", rt):
        return True
    # Explicit status tuple like `(u64, [u64; 2])`, `(u32, [u64; 2])`, `(bool, [u64; 2])`, `(Status, ...)`
    if rt.startswith("(") and rt.endswith(")") and "," in rt:
        return True
    return False


def _has_state_tag_guard(fn: RattleFn, state_param: str) -> bool:
    """Return True if `fn` validates `state[0]` against a magic tag/discriminant."""
    blob = "\n".join([fn.masked_body] + [c.expr for c in fn.contracts])
    norm = _normalize_unicode_ops(blob)
    sp = re.escape(state_param)
    if re.search(rf"\b{sp}\s*\[\s*0\s*\]\s*(?:==|!=)", norm):
        return True
    if re.search(rf"(?:==|!=)\s*{sp}\s*\[\s*0\s*\]", norm):
        return True
    # Check local alias `let tag = state[0]; ... tag != ...`
    for m in re.finditer(rf"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*{sp}\s*\[\s*0\s*\]", norm):
        alias = re.escape(m.group(1))
        if re.search(rf"\b{alias}\s*(?:==|!=)|(?:==|!=)\s*{alias}\b", norm):
            return True
    return False


def _check_rat003_sentinel_and_tag(
    prog: RattleProgram,
    files: Dict[str, str],
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for fn in prog.functions:
        state_info = _find_state_array_param(fn)
        if state_info is None:
            continue
        state_param, arr_len = state_info
        explicit_err_ret = _has_explicit_error_return_type(fn.return_type)
        has_tag = _has_state_tag_guard(fn, state_param)

        # Case 1: Sentinel state-zeroing `[0; N]` returned directly as next state without error-code separation
        if not explicit_err_ret and fn.sentinel_returns:
            rline, rexpr = fn.sentinel_returns[0]
            missing_tag_note = (
                f" and never validates `{state_param}[0]`'s magic discriminant"
                if not has_tag
                else ""
            )
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-003",
                    title=f"Sentinel state-zeroing `{rexpr}` on error in `{fn.name}`",
                    severity="high",
                    category="State Integrity / Sentinel State-Zeroing",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Kernel `{fn.name}` accepts `{state_param}: [u64; {arr_len}]` and returns "
                        f"zeroed sentinel `{rexpr}` on rejected input{missing_tag_note}."
                    ),
                    root_cause=(
                        "Returning `[0; N]` as the new state array on an invalid input overwrites the "
                        "magic tag (`state[0]`) and stored value (`state[1]`) with zeros instead of "
                        "reverting or preserving the prior state."
                    ),
                    attack_scenario=(
                        f"Any caller submits a single out-of-range or invalid-opcode transaction to `{fn.name}`, "
                        f"causing the account's `[tag, value]` state to be zeroed (`[0; {arr_len}]`) and "
                        f"permanently bricking the account (`{state_param}[0] != magic`)."
                    ),
                    recommendation=(
                        f"Return an explicit `Result<[u64; {arr_len}], u64>` or `(status_code, {state_param})` "
                        f"tuple (or return unchanged `{state_param}` on error) and enforce `{state_param}[0] == <MAGIC>`."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "Prove in Lean 4 that invalid inputs either revert or preserve the original state "
                        "and magic tag (`next_state = state`)."
                    ),
                    evidence=[EvidenceRef(fn.file, rline, _snippet(files, fn.file, rline))],
                )
            )
            continue

        # Case 2: Missing magic tag / discriminant guard on `state[0]`
        if not has_tag:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-003",
                    title=f"Missing magic tag / discriminant check on `{state_param}[0]` in `{fn.name}`",
                    severity="high",
                    category="Account Validation / Missing Discriminant Guard",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Function `{fn.name}` operates on `{state_param}: [u64; {arr_len}]` without "
                        f"checking `{state_param}[0]` against a magic discriminant tag."
                    ),
                    root_cause=(
                        "Fixed-array Rattle state kernels rely on an explicit magic tag in `state[0]` to "
                        "distinguish initialized valid state from zeroed or foreign accounts."
                    ),
                    attack_scenario=(
                        f"An attacker invokes `{fn.name}` with an uninitialized or type-confused state array, "
                        f"bypassing initialization invariants."
                    ),
                    recommendation=(
                        f"Add an explicit tag check (e.g. `if {state_param}[0] != MAGIC {{ return Err(...); }}` "
                        f"or `return {state_param};`) before reading or mutating `{state_param}[1..]`."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale="Verify in Lean 4 that uninitialized or wrong-tag states cannot transition.",
                    evidence=[EvidenceRef(fn.file, fn.line, _snippet(files, fn.file, fn.line))],
                )
            )

    return findings


# ---------------------------------------------------------------------------
# RAT-004: Unchecked fixed-width arithmetic & div-before-mul precision loss
# ---------------------------------------------------------------------------


class _DomainFacts:
    """Lightweight interval & relational facts inferred from guards, contracts, and param types."""

    def __init__(self, consts: Dict[str, int]) -> None:
        self.consts: Dict[str, int] = dict(consts)
        self.lower: Dict[str, int] = {}
        self.upper: Dict[str, int] = {}
        self.positive: Set[str] = set()
        self.ge_pairs: Set[Tuple[str, str]] = set()
        self.aliases: Dict[str, Set[str]] = {}

    def clone(self) -> "_DomainFacts":
        c = _DomainFacts(self.consts)
        c.lower = dict(self.lower)
        c.upper = dict(self.upper)
        c.positive = set(self.positive)
        c.ge_pairs = set(self.ge_pairs)
        c.aliases = {k: set(v) for k, v in self.aliases.items()}
        return c

    def link_alias(self, a: str, b: str) -> None:
        ca, cb = _canonical_atom(a), _canonical_atom(b)
        if not ca or not cb or ca == cb:
            return
        self.aliases.setdefault(ca, set()).add(cb)
        self.aliases.setdefault(cb, set()).add(ca)

    def _equiv(self, atom: str) -> Set[str]:
        ca = _canonical_atom(atom)
        res = {ca}
        res.update(self.aliases.get(ca, ()))
        return res

    def add_lower(self, atom: str, val: int) -> None:
        for k in self._equiv(atom):
            prev = self.lower.get(k)
            if prev is None or val > prev:
                self.lower[k] = val
            if val >= 1:
                self.positive.add(k)

    def add_upper(self, atom: str, val: int) -> None:
        for k in self._equiv(atom):
            prev = self.upper.get(k)
            if prev is None or val < prev:
                self.upper[k] = val

    def add_positive(self, atom: str) -> None:
        self.add_lower(atom, 1)

    def add_ge(self, hi: str, lo: str) -> None:
        for kh in self._equiv(hi):
            for kl in self._equiv(lo):
                self.ge_pairs.add((kh, kl))

    def clear_var(self, atom: str) -> None:
        """Invalidate all cached bounds, positivity, aliases, and relational facts for reassigned `atom`."""
        ca = _canonical_atom(atom)
        if not ca:
            return
        self.lower.pop(ca, None)
        self.upper.pop(ca, None)
        self.positive.discard(ca)
        for peer in list(self.aliases.pop(ca, ())):
            if peer in self.aliases:
                self.aliases[peer].discard(ca)
        self.ge_pairs = {(h, l) for (h, l) in self.ge_pairs if h != ca and l != ca}

    def get_lower(self, expr: str) -> Optional[int]:
        s = _strip_outer_parens(expr)
        num = _parse_num_or_const(s, self.consts)
        if num is not None:
            return num
        ca = _canonical_atom(s)
        best: Optional[int] = None
        for k in self._equiv(ca):
            v = self.lower.get(k)
            if v is not None and (best is not None and v > best or best is None):
                best = v
        if best is not None:
            return best
        # Power-of-two left shift `1 << k` is always >= 1 (for valid bit shift)
        shl_parts = _split_top_level_str_op(s, "<<")
        if shl_parts is not None:
            l_base = _parse_num_or_const(shl_parts[0], self.consts)
            if l_base is not None and l_base >= 1:
                return l_base
        # Newton step `(x + n / x) / 2` with `x >= 1` and `n >= 2` is always >= 1
        div_parts = _split_top_level_binop(s, "/")
        if div_parts is not None:
            d_num, d_den = div_parts
            c_den = _parse_num_or_const(d_den, self.consts)
            if c_den == 2:
                sp = _split_top_level_sum(_strip_outer_parens(d_num))
                if len(sp) == 2:
                    t0, t1 = sp[0].strip(), sp[1].strip()
                    inner_div = _split_top_level_binop(t1, "/")
                    if inner_div is not None and _canonical_atom(inner_div[1]) == _canonical_atom(t0):
                        lo_x = self.get_lower(t0)
                        lo_n = self.get_lower(inner_div[0])
                        if lo_x is not None and lo_x >= 1 and lo_n is not None and lo_n >= 2:
                            return 1
        # Sum of terms `a + b`
        if "+" in s and "-" not in s and "/" not in s:
            parts = _split_top_level_sum(s)
            if len(parts) >= 2:
                vals = [self.get_lower(p) for p in parts]
                if all(v is not None for v in vals):
                    return sum(v for v in vals if v is not None)
                pos_vals = [v for v in vals if v is not None and v >= 1]
                if pos_vals:
                    return sum(pos_vals)
        # Product `a * b`
        if "*" in s and "+" not in s and "-" not in s and "/" not in s:
            parts = _split_top_level_mul(s)
            if len(parts) >= 2:
                vals = [self.get_lower(p) for p in parts]
                if all(v is not None and v >= 0 for v in vals):
                    prod = 1
                    for v in vals:
                        prod *= v  # type: ignore[operator]
                    return prod
        return None

    def get_upper(self, expr: str) -> Optional[int]:
        s = _strip_outer_parens(expr)
        num = _parse_num_or_const(s, self.consts)
        if num is not None:
            return num
        ca = _canonical_atom(s)
        best: Optional[int] = None
        for k in self._equiv(ca):
            v = self.upper.get(k)
            if v is not None and (best is None or v < best):
                best = v
        if best is not None:
            return best
        # Bitwise AND `expr & mask` (upper <= mask when mask >= 0)
        and_parts = _split_top_level_binop(s, "&")
        if and_parts is not None:
            u_l = self.get_upper(and_parts[0])
            u_r = self.get_upper(and_parts[1])
            cands = [v for v in (u_l, u_r) if v is not None and v >= 0]
            if cands:
                return min(cands)
        # Right shift `expr >> shift` (on u64, upper <= (upper(expr) or u64::MAX) >> shift)
        shr_parts = _split_top_level_str_op(s, ">>")
        if shr_parts is not None:
            sh = _parse_num_or_const(shr_parts[1], self.consts)
            if sh is not None and 1 <= sh < 64:
                u_base = self.get_upper(shr_parts[0])
                base_max = u_base if u_base is not None else _U64_MAX
                if base_max >= 0:
                    return base_max >> sh
        # Modulo `a % b`: if upper(b) known and >= 1 -> upper(b) - 1
        mod_parts = _split_top_level_binop(s, "%")
        if mod_parts is not None:
            u_mod = self.get_upper(mod_parts[1])
            if u_mod is not None and u_mod >= 1:
                return u_mod - 1
        # Division `a / b`: if lower(b) >= 1 -> (upper(a) or u64::MAX) // lower(b)
        div_parts = _split_top_level_binop(s, "/")
        if div_parts is not None:
            num_expr, den_expr = div_parts
            u_num = self.get_upper(num_expr)
            l_den = self.get_lower(den_expr)
            if l_den is not None and l_den >= 1:
                base_num = u_num if u_num is not None else _U64_MAX
                if base_num >= 0:
                    return base_num // l_den
            if u_num is not None and self.is_positive(den_expr):
                return u_num
            return None
        # Sum `a + b`
        sum_parts = _split_top_level_sum(s)
        if len(sum_parts) >= 2:
            vals = [self.get_upper(p) for p in sum_parts]
            if all(v is not None for v in vals):
                return sum(v for v in vals if v is not None)
            return None
        # Subtraction `a - b` (unsigned): upper(a - b) <= upper(a)
        sub_parts = _split_top_level_binop(s, "-")
        if sub_parts is not None:
            u_lhs = self.get_upper(sub_parts[0])
            if u_lhs is not None:
                return u_lhs
            return None
        # Product `a * b`
        mul_parts = _split_top_level_mul(s)
        if len(mul_parts) >= 2:
            vals = [self.get_upper(p) for p in mul_parts]
            if all(v is not None and v >= 0 for v in vals):
                prod = 1
                for v in vals:
                    prod *= v  # type: ignore[operator]
                return prod
            return None
        return None

    def is_positive(self, expr: str) -> bool:
        s = _strip_outer_parens(expr)
        num = _parse_num_or_const(s, self.consts)
        if num is not None:
            return num > 0
        ca = _canonical_atom(s)
        if any(k in self.positive for k in self._equiv(ca)):
            return True
        lo = self.get_lower(s)
        if lo is not None and lo >= 1:
            return True
        # Sum `p + q` where at least one summand is positive (and non-negative unsigned terms)
        parts = _split_top_level_sum(s)
        if len(parts) >= 2 and any(self.is_positive(p) for p in parts):
            return True
        # Product `p * q` where all factors are positive
        mparts = _split_top_level_mul(s)
        if len(mparts) >= 2 and all(self.is_positive(p) for p in mparts):
            return True
        return False

    def is_ge(self, hi: str, lo: str) -> bool:
        chi = _canonical_atom(hi)
        clo = _canonical_atom(lo)
        if chi == clo:
            return True
        for kh in self._equiv(chi):
            for kl in self._equiv(clo):
                if (kh, kl) in self.ge_pairs:
                    return True
        # Additive unsigned LHS `A + B >= C` holds whenever any summand satisfies `>= C`
        sum_parts = _split_top_level_sum(_strip_outer_parens(hi))
        if len(sum_parts) >= 2 and any(self.is_ge(p, lo) for p in sum_parts):
            return True
        # Guard `A >= B + C` implies `A >= B`, `A >= C`, and `(A - B) >= C`
        sub_lhs_parts = _split_top_level_binop(_strip_outer_parens(hi), "-")
        if sub_lhs_parts is not None:
            base_hi, first_sub = _canonical_atom(sub_lhs_parts[0]), _canonical_atom(sub_lhs_parts[1])
            for pair_hi, pair_lo in self.ge_pairs:
                if pair_hi in self._equiv(base_hi) and "+" in pair_lo:
                    sp = [_canonical_atom(p) for p in _split_top_level_sum(pair_lo)]
                    if len(sp) == 2 and {first_sub, clo} == set(sp):
                        return True
        for pair_hi, pair_lo in self.ge_pairs:
            if pair_hi in self._equiv(chi) and "+" in pair_lo:
                sp = [_canonical_atom(p) for p in _split_top_level_sum(pair_lo)]
                if any(p in self._equiv(clo) for p in sp):
                    return True
        # Guard `(x + z) >= lo` where `z == 0` implies `x >= lo`
        for pair_hi, pair_lo in self.ge_pairs:
            if pair_lo in self._equiv(clo) and "+" in pair_hi:
                sp = _split_top_level_sum(pair_hi)
                if len(sp) == 2:
                    a_can, b_can = _canonical_atom(sp[0]), _canonical_atom(sp[1])
                    if a_can in self._equiv(chi) and self.get_lower(b_can) == 0 and self.get_upper(b_can) == 0:
                        return True
                    if b_can in self._equiv(chi) and self.get_lower(a_can) == 0 and self.get_upper(a_can) == 0:
                        return True
        hi_lo = self.get_lower(hi)
        lo_hi = self.get_upper(lo)
        if hi_lo is not None and lo_hi is not None and hi_lo >= lo_hi:
            return True
        # `C - y` safe when `upper(y) <= C`
        c_hi = _parse_num_or_const(hi, self.consts)
        if c_hi is not None and lo_hi is not None and lo_hi <= c_hi:
            return True
        return False

    def ingest_positive_cond(self, cond: str) -> None:
        """Ingest a condition known to be TRUE (from `requires`, `require!`, `if cond { then }`, or negated guard)."""
        norm = _normalize_unicode_ops(cond)
        if "||" in norm:
            # Disjunction does not guarantee every branch holds; skip
            return
        for conj in _split_top_level_logical(norm, "&&"):
            s = _strip_outer_parens(conj)
            if s.startswith("!"):
                self.ingest_negated_cond(s[1:].strip())
                continue
            cmp_parts = _split_top_level_cmp(s)
            if not cmp_parts:
                continue
            lhs, op, rhs = cmp_parts
            l_num = _parse_num_or_const(lhs, self.consts)
            r_num = _parse_num_or_const(rhs, self.consts)
            if l_num is None and r_num is not None:
                if op == ">":
                    self.add_lower(lhs, r_num + 1)
                elif op == ">=":
                    self.add_lower(lhs, r_num)
                elif op == "<":
                    self.add_upper(lhs, r_num - 1)
                elif op == "<=":
                    self.add_upper(lhs, r_num)
                elif op == "==":
                    self.add_lower(lhs, r_num)
                    self.add_upper(lhs, r_num)
                elif op == "!=" and r_num == 0:
                    self.add_positive(lhs)
            elif l_num is not None and r_num is None:
                flipped = _flip_op(op)
                self.ingest_positive_cond(f"{rhs} {flipped} {lhs}")
            elif l_num is None and r_num is None:
                if op in (">=", ">"):
                    self.add_ge(lhs, rhs)
                elif op in ("<=", "<"):
                    self.add_ge(rhs, lhs)
                elif op == "==":
                    self.add_ge(lhs, rhs)
                    self.add_ge(rhs, lhs)

    def ingest_negated_cond(self, cond: str) -> None:
        """Ingest a condition known to be FALSE (e.g. fallthrough after `if cond { return ...; }`)."""
        norm = _normalize_unicode_ops(cond)
        # De Morgan: `!(A || B)` == `!A && !B`
        if "||" in norm and "&&" not in norm:
            for disj in _split_top_level_logical(norm, "||"):
                self.ingest_negated_cond(disj)
            return
        if "&&" in norm:
            return
        s = _strip_outer_parens(norm)
        if s.startswith("!"):
            self.ingest_positive_cond(s[1:].strip())
            return
        cmp_parts = _split_top_level_cmp(s)
        if not cmp_parts:
            return
        lhs, op, rhs = cmp_parts
        self.ingest_positive_cond(f"{lhs} {_negate_op(op)} {rhs}")


def _split_top_level_binop(expr: str, op_ch: str) -> Optional[Tuple[str, str]]:
    """Split `expr` on the last top-level occurrence of single-char binary operator `op_ch`."""
    s = _strip_outer_parens(expr)
    depth = 0
    last_idx = -1
    n = len(s)
    for i, ch in enumerate(s):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == op_ch:
            if op_ch == "-" and i == 0:
                continue
            if op_ch == "-" and i + 1 < n and s[i + 1] == ">":
                continue
            if op_ch == "&" and ((i + 1 < n and s[i + 1] == "&") or (i > 0 and s[i - 1] == "&")):
                continue
            last_idx = i
    if last_idx == -1:
        return None
    lhs = s[:last_idx].strip()
    rhs = s[last_idx + 1 :].strip()
    if not lhs or not rhs:
        return None
    return lhs, rhs


def _split_top_level_str_op(expr: str, op: str) -> Optional[Tuple[str, str]]:
    """Split `expr` on the last top-level occurrence of a multi-char operator like `>>` or `<<`."""
    s = _strip_outer_parens(expr)
    depth = 0
    last_idx = -1
    olen = len(op)
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and s.startswith(op, i):
            last_idx = i
            i += olen
            continue
        i += 1
    if last_idx == -1:
        return None
    lhs = s[:last_idx].strip()
    rhs = s[last_idx + olen :].strip()
    if not lhs or not rhs:
        return None
    return lhs, rhs


def _split_top_level_sum(expr: str) -> List[str]:
    s = _strip_outer_parens(expr)
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in s:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "+" and depth == 0:
            item = "".join(cur).strip()
            if item:
                parts.append(item)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _split_top_level_mul(expr: str) -> List[str]:
    s = _strip_outer_parens(expr)
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in s:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "*" and depth == 0:
            item = "".join(cur).strip()
            if item:
                parts.append(item)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _extract_top_level_early_guards(masked_body: str, base_line: int) -> List[Tuple[int, str]]:
    """Return `(line_no, cond_str)` for unconditional top-level `if <cond> { return/abort; }` guards (depth 0, not `else if`)."""
    guards: List[Tuple[int, str]] = []
    n = len(masked_body)
    depth = 0
    i = 0
    while i < n:
        ch = masked_body[i]
        if ch == "{":
            depth += 1
            i += 1
            continue
        if ch == "}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0 and masked_body.startswith("if", i):
            prev_ok = i == 0 or not (masked_body[i - 1].isalnum() or masked_body[i - 1] == "_")
            next_ok = i + 2 >= n or not (masked_body[i + 2].isalnum() or masked_body[i + 2] == "_")
            if prev_ok and next_ok:
                # Reject `else if`
                before = masked_body[:i].rstrip()
                if not re.search(r"\belse$", before):
                    cond_start = i + 2
                    pdepth = 0
                    brace_idx = -1
                    for k in range(cond_start, n):
                        c = masked_body[k]
                        if c in "([":
                            pdepth += 1
                        elif c in ")]":
                            pdepth = max(0, pdepth - 1)
                        elif c == "{" and pdepth == 0:
                            brace_idx = k
                            break
                        elif c in ";}" and pdepth == 0:
                            break
                    if brace_idx != -1:
                        close_idx = _find_matching(masked_body, brace_idx, "{", "}")
                        if close_idx != -1:
                            cond_str = masked_body[cond_start:brace_idx].strip()
                            then_body = masked_body[brace_idx + 1 : close_idx]
                            after = masked_body[close_idx + 1 :].lstrip()
                            has_else = bool(re.match(r"^else\b", after))
                            is_exit = bool(
                                re.search(r"\b(?:return|revert|abort|panic!|unreachable!)\b", then_body)
                            )
                            if is_exit and not has_else and cond_str:
                                gline = base_line + masked_body.count("\n", 0, i)
                                guards.append((gline, cond_str))
                            i = close_idx + 1
                            continue
        i += 1
    return guards


def _find_reassigned_vars(masked_body: str) -> Set[str]:
    """Return all local variable names reassigned via `v = ...`, `v += ...`, etc. (excluding `let [mut] v =`)."""
    reassigned: Set[str] = set()
    for m in re.finditer(r"(?<![.\w])([A-Za-z_][A-Za-z0-9_]*)\s*(?:[+\-*/%&|^]|<<|>>)?=(?!=)", masked_body):
        var = m.group(1)
        if var in ("let", "mut", "const", "if", "while", "for", "return"):
            continue
        before = masked_body[: m.start()].rstrip()
        if re.search(r"\b(?:let|mut|const)$", before):
            continue
        if before.endswith((":", ".", "!", "<", ">", "=")):
            continue
        reassigned.add(var)
    return reassigned


def _build_fn_domain_facts(
    fn: RattleFn,
    consts: Dict[str, int],
    field_bounds: Optional[Dict[str, Tuple[Optional[int], Optional[int]]]] = None,
    offset_uppers: Optional[Dict[str, int]] = None,
    caller_bounds: Optional[Dict[int, Tuple[Optional[int], Optional[int]]]] = None,
) -> _DomainFacts:
    facts = _DomainFacts(consts)
    reassigned_vars = _find_reassigned_vars(fn.masked_body)

    # 1. Local single-assignment aliases & known bounds (`let x = args[2];`, `let a0 = a & LOW_32;`)
    #    Skip reassigned `let mut` variables so initial literals don't mask later untrusted writes!
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*([^;]+);",
        fn.masked_body,
    ):
        lhs = m.group(1).strip()
        if lhs in reassigned_vars:
            continue
        rhs = m.group(2).strip()
        if _ATOM_RE.fullmatch(rhs):
            facts.link_alias(lhs, rhs)
        else:
            num = _parse_num_or_const(rhs, consts)
            if num is not None:
                facts.add_lower(lhs, num)
                facts.add_upper(lhs, num)
            else:
                # Track bounds from `load_u64(d + FIELD)` when `MAX_<FIELD>` validated
                if offset_uppers:
                    lm_off = re.fullmatch(
                        r"load_u(?:8|16|32|64)\s*\(\s*[A-Za-z_][A-Za-z0-9_]*\s*\+\s*([A-Z][A-Z0-9_]*)\s*\)",
                        rhs,
                    )
                    if lm_off and lm_off.group(1) in offset_uppers:
                        facts.add_upper(lhs, offset_uppers[lm_off.group(1)])
                # Track workspace-validated struct field bounds (`Config::at(c).segment_count`)
                if field_bounds:
                    fm = re.search(r"\.([A-Za-z_][A-Za-z0-9_]*)$", rhs)
                    if fm and fm.group(1) in field_bounds:
                        flo, fhi = field_bounds[fm.group(1)]
                        if flo is not None:
                            facts.add_lower(lhs, flo)
                        if fhi is not None:
                            facts.add_upper(lhs, fhi)

    # 2. Parameter types (narrow unsigned types have small upper bounds; all unsigned >= 0)
    for idx, (pname, ptype) in enumerate(fn.params):
        pt = ptype.strip().lstrip("&").replace("mut ", "").strip()
        if pt in _UNSIGNED_TYPES:
            facts.add_lower(pname, 0)
            if pt in ("u8", "u16", "u32"):
                facts.add_upper(pname, _TYPE_MAX[pt])
        if caller_bounds and idx in caller_bounds:
            clo, chi = caller_bounds[idx]
            if clo is not None:
                facts.add_lower(pname, clo)
            if chi is not None:
                facts.add_upper(pname, chi)

    # 3. `requires` contracts
    for c in fn.contracts:
        if c.kind == "requires":
            facts.ingest_positive_cond(c.expr)

    # 4. Unconditional top-level early-return domain guards & `ASSERT:` guards
    base_line = fn.body_start_line if fn.body_start_line > 0 else fn.line
    for _, guard in _extract_top_level_early_guards(fn.masked_body, base_line):
        facts.ingest_negated_cond(guard)
    for _, guard in fn.domain_guards:
        if guard.startswith("ASSERT:"):
            facts.ingest_positive_cond(guard[7:])

    # 5. Workspace-validated struct field expressions occurring directly in body (e.g. `Config::at(c).segment_count`)
    if field_bounds:
        for fm in re.finditer(
            r"([A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*\([^()]*\)\.([A-Za-z_][A-Za-z0-9_]*))",
            fn.masked_body,
        ):
            full_expr, fld = fm.group(1), fm.group(2)
            if fld in field_bounds:
                flo, fhi = field_bounds[fld]
                if flo is not None:
                    facts.add_lower(full_expr, flo)
                if fhi is not None:
                    facts.add_upper(full_expr, fhi)

    return facts


def _line_has_safe_math(line_text: str) -> bool:
    low = line_text.lower()
    return any(m in low for m in _SAFE_MATH_MARKERS)


def _collect_u128_vars(fn: RattleFn) -> Set[str]:
    """Identify parameters and local variables that hold `u128` values inside `fn`."""
    u128_vars: Set[str] = set()
    for pname, ptype in fn.params:
        pt = ptype.strip().lstrip("&").replace("mut ", "").strip()
        if pt == "u128":
            u128_vars.add(pname)
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::\s*([^=;]+))?=\s*([^;]+);",
        fn.masked_body,
    ):
        var = m.group(1).strip()
        ty = (m.group(2) or "").strip()
        rhs = m.group(3).strip()
        if ty == "u128" or ("as u128" in rhs and not re.search(r"\bas\s+u(?:8|16|32|64|size)\s*$", rhs)):
            u128_vars.add(var)
        elif u128_vars and not re.search(r"\bas\s+u(?:8|16|32|64|size)\s*$", rhs):
            if any(re.search(rf"\b{re.escape(uv)}\b", rhs) for uv in u128_vars):
                u128_vars.add(var)
    return u128_vars


def _collect_if_branch_spans(
    masked_body: str,
) -> List[Tuple[int, int, Optional[int], Optional[int], str]]:
    """Collect `(then_open, then_close, else_open, else_close, cond_str)` spans across multiline body."""
    spans: List[Tuple[int, int, Optional[int], Optional[int], str]] = []
    n = len(masked_body)
    for im in re.finditer(r"\bif\b", masked_body):
        cond_start = im.end()
        depth = 0
        then_open = -1
        for k in range(cond_start, n):
            c = masked_body[k]
            if c in "([":
                depth += 1
            elif c in ")]":
                depth = max(0, depth - 1)
            elif c == "{" and depth == 0:
                then_open = k
                break
            elif c in ";}" and depth == 0:
                break
        if then_open == -1:
            continue
        then_close = _find_matching(masked_body, then_open, "{", "}")
        if then_close == -1:
            continue
        cond_str = masked_body[cond_start:then_open].strip()
        else_open: Optional[int] = None
        else_close: Optional[int] = None
        after = masked_body[then_close + 1 :]
        em = re.match(r"^\s*else\s*\{", after)
        if em:
            eo = then_close + 1 + em.end() - 1
            ec = _find_matching(masked_body, eo, "{", "}")
            if ec != -1:
                else_open, else_close = eo, ec
        spans.append((then_open, then_close, else_open, else_close, cond_str))
    return spans


def _collect_scoped_early_guards(
    masked_body: str,
) -> List[Tuple[int, int, str]]:
    """Collect `(guard_end_offset, enclosing_block_close, cond_str)` for early-return guards inside any block."""
    out: List[Tuple[int, int, str]] = []
    n = len(masked_body)
    # Build stack of enclosing `{ ... }` blocks via single pass
    block_stack: List[int] = []
    block_end_by_start: Dict[int, int] = {}
    for pos, ch in enumerate(masked_body):
        if ch == "{":
            block_stack.append(pos)
        elif ch == "}" and block_stack:
            s = block_stack.pop()
            block_end_by_start[s] = pos

    for im in re.finditer(r"\bif\b", masked_body):
        before = masked_body[: im.start()].rstrip()
        if re.search(r"\belse$", before):
            continue
        cond_start = im.end()
        depth = 0
        then_open = -1
        for k in range(cond_start, n):
            c = masked_body[k]
            if c in "([":
                depth += 1
            elif c in ")]":
                depth = max(0, depth - 1)
            elif c == "{" and depth == 0:
                then_open = k
                break
            elif c in ";}" and depth == 0:
                break
        if then_open == -1:
            continue
        then_close = _find_matching(masked_body, then_open, "{", "}")
        if then_close == -1:
            continue
        after = masked_body[then_close + 1 :].lstrip()
        if re.match(r"^else\b", after):
            continue
        then_body = masked_body[then_open + 1 : then_close]
        if not re.search(r"\b(?:return|revert|abort|panic!|unreachable!)\b", then_body):
            continue
        cond_str = masked_body[cond_start:then_open].strip()
        if not cond_str:
            continue
        # Find tightest enclosing block containing `im.start()`
        enclosing_end = n
        for bs, be in block_end_by_start.items():
            if bs < im.start() < be and be < enclosing_end:
                enclosing_end = be
        out.append((then_close + 1, enclosing_end, cond_str))
    return out


def _facts_at_body_offset(
    abs_offset: int,
    base_facts: _DomainFacts,
    if_spans: Sequence[Tuple[int, int, Optional[int], Optional[int], str]],
    scoped_guards: Sequence[Tuple[int, int, str]] = (),
) -> _DomainFacts:
    """Enrich `base_facts` with enclosing `if/else` spans and preceding in-scope early-return guards."""
    facts = base_facts
    cloned = False
    for then_open, then_close, else_open, else_close, cond_str in if_spans:
        if then_open < abs_offset < then_close:
            if not cloned:
                facts = facts.clone()
                cloned = True
            facts.ingest_positive_cond(cond_str)
        elif else_open is not None and else_close is not None and else_open < abs_offset < else_close:
            if not cloned:
                facts = facts.clone()
                cloned = True
            facts.ingest_negated_cond(cond_str)
    for guard_end, scope_end, cond_str in scoped_guards:
        if guard_end <= abs_offset < scope_end:
            if not cloned:
                facts = facts.clone()
                cloned = True
            facts.ingest_negated_cond(cond_str)
    return facts


def _ingest_short_circuit_prefix(line: str, op_idx: int, facts: _DomainFacts) -> _DomainFacts:
    """For expressions inside `if A || B || <expr>` or `if A && B && <expr>`, ingest short-circuit facts."""
    prefix = line[:op_idx]
    m_if = re.search(r"\bif\b", prefix)
    if not m_if:
        return facts
    cond_prefix = prefix[m_if.end() :]
    # Only apply if we're still at depth 0 of the `if` condition (no `{` yet)
    if "{" in cond_prefix:
        return facts
    if "||" not in cond_prefix and "&&" not in cond_prefix:
        return facts
    cloned = facts.clone()
    # Split on top-level `||`; all complete disjuncts BEFORE the last one must be FALSE
    if "||" in cond_prefix:
        disjs = _split_top_level_logical(cond_prefix, "||")
        for d in disjs[:-1]:
            if d:
                cloned.ingest_negated_cond(d)
        tail = disjs[-1] if disjs else ""
        if "&&" in tail:
            conjs = _split_top_level_logical(tail, "&&")
            for c in conjs[:-1]:
                if c:
                    cloned.ingest_positive_cond(c)
    elif "&&" in cond_prefix:
        conjs = _split_top_level_logical(cond_prefix, "&&")
        for c in conjs[:-1]:
            if c:
                cloned.ingest_positive_cond(c)
    return cloned


def _extract_left_operand(text: str, op_idx: int) -> str:
    """Extract the operand immediately to the left of a binary operator at `op_idx`, including calls/paths."""
    i = op_idx - 1
    while i >= 0 and text[i].isspace():
        i -= 1
    if i < 0:
        return ""
    j = i
    # Walk backwards through chained `.field`, `[idx]`, `(...)`, and `Path::ident`
    while j >= 0:
        ch = text[j]
        if ch == ")":
            depth = 0
            k = j
            while k >= 0:
                if text[k] == ")":
                    depth += 1
                elif text[k] == "(":
                    depth -= 1
                    if depth == 0:
                        j = k - 1
                        break
                k -= 1
            else:
                return text[: i + 1].strip()
            # Include preceding callee identifier/path if attached directly (e.g. `load_u64(...)`, `slot()`)
            if j >= 0 and (text[j].isalnum() or text[j] in "_:."):
                continue
            break
        if ch == "]":
            depth = 0
            k = j
            while k >= 0:
                if text[k] == "]":
                    depth += 1
                elif text[k] == "[":
                    depth -= 1
                    if depth == 0:
                        j = k - 1
                        break
                k -= 1
            else:
                return text[: i + 1].strip()
            continue
        if ch.isalnum() or ch in "_.:":
            j -= 1
            continue
        break
    return text[j + 1 : i + 1].strip()


def _extract_right_operand(text: str, op_end: int) -> str:
    """Extract the operand immediately to the right of a binary operator ending at `op_end`, including calls/paths."""
    n = len(text)
    i = op_end
    while i < n and text[i].isspace():
        i += 1
    if i >= n:
        return ""
    j = i
    if text[j] == "(":
        close = _find_matching(text, j, "(", ")")
        if close != -1:
            j = close + 1
        else:
            return text[i:].strip()
    while j < n:
        ch = text[j]
        if ch.isalnum() or ch in "_.:":
            j += 1
        elif ch == "(":
            close = _find_matching(text, j, "(", ")")
            if close != -1:
                j = close + 1
            else:
                break
        elif ch == "[":
            close = _find_matching(text, j, "[", "]")
            if close != -1:
                j = close + 1
            else:
                break
        else:
            break
    return text[i:j].strip()


def _extract_additive_lhs(text: str, sub_idx: int) -> str:
    """Extract the full left-associative additive expression to the left of `-` at `sub_idx`."""
    # Walk backwards at depth 0 across `+`, `-`, `*`, `/`, `%`, stopping at expression boundaries
    depth = 0
    k = sub_idx - 1
    while k >= 0:
        ch = text[k]
        if ch in ")]}":
            depth += 1
        elif ch in "([{":
            if depth == 0:
                break
            depth -= 1
        elif depth == 0:
            if ch in ",;={}<>":
                break
            if ch in "&|" and k > 0 and text[k - 1] == ch:
                break
            if ch == "!" and k + 1 < sub_idx and text[k + 1] == "=":
                break
            # Stop at keywords like `return`, `if`, `else`, `let`
            if ch.isspace():
                tail = text[:k].rstrip()
                if re.search(r"\b(?:return|if|else|let|while)\s*$", tail):
                    break
        k -= 1
    expr = text[k + 1 : sub_idx].strip()
    # Strip any leading `return` / `let ... =` residual
    expr = re.sub(r"^(?:return|if|else)\s+", "", expr).strip()
    return expr


def _extract_mul_lhs(text: str, mul_idx: int) -> str:
    """Extract left-associative multiplicative LHS to the left of `*` (e.g. `amount / BPS` or `amount % BPS`)."""
    lhs = _extract_left_operand(text, mul_idx)
    if not lhs:
        return ""
    # Check if immediately preceded by `/` or `%` at the same precedence level
    before_lhs_end = text.rfind(lhs, 0, mul_idx)
    if before_lhs_end > 0:
        p = before_lhs_end - 1
        while p >= 0 and text[p].isspace():
            p -= 1
        if p >= 0 and text[p] in "/%":
            prev_lhs = _extract_left_operand(text, p)
            if prev_lhs:
                return f"{prev_lhs} {text[p]} {lhs}"
    return lhs


def _is_pointer_stride_mul(
    scan_line: str,
    mul_idx: int,
    lhs: str,
    rhs: str,
    consts: Dict[str, int],
) -> bool:
    """Return True for low-level C-ABI heap/account struct stride indexing like `CPI_INFOS + slot * 56` or `c + SEGMENTS + i * 32`.

    Only inspects the immediate enclosing argument/additive expression around `mul_idx` so value
    multiplications like `store_u64(vault + ACC_DATA, amount * 100)` are NEVER suppressed.
    """
    c_l = _parse_num_or_const(lhs, consts)
    c_r = _parse_num_or_const(rhs, consts)
    stride = c_r if c_r is not None else c_l
    if stride is None or stride <= 0 or stride > 256:
        return False

    # Extract tight enclosing argument/expression around `mul_idx` at paren depth 0
    depth = 0
    left = mul_idx - 1
    while left >= 0:
        ch = scan_line[left]
        if ch in ")]}":
            depth += 1
        elif ch in "([{":
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and ch in ",;=":
            break
        left -= 1

    depth = 0
    right = mul_idx + 1
    n = len(scan_line)
    while right < n:
        ch = scan_line[right]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and ch in ",;=":
            break
        right += 1

    sub_expr = scan_line[left + 1 : right].strip()
    if "+" not in sub_expr:
        return False

    # Case 1: The additive sub-expression itself adds onto a known heap/CPI/segment pointer base
    if _HEAP_PTR_BASE_RE.search(sub_expr):
        return True

    # Case 2: The sub-expression is strictly the 1st (address) argument of `load_u*(addr)` or `store_u*(addr, val)`
    if left >= 0 and scan_line[left] == "(":
        before_paren = scan_line[:left].rstrip()
        if re.search(r"\b(?:load_u(?:8|16|32|64)|store_u(?:8|16|32|64))$", before_paren):
            return True

    return False


def _is_pointer_offset_sub(
    scan_line: str,
    full_lhs: str,
    rhs: str,
    consts: Dict[str, int],
    fn_body: str,
) -> bool:
    """Return True for safe C-ABI pointer offset/length subtractions like `next_account(acc) - 8` or `at + 7 - META_DATA`."""
    # `next_account(acc) - 8`: `next_account` always returns `((end + 7) & !7) + 8 >= 8`
    if re.search(r"\bnext_account\s*\([^)]*\)\s*$", full_lhs):
        c_r = _parse_num_or_const(rhs, consts)
        if c_r is not None and 0 <= c_r <= 8:
            return True
    # Heap buffer length: `at + K - META_DATA` where `META_DATA` is a heap base const (>= 0x3_0000_0000)
    # and `at` is initialized from `META_DATA` (e.g. `borsh_string(META_DATA + 1, ...)`)
    if _HEAP_PTR_BASE_RE.fullmatch(rhs.strip()):
        c_r = _parse_num_or_const(rhs, consts)
        if c_r is not None and c_r >= 0x1_0000_0000:
            # Verify `full_lhs` involves a cursor variable initialized from `rhs`
            var_m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\b", full_lhs)
            if var_m:
                cur_var = var_m.group(1)
                if cur_var != rhs and (
                    re.search(rf"\blet\s+(?:mut\s+)?{re.escape(cur_var)}\b[^;]*\b{re.escape(rhs)}\b", fn_body)
                    or "+" in full_lhs
                ):
                    return True
    return False


def _has_quotient_remainder_pair(scan_line: str, num_tok: str, div_tok: str) -> bool:
    """Return True when `A / D * M` is paired with a `+ ... A % D ... / D` remainder restoration term."""
    nc = _canonical_atom(num_tok)
    dc = _canonical_atom(div_tok)
    compact = re.sub(r"\s+", "", scan_line)
    return f"{nc}%{dc}" in compact and f"/{dc}" in compact.split(f"{nc}%{dc}", 1)[1]


def _is_conservative_cap_guard_div_mul(scan_line: str, match_start: int, div_tok: str, mul_tok: str, consts: Dict[str, int]) -> bool:
    """Return True for conservative upper-bound validation caps like `|| for_sale > virtual_tokens / 10 * 9`."""
    c_div = _parse_num_or_const(div_tok, consts)
    c_mul = _parse_num_or_const(mul_tok, consts)
    if c_div is None or c_mul is None or c_div <= 1 or c_mul >= c_div:
        return False
    prefix = scan_line[:match_start].rstrip()
    return prefix.endswith((">", ">="))


def _check_rat004_arithmetic(
    prog: RattleProgram,
    files: Dict[str, str],
    ir: Optional[RattleIR] = None,
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    consts = _collect_workspace_consts(prog, ir)
    field_bounds, offset_uppers = _collect_workspace_field_bounds(prog, ir, consts)
    caller_param_bounds = _collect_caller_param_bounds(prog, consts)

    for fn in prog.functions:
        facts = _build_fn_domain_facts(
            fn,
            consts,
            field_bounds=field_bounds,
            offset_uppers=offset_uppers,
            caller_bounds=caller_param_bounds.get(fn.name),
        )
        u128_vars = _collect_u128_vars(fn)
        clean_masked = _strip_contracts_from_masked_body(fn.masked_body)
        if_spans = _collect_if_branch_spans(clean_masked)
        scoped_guards = _collect_scoped_early_guards(clean_masked)
        base_line = fn.body_start_line if fn.body_start_line > 0 else fn.line

        seen_subkinds: Set[Tuple[str, int]] = set()
        fn_reported_kinds: Set[str] = set()
        # Track `bps_up` / `bps_down` variables in this function for fee-split identities
        bps_up_vars: Dict[str, str] = {}

        line_offset = 0
        for rel_idx, raw_mline in enumerate(clean_masked.splitlines(keepends=True)):
            mline = raw_mline.rstrip("\r\n")
            cur_line_start = line_offset
            line_offset += len(raw_mline)
            line_no = base_line + rel_idx
            stripped = mline.strip()
            if not stripped:
                continue
            scan_line = mline

            # Track local `let v = expr;` bounds and invalidate on reassignments `v = ...` in statement order
            for stmt in scan_line.split(";"):
                st = stmt.strip()
                if not st:
                    continue
                lm = re.match(r"^(?:.*\{\s*)?let\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*(.+)$", st)
                if lm:
                    lvar, lexpr = lm.group(1), lm.group(2).strip()
                    u_val = facts.get_upper(lexpr)
                    if u_val is not None:
                        facts.add_upper(lvar, u_val)
                    lo_val = facts.get_lower(lexpr)
                    if lo_val is not None:
                        facts.add_lower(lvar, lo_val)

                    # Identity 1: `let elapsed = if now > launched { now - launched } else { 0 };`
                    # combined with dominating `now < launched + window` -> `window >= elapsed`
                    el_m = re.fullmatch(
                        r"if\s+([A-Za-z_][A-Za-z0-9_]*)\s*>\s*([A-Za-z_][A-Za-z0-9_]*)\s*\{\s*"
                        r"\1\s*-\s*\2\s*\}\s*else\s*\{\s*0\s*\}",
                        lexpr,
                    )
                    if el_m:
                        now_v, launch_v = _canonical_atom(el_m.group(1)), _canonical_atom(el_m.group(2))
                        for pair_hi, pair_lo in list(facts.ge_pairs):
                            if pair_lo == now_v and "+" in pair_hi:
                                sp = [_canonical_atom(p) for p in _split_top_level_sum(pair_hi)]
                                if len(sp) == 2 and launch_v in sp:
                                    win_v = sp[1] if sp[0] == launch_v else sp[0]
                                    facts.add_ge(win_v, lvar)

                    # Identity 2: `let fee = bps_up(X, rate)` / `bps_down(X, rate)` -> `X >= fee`
                    bps_m = re.fullmatch(r"(bps_up|bps_down)\s*\((.+)\)", lexpr)
                    if bps_m:
                        bkind = bps_m.group(1)
                        bargs = _split_top_level_args(bps_m.group(2))
                        if len(bargs) == 2:
                            base_arg, rate_arg = bargs[0].strip(), bargs[1].strip()
                            r_hi = facts.get_upper(rate_arg)
                            is_bounded_rate = (
                                (r_hi is not None and r_hi <= 10_000)
                                or bool(re.search(r"(?:\.|_)(?:bps|BPS)\b|\brate\b", rate_arg))
                            )
                            if is_bounded_rate:
                                facts.add_ge(base_arg, lvar)
                            if bkind == "bps_up":
                                bps_up_vars[lvar] = _canonical_atom(base_arg)
                            elif bkind == "bps_down":
                                # `creator = bps_down(amount, CREATOR_BPS)` <= `total = bps_up(amount, rate)`
                                for up_var, up_base in bps_up_vars.items():
                                    if up_base == _canonical_atom(base_arg):
                                        facts.add_ge(up_var, lvar)

                    # Identity 3: `let fee = ((X as u128 * cfg.foo_bps as u128 [+ 9_999]) / 10_000) as u64` -> `X >= fee`
                    w_bps_m = re.search(
                        r"\(?\s*([A-Za-z_][A-Za-z0-9_]*)\s+as\s+u128\s*\*\s*([A-Za-z0-9_.]+_bps)\s+as\s+u128"
                        r"(?:\s*\+\s*9_?999)?\s*\)?\s*/\s*10_?000",
                        lexpr,
                    )
                    if w_bps_m:
                        facts.add_ge(w_bps_m.group(1), lvar)

                    # Identity 4: `let gross = mul_div(A, B, C + B)` -> `A >= gross` (since B / (C + B) <= 1)
                    md_m = re.fullmatch(r"mul_div\s*\((.+)\)", lexpr)
                    if md_m:
                        margs = _split_top_level_args(md_m.group(1))
                        if len(margs) == 3:
                            a_arg, b_arg, den_arg = margs[0].strip(), margs[1].strip(), margs[2].strip()
                            den_parts = [_canonical_atom(p) for p in _split_top_level_sum(den_arg)]
                            if _canonical_atom(b_arg) in den_parts:
                                facts.add_ge(a_arg, lvar)
                            elif _canonical_atom(a_arg) in den_parts:
                                facts.add_ge(b_arg, lvar)

                    # Identity 5: `let out = swap_out(amt, res_in, res_out)` -> `res_out >= out`
                    sw_m = re.fullmatch(r"swap_out\s*\((.+)\)", lexpr)
                    if sw_m:
                        sargs = _split_top_level_args(sw_m.group(1))
                        if len(sargs) == 3:
                            facts.add_ge(sargs[2].strip(), lvar)
                    continue

                # Bare reassignment `v = new_expr` / `v += ...` (including inside `if cond { v = ... }`): invalidate stale bounds
                st_inner = st.rsplit("{", 1)[-1].strip() if "{" in st else st
                st_inner = st_inner.rstrip("}").strip()
                rm = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s*([+\-*/%&|^]|<<|>>)?=(?!=)\s*(.+)$", st_inner)
                if rm and rm.group(1) not in ("if", "else", "while", "for", "return"):
                    rvar, rop, rexpr = rm.group(1), rm.group(2), rm.group(3).strip()
                    is_conditional = "{" in st
                    new_u = facts.get_upper(rexpr) if (rop is None and not is_conditional) else None
                    new_lo = facts.get_lower(rexpr) if (rop is None and not is_conditional) else None
                    facts.clear_var(rvar)
                    if new_u is not None:
                        facts.add_upper(rvar, new_u)
                    if new_lo is not None:
                        facts.add_lower(rvar, new_lo)

            # Identity 6 (also for bare assignment `out = (A as u128 * B as u128 / (C as u128 + B as u128)) as u64;`)
            amm_m = re.match(
                r"^\s*(?:let\s+(?:mut\s+)?)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*"
                r"\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s+as\s+u128\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*)\s+as\s+u128\s*/\s*"
                r"\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s+as\s+u128\s*\+\s*([A-Za-z_][A-Za-z0-9_.]*)\s+as\s+u128\s*\)\s*\)\s+as\s+u64\s*;",
                scan_line,
            )
            if amm_m:
                out_v, a_v, b_v, c_v, d_v = (
                    amm_m.group(1),
                    amm_m.group(2),
                    amm_m.group(3),
                    amm_m.group(4),
                    amm_m.group(5),
                )
                if _canonical_atom(b_v) in (_canonical_atom(c_v), _canonical_atom(d_v)):
                    facts.add_ge(a_v, out_v)
                elif _canonical_atom(a_v) in (_canonical_atom(c_v), _canonical_atom(d_v)):
                    facts.add_ge(b_v, out_v)

            # Skip safe checked / widened math lines (after recording `let` facts above!)
            if _line_has_safe_math(stripped):
                continue

            # 1. Div-before-mul: `(a / b) * c` or `a / b * c` (excluding remainder `(x / y) * y` & quotient+remainder split)
            for dm in re.finditer(
                rf"\(\s*([^()]+?)\s*/\s*([^()]+?)\s*\)\s*\*\s*({_ATOM_RE_STR}|\d+|\([^()]+\))",
                scan_line,
            ):
                divisor = _canonical_atom(dm.group(2))
                mult = _canonical_atom(dm.group(3))
                if divisor == mult:
                    continue
                if _has_quotient_remainder_pair(scan_line, dm.group(1), dm.group(2)):
                    continue
                key = ("div_before_mul", line_no)
                if key not in seen_subkinds and "div_before_mul" not in fn_reported_kinds:
                    seen_subkinds.add(key)
                    fn_reported_kinds.add("div_before_mul")
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="RAT-004",
                            title=f"Division before multiplication precision loss in `{fn.name}`",
                            severity="high",
                            category="Arithmetic / Integer Truncation",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"Expression `{dm.group(0).strip()}` divides before multiplying, "
                                f"truncating the quotient before scaling by `{dm.group(3).strip()}`."
                            ),
                            root_cause=(
                                "Unsigned integer division rounds toward zero; dividing before multiplying "
                                "amplifies rounding error and can truncate small payouts to 0."
                            ),
                            attack_scenario=(
                                "An attacker splits swaps/withdrawals into small tranches where `(a / b)` "
                                "truncates to 0, causing fee bypass or zero-cost rounding extraction."
                            ),
                            recommendation=(
                                "Multiply before dividing (`(a * c) / b`) using checked `u128` intermediate "
                                "widening or bounded domain preconditions."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale="Prove a concrete truncation counterexample and verify mul-before-div equivalence in Lean 4.",
                            evidence=[EvidenceRef(fn.file, line_no, _snippet(files, fn.file, line_no))],
                        )
                    )

            # Unparenthesized `a / b * c` (left-associative in Rust/Rattle!)
            for dm in re.finditer(
                rf"(?<![*/])({_ATOM_RE_STR}|\d+)\s*/\s*({_ATOM_RE_STR}|\d+)\s*\*\s*({_ATOM_RE_STR}|\d+)",
                scan_line,
            ):
                divisor = _canonical_atom(dm.group(2))
                mult = _canonical_atom(dm.group(3))
                if divisor == mult:
                    continue
                if _has_quotient_remainder_pair(scan_line, dm.group(1), dm.group(2)):
                    continue
                if _is_conservative_cap_guard_div_mul(scan_line, dm.start(), dm.group(2), dm.group(3), consts):
                    continue
                key = ("div_before_mul", line_no)
                if key not in seen_subkinds and "div_before_mul" not in fn_reported_kinds:
                    seen_subkinds.add(key)
                    fn_reported_kinds.add("div_before_mul")
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="RAT-004",
                            title=f"Division before multiplication precision loss in `{fn.name}`",
                            severity="high",
                            category="Arithmetic / Integer Truncation",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"Left-associative expression `{dm.group(0).strip()}` evaluates as "
                                f"`({dm.group(1)} / {dm.group(2)}) * {dm.group(3)}`, losing precision."
                            ),
                            root_cause="Integer division before multiplication truncates the intermediate quotient.",
                            attack_scenario="Small inputs truncate the quotient to zero, enabling fee evasion or rounding drain.",
                            recommendation="Reorder to multiply before dividing with checked/widened arithmetic.",
                            fv_recommendation="verify_in_lean",
                            fv_rationale="Prove the rounding divergence in Lean 4.",
                            evidence=[EvidenceRef(fn.file, line_no, _snippet(files, fn.file, line_no))],
                        )
                    )

            # 2. Unguarded subtraction underflow (`a - b`)
            for sm in re.finditer(r"(?<![\->])-(?![>=])", scan_line):
                idx = sm.start()
                lhs = _extract_left_operand(scan_line, idx)
                rhs = _extract_right_operand(scan_line, idx + 1)
                if not lhs or not rhs:
                    continue
                # Skip unary minus or negative literal
                if lhs in ("return", "if", "else", "let"):
                    continue
                full_lhs = _extract_additive_lhs(scan_line, idx) or lhs
                local_facts = _facts_at_body_offset(cur_line_start + idx, facts, if_spans, scoped_guards)
                local_facts = _ingest_short_circuit_prefix(scan_line, idx, local_facts)

                # Safe Case A: `a - (a / b) * b` remainder identity (`(a/b)*b <= a`)
                rhs_tail = scan_line[idx + 1 :].strip()
                rem_m = re.match(
                    rf"^\(\s*([^()/]+?)\s*/\s*([^()]+?)\s*\)\s*\*\s*({_ATOM_RE_STR}|\d+)",
                    rhs_tail,
                )
                if rem_m:
                    if _canonical_atom(rem_m.group(1)) == _canonical_atom(lhs) and _canonical_atom(
                        rem_m.group(2)
                    ) == _canonical_atom(rem_m.group(3)):
                        continue

                # Safe Case B: ceiling-division `... + d - 1` where `d >= 1` or LHS >= 1
                if _parse_num_or_const(rhs, consts) == 1:
                    if local_facts.is_positive(full_lhs) or local_facts.is_positive(lhs):
                        continue

                # Safe Case C: full left-associative additive LHS `x + y - v` or `lhs - rhs` guarded
                if local_facts.is_ge(full_lhs, rhs) or local_facts.is_ge(lhs, rhs):
                    continue

                # Safe Case D: inline `x - bps_up(x, FEE_BPS)` / `x - bps_down(x, cfg.fee_bps)`
                inline_bps = re.fullmatch(r"(?:bps_up|bps_down)\s*\((.+)\)", rhs)
                if inline_bps:
                    ibargs = _split_top_level_args(inline_bps.group(1))
                    if len(ibargs) == 2 and _canonical_atom(ibargs[0]) == _canonical_atom(lhs):
                        r_hi = local_facts.get_upper(ibargs[1].strip())
                        if (r_hi is not None and r_hi <= 10_000) or re.search(
                            r"(?:\.|_)(?:bps|BPS)\b", ibargs[1]
                        ):
                            continue

                # Safe Case E: low-level C-ABI pointer offset/length math (`next_account(acc) - 8`, `at + 7 - META_DATA`)
                if _is_pointer_offset_sub(scan_line, full_lhs, rhs, consts, fn.masked_body):
                    continue

                # Safe Case F: constant - constant where C1 >= C2
                c_l = _parse_num_or_const(full_lhs, consts)
                c_r = _parse_num_or_const(rhs, consts)
                if c_l is not None and c_r is not None and c_l >= c_r:
                    continue

                disp_lhs = (
                    full_lhs
                    if (full_lhs != lhs and ("+" in full_lhs or "-" in full_lhs) and len(full_lhs) <= 48)
                    else lhs
                )
                key = ("underflow", line_no)
                if key not in seen_subkinds and "underflow" not in fn_reported_kinds:
                    seen_subkinds.add(key)
                    fn_reported_kinds.add("underflow")
                    sev = "critical" if c_l is not None else "high"
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="RAT-004",
                            title=f"Unchecked unsigned subtraction `{disp_lhs} - {rhs}` can underflow in `{fn.name}`",
                            severity=sev,
                            category="Arithmetic / Integer Underflow",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"Subtraction `{disp_lhs} - {rhs}` at line {line_no} lacks a dominating "
                                f"`{rhs} <= {disp_lhs}` guard or `checked_sub`."
                            ),
                            root_cause=(
                                "Unsigned fixed-width subtraction wraps modulo 2^64 (or panics) when the "
                                "subtrahend exceeds the minuend."
                            ),
                            attack_scenario=(
                                f"Supplying `{rhs} > {disp_lhs}` triggers unsigned wraparound (near `u64::MAX`) "
                                f"or unexpected sBPF trap."
                            ),
                            recommendation=(
                                f"Enforce `{rhs} <= {disp_lhs}` via an explicit domain guard / `requires` clause "
                                f"or use `checked_sub` / `saturating_sub`."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale="Prove the concrete underflow witness in Lean 4 and verify the guarded subtraction.",
                            evidence=[EvidenceRef(fn.file, line_no, _snippet(files, fn.file, line_no))],
                        )
                    )

            # 3. Unguarded division / modulo by zero (`a / b`, `a % b`)
            for dm in re.finditer(r"(?<![/=])([/%])(?![/=])", scan_line):
                idx = dm.start()
                op_ch = dm.group(1)
                rhs = _extract_right_operand(scan_line, idx + 1)
                if not rhs:
                    continue
                local_facts = _facts_at_body_offset(cur_line_start + idx, facts, if_spans, scoped_guards)
                local_facts = _ingest_short_circuit_prefix(scan_line, idx, local_facts)
                if local_facts.is_positive(rhs):
                    continue
                key = ("div_zero", line_no)
                if key not in seen_subkinds and "div_zero" not in fn_reported_kinds:
                    seen_subkinds.add(key)
                    fn_reported_kinds.add("div_zero")
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="RAT-004",
                            title=f"Unchecked division/modulo `{op_ch} {rhs}` by potentially zero divisor in `{fn.name}`",
                            severity="high",
                            category="Arithmetic / Division by Zero",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"Operator `{op_ch} {rhs}` at line {line_no} is executed without proving "
                                f"`{rhs} > 0` or `{rhs} != 0`."
                            ),
                            root_cause="Dividing by zero traps the sBPF runtime and violates `#[total]` termination.",
                            attack_scenario=f"An attacker passes `{rhs} == 0` to halt execution or poison state updates.",
                            recommendation=f"Guard `{rhs} > 0` (or `{rhs} != 0`) before dividing, or use `checked_div`.",
                            fv_recommendation="verify_in_lean",
                            fv_rationale="Prove non-zero divisor precondition and totality in Lean 4.",
                            evidence=[EvidenceRef(fn.file, line_no, _snippet(files, fn.file, line_no))],
                        )
                    )

            # 4. Unguarded fixed-width multiplication overflow (`x * y`)
            for mm in re.finditer(r"(?<![*/])(\*)(?![*=])", scan_line):
                idx = mm.start()
                lhs = _extract_mul_lhs(scan_line, idx)
                rhs = _extract_right_operand(scan_line, idx + 1)
                if not lhs or not rhs:
                    continue
                # Skip pointer deref / pointer type (`*const`, `*mut`, `let *p`, `(*ptr)`)
                if rhs in ("const", "mut") or lhs in ("", "as", "return", "let", "if", "while"):
                    continue
                if idx > 0 and scan_line[:idx].rstrip().endswith(("(", ",", "=", "{", "!", "&", "|", "+", "-")):
                    continue
                # Skip multiplications already widened to `u128` via `u128` operands or `u128` target
                if lhs in u128_vars or rhs in u128_vars:
                    continue
                assign_m = re.match(r"^\s*(?:let\s+(?:mut\s+)?)?([A-Za-z_][A-Za-z0-9_]*)\s*=", scan_line)
                if assign_m and assign_m.group(1) in u128_vars:
                    continue
                # Skip low-level C-ABI heap/account struct stride indexing (`CPI_INFOS + slot * 56`, `c + SEGMENTS + i * 32`)
                if _is_pointer_stride_mul(scan_line, idx, lhs, rhs, consts):
                    continue
                local_facts = _facts_at_body_offset(cur_line_start + idx, facts, if_spans, scoped_guards)
                local_facts = _ingest_short_circuit_prefix(scan_line, idx, local_facts)
                u_l = local_facts.get_upper(lhs)
                u_r = local_facts.get_upper(rhs)
                if u_l is not None and u_r is not None and u_l * u_r <= _U64_MAX:
                    continue
                # If multiplying by 0 or 1, never overflows
                c_l = _parse_num_or_const(lhs, consts)
                c_r = _parse_num_or_const(rhs, consts)
                if c_l in (0, 1) or c_r in (0, 1):
                    continue
                key = ("mul_overflow", line_no)
                if key not in seen_subkinds and "mul_overflow" not in fn_reported_kinds:
                    seen_subkinds.add(key)
                    fn_reported_kinds.add("mul_overflow")
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="RAT-004",
                            title=f"Unchecked fixed-width multiplication `{lhs} * {rhs}` can overflow `u64` in `{fn.name}`",
                            severity="high",
                            category="Arithmetic / Integer Overflow",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"Multiplication `{lhs} * {rhs}` at line {line_no} lacks domain upper bounds "
                                f"proving `{lhs} * {rhs} <= u64::MAX`, `u128` widening, or `checked_mul`."
                            ),
                            root_cause=(
                                "Unbounded `u64 * u64` arithmetic overflows `2^64 - 1` (wrapping in release "
                                "sBPF or trapping) even when followed by a division."
                            ),
                            attack_scenario=(
                                "Supplying large `u64` inputs causes the product to wrap around to a tiny "
                                "value, bypassing collateral/fee requirements or under-pricing swaps."
                            ),
                            recommendation=(
                                "Enforce explicit upper-bound domain guards (e.g. `<= 1_000_000_000`), widen "
                                "intermediate products to `u128`, or use `checked_mul`."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale="Prove the concrete `u64` overflow witness and verify bounded/widened arithmetic in Lean 4.",
                            evidence=[EvidenceRef(fn.file, line_no, _snippet(files, fn.file, line_no))],
                        )
                    )

    return findings


# ---------------------------------------------------------------------------
# RAT-005: AnTT soundness escapes & SHA-256 receipt drift
# ---------------------------------------------------------------------------


def _check_rat005_escapes_and_drift(
    ir: RattleIR,
    files: Dict[str, str],
    manifests: Optional[Dict[str, str]],
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    all_files: Dict[str, str] = {}
    all_files.update(manifests or {})
    all_files.update(files)

    # 1. Soundness escapes (`admit`, `sorry`, `postulate`, `--allow-holes`, `--allow-axioms`, `:with-axioms`, holes, custom axioms)
    seen_esc: Set[Tuple[str, str, int]] = set()
    for esc in ir.escapes:
        key = (esc.file, esc.kind, esc.line)
        if key in seen_esc:
            continue
        seen_esc.add(key)
        sev = (
            "critical"
            if esc.kind in ("admit", "sorry", "postulate", "allow_holes", "holes")
            else "high"
        )
        findings.append(
            AuditFinding(
                id="",
                rule_id="RAT-005",
                title=f"AnTT/Rattle soundness escape `{esc.kind}` in `{esc.file}`",
                severity=sev,
                category="Formal Verification / Soundness Escape",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{esc.file}` (line {esc.line}) contains soundness escape `{esc.kind}`: "
                    f"`{esc.snippet[:120]}`."
                ),
                root_cause=(
                    "Proof holes (`admit`/`sorry`), unverified `postulate`s, custom axioms, or "
                    "`--allow-holes`/`--allow-axioms` flags allow false theorems and broken contracts "
                    "to pass verification without proof."
                ),
                attack_scenario=(
                    "A hidden `admit`, `postulate`, or `:with-axioms` receipt masks an unproved or "
                    "false safety invariant in production Solana bytecode."
                ),
                recommendation=(
                    "Remove all `admit`/`sorry`/`postulate` escapes and `--allow-holes`/`--allow-axioms` "
                    "flags, and regenerate a clean `:verified` receipt with `0` holes and `0` custom axioms."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale="Independently prove the affected contract in Lean 4 with `#print axioms` (`0 sorryAx`).",
                evidence=[EvidenceRef(esc.file, esc.line, esc.snippet or _snippet(all_files, esc.file, esc.line))],
            )
        )

    # 2. Malformed / recursive JSON manifest errors
    for mpath, err_msg in sorted(ir.manifest_errors.items()):
        findings.append(
            AuditFinding(
                id="",
                rule_id="RAT-005",
                title=f"Invalid Rattle/AnTT manifest `{mpath}`",
                severity="high",
                category="Formal Verification / Receipt Integrity",
                confidence="high",
                source="static_analyzer",
                summary=err_msg,
                root_cause="The AnTT project or receipt manifest could not be safely parsed.",
                attack_scenario="Corrupted or crafted manifests bypass automated receipt and hash verification.",
                recommendation=f"Fix or regenerate `{mpath}` with valid JSON/receipt syntax.",
                fv_recommendation="patch_only",
                fv_rationale="Restore valid receipt integrity before trusting verification claims.",
                evidence=[EvidenceRef(mpath, 1, _snippet(all_files, mpath, 1))],
            )
        )

    # 3. SHA-256 drift between `.rt` source files and `.axioms`/`.verdict` receipts
    for receipt in ir.receipts:
        if receipt.parse_error:
            continue
        for ref_key, expected_hash, tprog in _resolve_receipt_targets(receipt, ir):
            if not _HEX64_RE.fullmatch(expected_hash):
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RAT-005",
                        title=f"Malformed SHA-256 digest for `{ref_key}` in `{receipt.file}`",
                        severity="high",
                        category="Formal Verification / Receipt Integrity",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Receipt `{receipt.file}` specifies non-SHA-256 digest `{expected_hash[:32]}` "
                            f"for `{ref_key}`."
                        ),
                        root_cause="Expected a 64-character hexadecimal SHA-256 source digest.",
                        attack_scenario="Malformed digests prevent cryptographic binding between source and proof receipt.",
                        recommendation=f"Regenerate `{receipt.file}` with the exact 64-hex SHA-256 digest of `{ref_key}`.",
                        fv_recommendation="patch_only",
                        fv_rationale="Cryptographic receipt binding must be intact before accepting proofs.",
                        evidence=[EvidenceRef(receipt.file, 1, _snippet(all_files, receipt.file, 1))],
                    )
                )
                continue
            if tprog is not None and tprog.sha256.lower() != expected_hash.lower():
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RAT-005",
                        title=f"SHA-256 drift between `{tprog.file}` and receipt `{receipt.file}`",
                        severity="critical",
                        category="Formal Verification / Source-Receipt Drift",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Receipt `{receipt.file}` attests `{ref_key}` SHA-256 `{expected_hash[:16]}...`, "
                            f"but `{tprog.file}` hashes to `{tprog.sha256[:16]}...`."
                        ),
                        root_cause=(
                            "The `.rt` source file was modified after the `.axioms`/`.verdict` proof "
                            "receipt was generated, invalidating the verification claim."
                        ),
                        attack_scenario=(
                            "An attacker or unreviewed edit modifies verified `.rt` logic while keeping an "
                            "old `:verified` receipt to bypass CI/audit gates."
                        ),
                        recommendation=(
                            f"Diff `{tprog.file}` against the verified commit and re-run AnTT/Lean 4 verification "
                            f"to produce an updated receipt matching `{tprog.sha256}`."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale="Re-verify the current `.rt` source directly in Lean 4 and update the receipt.",
                        evidence=[
                            EvidenceRef(receipt.file, 1, _snippet(all_files, receipt.file, 1)),
                            EvidenceRef(tprog.file, 1, _snippet(all_files, tprog.file, 1)),
                        ],
                    )
                )

    return findings


# ---------------------------------------------------------------------------
# RAT-006: Unsafe pointer/slice casts, unbounded loops, large stack arrays
# ---------------------------------------------------------------------------


def _extract_loop_body_at_line(fn: RattleFn, lline: int) -> str:
    """Locate the masked loop body `{ ... }` for the loop starting at `lline` inside `fn.masked_body`."""
    base_line = fn.body_start_line if fn.body_start_line > 0 else fn.line
    rel_line = max(0, lline - base_line)
    lines = fn.masked_body.splitlines(keepends=True)
    offset = sum(len(lines[i]) for i in range(min(rel_line, len(lines))))
    brace_idx = fn.masked_body.find("{", offset)
    if brace_idx == -1:
        return ""
    close_idx = _find_matching(fn.masked_body, brace_idx, "{", "}")
    if close_idx == -1:
        return fn.masked_body[brace_idx + 1 :]
    return fn.masked_body[brace_idx + 1 : close_idx]


def _is_var_clamped_in_fn(var: str, fn: RattleFn, consts: Dict[str, int], facts: _DomainFacts) -> bool:
    """Return True if `var` has a small upper bound (<= 4096) via facts, clamping, or small expected check."""
    u = facts.get_upper(var)
    if u is not None and u <= 4096:
        return True
    v = re.escape(var)
    # Clamping: `if var > CONST { var = CONST; }` or `if var >= CONST { var = CONST; }`
    for m in re.finditer(
        rf"\bif\s+\(?\s*{v}\s*(?:>|>=)\s*([0-9_]+|[A-Za-z_][A-Za-z0-9_]*)\s*\)?\s*\{{\s*{v}\s*=\s*([0-9_]+|[A-Za-z_][A-Za-z0-9_]*)\s*;\s*\}}",
        fn.masked_body,
    ):
        c1 = _parse_num_or_const(m.group(1), consts)
        c2 = _parse_num_or_const(m.group(2), consts)
        if c1 is not None and c2 is not None and max(c1, c2) <= 4096:
            return True
    # Clamping via `.min(CONST)`
    for m in re.finditer(rf"\b{v}\s*=\s*{v}\.min\s*\(\s*([0-9_]+|[A-Za-z_][A-Za-z0-9_]*)\s*\)", fn.masked_body):
        c = _parse_num_or_const(m.group(1), consts)
        if c is not None and c <= 4096:
            return True
    # Guarded equality `if var != expected { return ...; }` where `expected` starts at small constant <= 1024
    for m in re.finditer(
        rf"\bif\s+{v}\s*!=\s*([A-Za-z_][A-Za-z0-9_]*)\s*\{{\s*return\b",
        fn.masked_body,
    ):
        exp_var = m.group(1)
        im = re.search(
            rf"\blet\s+(?:mut\s+)?{re.escape(exp_var)}\s*(?::[^=;]+)?=\s*([0-9_]+|[A-Za-z_][A-Za-z0-9_]*)\s*;",
            fn.masked_body,
        )
        if im:
            c = _parse_num_or_const(im.group(1), consts)
            if c is not None and c <= 1024:
                return True
    return False


def _is_loop_effectively_bounded(
    fn: RattleFn,
    lline: int,
    lhdr: str,
    is_bounded: bool,
    consts: Dict[str, int],
    facts: _DomainFacts,
    field_bounds: Dict[str, Tuple[Optional[int], Optional[int]]],
) -> bool:
    """Return True if a loop is statically bounded, explicitly clamped, a Solana account walker, or convergent isqrt."""
    if is_bounded:
        return True
    hdr = lhdr.strip()
    if not hdr.startswith("while"):
        return False
    cond = _strip_outer_parens(hdr[5:].strip())
    loop_body = _extract_loop_body_at_line(fn, lline)

    # 1. Solana serialized account-input buffer walker:
    #    walks via `next_account(...)` or `account(input, i)` bounded by tx account count
    if re.search(r"\bnext_account\s*\(", loop_body):
        if re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\s*(?:\+=\s*1|=\s*[A-Za-z_][A-Za-z0-9_]*\s*\+\s*1)\b", loop_body):
            return True
    if re.search(r"\baccount\s*\(\s*input\s*,", loop_body):
        if re.search(r"\bload_u64\s*\(\s*input\s*\)", fn.masked_body):
            return True

    # 2. Compound `while` condition with a bounded/clamped loop counter conjunct:
    #    e.g. `while bits < 128 && (n >> bits) > 0`, `while k < steps && rate > end`,
    #         `while i + 1 < n && s > ...`, `while i < n` (caller/field/clamped bounded)
    for conj in _split_top_level_logical(_normalize_unicode_ops(cond), "&&"):
        cmp_parts = _split_top_level_cmp(conj)
        if not cmp_parts:
            continue
        lhs, op, rhs = cmp_parts
        if op not in ("<", "<="):
            continue
        # Handle `i < bound` or `i + 1 < bound`
        vm = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)(?:\s*\+\s*[0-9_]+)?", lhs.strip())
        if not vm:
            continue
        ivar = vm.group(1)
        has_inc = bool(
            re.search(
                rf"\b{re.escape(ivar)}\s*(?:\+=\s*[1-9]|=\s*{re.escape(ivar)}\s*\+\s*[1-9])",
                loop_body,
            )
        )
        if not has_inc:
            continue
        rhs_s = rhs.strip()
        c_hi = _parse_num_or_const(rhs_s, consts)
        if c_hi is not None and c_hi <= 4096:
            return True
        if _is_var_clamped_in_fn(rhs_s, fn, consts, facts):
            return True

    # 3. Decreasing loop initialized from a workspace-bounded field (`let mut i = Config::at(c).segment_count - 1; ... i -= 1;`)
    dec_m = re.search(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:-=\s*1|=\s*\1\s*-\s*1)\b", loop_body)
    if dec_m:
        dvar = dec_m.group(1)
        init_m = re.search(
            rf"\blet\s+mut\s+{re.escape(dvar)}\s*(?::[^=;]+)?=\s*([^;]+);",
            fn.masked_body,
        )
        if init_m:
            init_expr = init_m.group(1).strip()
            u_init = facts.get_upper(init_expr)
            if u_init is not None and u_init <= 4096:
                return True
            fld_m = re.search(r"\.([A-Za-z_][A-Za-z0-9_]*)\b", init_expr)
            if fld_m and fld_m.group(1) in field_bounds:
                _, fhi = field_bounds[fld_m.group(1)]
                if fhi is not None and fhi <= 4096:
                    return True

    # 4. Convergent Newton-Raphson integer square root (`while y < x { x = y; y = (x + n / x) / 2; }`)
    nw_m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\s*<\s*([A-Za-z_][A-Za-z0-9_]*)", cond)
    if nw_m:
        yvar, xvar = nw_m.group(1), nw_m.group(2)
        if re.search(rf"\b{re.escape(xvar)}\s*=\s*{re.escape(yvar)}\s*;", loop_body) and re.search(
            rf"\b{re.escape(yvar)}\s*=\s*\(\s*{re.escape(xvar)}\s*\+[^)]*/\s*{re.escape(xvar)}\s*\)\s*/\s*2\b",
            loop_body,
        ):
            return True

    return False


def _check_rat006_unsafe_loops_stack(
    prog: RattleProgram,
    files: Dict[str, str],
    ir: Optional[RattleIR] = None,
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    consts = _collect_workspace_consts(prog, ir)
    field_bounds, offset_uppers = _collect_workspace_field_bounds(prog, ir, consts)
    caller_param_bounds = _collect_caller_param_bounds(prog, consts)

    for fn in prog.functions:
        # 1. `unsafe fn` or `unsafe { ... }` blocks
        if fn.is_unsafe:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-006",
                    title=f"Unsafe function `unsafe fn {fn.name}` bypasses memory safety",
                    severity="high",
                    category="Memory Safety / Unsafe Block",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"`{fn.name}` is declared `unsafe`, opting out of memory-safety and alignment guarantees.",
                    root_cause="Unsafe pointer/slice casts on raw Solana account bytes risk UB and unaligned reads on sBPF.",
                    attack_scenario="Crafted or misaligned account buffers cause out-of-bounds memory corruption or sBPF faults.",
                    recommendation="Replace `unsafe` pointer casts with safe fixed-offset byte parsing (`from_le_bytes`).",
                    fv_recommendation="patch_only",
                    fv_rationale="Eliminate `unsafe` operations before formal verification.",
                    evidence=[EvidenceRef(fn.file, fn.line, _snippet(files, fn.file, fn.line))],
                )
            )
        for uline, usnip in fn.unsafe_blocks:
            is_ptr_cast = bool(
                re.search(
                    r"\bas\s+\*(?:const|mut)\b|from_raw_parts|transmute|read_unaligned|ptr::|offset\s*\(",
                    usnip,
                )
            )
            title = (
                f"Raw `unsafe` pointer/slice cast in `{fn.name}`"
                if is_ptr_cast
                else f"Raw `unsafe` block in `{fn.name}`"
            )
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-006",
                    title=title,
                    severity="high",
                    category="Memory Safety / Unsafe Pointer Cast",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"`{fn.name}` executes an `unsafe` block at line {uline}, bypassing Rattle/AnTT "
                        f"bounds and alignment checks."
                    ),
                    root_cause=(
                        "Casting unaligned Solana account byte slices via raw pointers or `transmute` "
                        "causes undefined behavior and falls outside AnTT's verified subset."
                    ),
                    attack_scenario=(
                        "An attacker supplies a truncated or misaligned account buffer to trigger "
                        "out-of-bounds reads/writes or corrupt adjacent account memory."
                    ),
                    recommendation=(
                        "Eliminate `unsafe` blocks and parse account bytes using explicit length checks "
                        "and safe little-endian conversions."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Remove `unsafe` memory operations so the function stays within the verified safe subset.",
                    evidence=[EvidenceRef(fn.file, uline, _snippet(files, fn.file, uline))],
                )
            )

        # 2. Unbounded loops
        fn_facts: Optional[_DomainFacts] = None
        for lline, lhdr, is_bounded in fn.loops:
            if is_bounded:
                continue
            if fn_facts is None:
                fn_facts = _build_fn_domain_facts(
                    fn,
                    consts,
                    field_bounds=field_bounds,
                    offset_uppers=offset_uppers,
                    caller_bounds=caller_param_bounds.get(fn.name),
                )
            if _is_loop_effectively_bounded(fn, lline, lhdr, is_bounded, consts, fn_facts, field_bounds):
                continue
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-006",
                    title=f"Unbounded loop `{lhdr[:60]}` in `{fn.name}` risks CU exhaustion",
                    severity="high",
                    category="Resource Exhaustion / Unbounded Loop",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Loop `{lhdr[:80]}` at line {lline} in `{fn.name}` has no statically bounded "
                        f"iteration cap."
                    ),
                    root_cause=(
                        "Unbounded `loop`/`while` or attacker-sized iteration counts can exhaust Solana's "
                        "compute-unit budget and break `#[total]` termination guarantees."
                    ),
                    attack_scenario=(
                        "An attacker supplies inputs forcing excessive iterations, causing permanent DoS "
                        "or compute-unit failure on-chain."
                    ),
                    recommendation=(
                        "Replace unbounded loops with a statically bounded `for i in 0..MAX_ITERS` loop "
                        "with a small constant upper bound."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale="Bound loop iteration counts and prove termination / totality in Lean 4.",
                    evidence=[EvidenceRef(fn.file, lline, _snippet(files, fn.file, lline))],
                )
            )

        # 3. Large stack arrays (>= 4096 bytes / >= 512 u64s risking Solana sBPF 4 KB stack overflow)
        for aline, asnip, etype, count, byte_size in fn.stack_arrays:
            if byte_size < 4096:
                continue
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-006",
                    title=f"Large stack array `{asnip}` ({byte_size} bytes) in `{fn.name}` risks sBPF 4 KB stack overflow",
                    severity="high",
                    category="Runtime Safety / sBPF Stack Overflow",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Stack allocation `{asnip}` ({count} × `{etype}` = {byte_size} bytes) at line {aline} "
                        f"meets or exceeds Solana sBPF's 4096-byte per-frame stack limit."
                    ),
                    root_cause=(
                        "Solana's sBPF VM enforces a strict 4 KB (4096-byte) stack frame limit per function call; "
                        "local arrays `>= 4096` bytes overflow the stack frame at runtime."
                    ),
                    attack_scenario=(
                        f"Invoking `{fn.name}` triggers an immediate sBPF stack access violation, "
                        f"bricking the instruction on-chain even if mathematical contracts pass."
                    ),
                    recommendation=(
                        "Keep per-frame stack allocations well below 4096 bytes (e.g. `< 2048` bytes) or "
                        "store large buffers in zero-copy account data."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Reduce stack frame footprint below Solana's 4 KB sBPF limit.",
                    evidence=[EvidenceRef(fn.file, aline, _snippet(files, fn.file, aline))],
                )
            )

    return findings


# ---------------------------------------------------------------------------
# RAT-007: Protocol-level economic exploits beyond local `ensures`
# ---------------------------------------------------------------------------


def _fn_has_direct_slippage_guard(fn: RattleFn) -> bool:
    blob = "\n".join([fn.masked_body, fn.raw_params] + [c.expr for c in fn.contracts])
    norm = _normalize_unicode_ops(blob)
    if re.search(
        r"\b(?:min_out|min_amount_out|min_received|min_payout)\b\s*(?:<=|<|>|>=)"
        r"|(?:<=|<|>|>=)\s*\b(?:min_out|min_amount_out|min_received|min_payout)\b",
        norm,
        re.IGNORECASE,
    ):
        return True
    # Explicit slippage error return / require (e.g. `if tokens < b { return SLIPPAGE; }`, `ERR_SLIPPAGE`)
    if re.search(
        r"\breturn\s+(?:Err\s*\(\s*)?[A-Za-z0-9_:]*SLIPPAGE[A-Za-z0-9_]*\b"
        r"|\b(?:require|assert|ensure)!?\s*\([^;]*SLIPPAGE",
        norm,
        re.IGNORECASE,
    ) and re.search(r"(?:<=|<|>|>=)", norm):
        return True
    return False


def _check_rat007_economic_protocols(
    prog: RattleProgram,
    files: Dict[str, str],
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    fn_by_name = {fn.name: fn for fn in prog.functions}
    direct_slippage = {fn.name: _fn_has_direct_slippage_guard(fn) for fn in prog.functions}

    for fn in prog.functions:
        blob = "\n".join([fn.masked_body, fn.raw_params] + [c.expr for c in fn.contracts])
        norm = _normalize_unicode_ops(blob)

        # 1. Oracle / price feed missing staleness, positive-price, or confidence validation
        has_oracle_ctx = bool(
            re.search(
                r"\b(?:oracle|price_feed|pyth|switchboard|oracle_price|feed_price|publish_time|ema_price|updated_at)\b|\bfeed\.(?:price|updated|publish_time|conf|confidence)\b",
                norm,
                re.IGNORECASE,
            )
        )
        if has_oracle_ctx:
            has_pos_price = bool(
                re.search(
                    r"\b(?:[A-Za-z0-9_]+\.)?(?:price|oracle_price|feed_price|ema_price)\s*(?:>\s*0|>=\s*1|!=\s*0)|0\s*<\s*(?:[A-Za-z0-9_]+\.)?(?:price|oracle_price|feed_price|ema_price)",
                    norm,
                    re.IGNORECASE,
                )
            ) or bool(
                re.search(
                    r"\bif\s+[^{]*\b(?:[A-Za-z0-9_]+\.)?(?:price|oracle_price|feed_price|ema_price)\s*(?:==\s*0|<=\s*0)",
                    norm,
                    re.IGNORECASE,
                )
            )
            has_staleness = bool(
                re.search(
                    r"(?:\b|_)(?:max_age|max_staleness|staleness|stale|clock|unix_timestamp|current_slot|current_ts|now_ts)(?:\b|_)",
                    norm,
                    re.IGNORECASE,
                )
            ) and bool(
                re.search(
                    r"(?:<=|<|>|>=)\s*(?:[A-Za-z0-9_]*(?:max_age|max_staleness|staleness)|[1-9][0-9_]*)\b"
                    r"|(?:[A-Za-z0-9_]*(?:now|clock|current_slot|current_ts|unix_timestamp)[A-Za-z0-9_]*)\s*-\s*"
                    r"(?:[A-Za-z0-9_]+\.)?(?:[A-Za-z0-9_]*(?:updated|updated_at|publish_time|last_updated|slot|timestamp))",
                    norm,
                    re.IGNORECASE,
                )
            )
            has_conf_field = bool(
                re.search(r"(?:\b|_)(?:conf|confidence|ema_conf)(?:\b|_)", norm, re.IGNORECASE)
            )
            has_conf_check = (not has_conf_field) or bool(
                re.search(
                    r"(?:[A-Za-z0-9_]+\.)?(?:[A-Za-z0-9_]*_)?(?:conf|confidence|ema_conf)\s*(?:<=|<|>|>=|\*)",
                    norm,
                    re.IGNORECASE,
                )
            )
            missing_oracle: List[str] = []
            if not has_pos_price:
                missing_oracle.append("positive price check (`price > 0`)")
            if not has_staleness:
                missing_oracle.append("staleness/freshness check (`now - updated <= max_age`)")
            if not has_conf_check:
                missing_oracle.append("confidence interval bound (`conf * K <= price`)")
            if missing_oracle:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RAT-007",
                        title=f"Unvalidated oracle price feed in `{fn.name}`",
                        severity="high",
                        category="Economic Security / Oracle Manipulation",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{fn.name}` consumes oracle price data without enforcing "
                            f"{', '.join(missing_oracle)}."
                        ),
                        root_cause=(
                            "Local arithmetic `ensures` contracts do not verify off-chain oracle liveness, "
                            "positivity, or confidence bounds."
                        ),
                        attack_scenario=(
                            "An attacker exploits a stale, zero, or wide-confidence oracle quote to "
                            "liquidate healthy positions or borrow against inflated collateral."
                        ),
                        recommendation=(
                            "Enforce `price > 0`, `now - publish_time <= max_age`, and confidence ratio "
                            "checks before settling value using oracle prices."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale="Prove oracle freshness and positive-price bounds are required for settlement in Lean 4.",
                        evidence=[EvidenceRef(fn.file, fn.line, _snippet(files, fn.file, fn.line))],
                    )
                )

        # 2. AMM swap / payout missing `min_out` slippage or zero-output guard
        has_min_out_param = any(
            re.search(r"min_out|min_amount_out|min_received|slippage", p.lower())
            for p, _ in fn.params
        )
        is_protocol_swap = (
            bool(re.search(r"swap|exchange|amm|redeem|trade", fn.name.lower()))
            and (
                fn.is_entrypoint
                or bool(fn.extern_calls)
                or bool(re.search(r"&mut\b|transfer|invoke|accounts|pool\.|vault\.", blob))
            )
        )
        if has_min_out_param or is_protocol_swap:
            has_slippage_guard = direct_slippage.get(fn.name, False)
            if not has_slippage_guard:
                # 1-hop intra-file delegation (e.g. `trade` -> `trade_core`)
                for cname in _extract_called_fn_names(fn.masked_body):
                    if cname != fn.name and cname in fn_by_name and direct_slippage.get(cname, False):
                        has_slippage_guard = True
                        break
            if not has_slippage_guard:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RAT-007",
                        title=f"AMM swap/payout `{fn.name}` lacks `min_out` slippage protection",
                        severity="high",
                        category="Economic Security / Missing Slippage Guard",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Swap/payout function `{fn.name}` does not enforce a minimum output "
                            f"(`amount_out >= min_out`) slippage bound."
                        ),
                        root_cause=(
                            "Even when constant-product `k_never_falls` holds locally, omitting a user-specified "
                            "`min_out` check allows sandwich attacks to drain user execution value to ~0."
                        ),
                        attack_scenario=(
                            "A MEV searcher front-runs the swap to move pool reserves, forces the victim's "
                            "trade to settle for near-zero output, and back-runs to capture the profit."
                        ),
                        recommendation=(
                            "Accept a `min_out: u64` parameter and reject execution if `amount_out < min_out` "
                            "or `amount_out == 0`."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale="Prove in Lean 4 that settled swaps satisfy `amount_out >= min_out` and `amount_out > 0`.",
                        evidence=[EvidenceRef(fn.file, fn.line, _snippet(files, fn.file, fn.line))],
                    )
                )

        # 3. Token-2022 transfer without fee/extension guard
        uses_token2022 = bool(
            re.search(
                r"token_?2022|TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb|mint2022",
                blob,
                re.IGNORECASE,
            )
        )
        does_transfer = bool(re.search(r"(?:\b|_)transfer(?:_checked)?\b", blob, re.IGNORECASE))
        if uses_token2022 and does_transfer:
            has_t22_guard = bool(
                re.search(
                    r"transfer_fee|fee_bps|withheld|has_extension|check_extension|extension|balance_after|actual_received|net_amount|transfer_checked_with_fee|transfer_fee_checked",
                    blob,
                    re.IGNORECASE,
                )
            )
            if not has_t22_guard:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RAT-007",
                        title=f"Token-2022 transfer in `{fn.name}` lacks transfer-fee/extension guard",
                        severity="high",
                        category="Economic Security / Token-2022 Fee Accounting",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{fn.name}` performs a Token-2022 transfer without accounting for "
                            f"TransferFeeConfig withheld fees or dangerous mint extensions."
                        ),
                        root_cause=(
                            "Token-2022 mints can deduct transfer fees or execute transfer hooks; crediting "
                            "the nominal `amount` instead of actual received balance creates vault insolvency."
                        ),
                        attack_scenario=(
                            "An attacker deposits a fee-bearing Token-2022 mint, receives 100% nominal credit "
                            "while the vault receives less, and drains other depositors' funds."
                        ),
                        recommendation=(
                            "Use `transfer_checked_with_fee` / measure `balance_after - balance_before` and "
                            "explicitly validate allowed Token-2022 mint extensions."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale="Prove fee-inclusive balance conservation in Lean 4.",
                        evidence=[EvidenceRef(fn.file, fn.line, _snippet(files, fn.file, fn.line))],
                    )
                )

    return findings


# ---------------------------------------------------------------------------
# RAT-008: Vacuous preconditions & deadlocked `#[total]` liveness
# ---------------------------------------------------------------------------


def _find_contradiction_in_conjuncts(
    conjuncts: Sequence[str],
    unsigned_vars: Set[str],
    consts: Dict[str, int],
) -> Optional[str]:
    """Return a human-readable contradiction explanation if `conjuncts` are unsatisfiable, else None."""
    lo: Dict[str, int] = {}
    hi: Dict[str, int] = {}
    neq_vals: Dict[str, Set[int]] = {}
    pos_atoms: Set[str] = set()
    neg_atoms: Set[str] = set()
    # Directed pairwise relations: (a, b) -> set of ops in {"<", "<=", "==", "!="}
    pair_ops: Dict[Tuple[str, str], Set[str]] = {}

    def _add_lo(var: str, val: int) -> None:
        if var not in lo or val > lo[var]:
            lo[var] = val

    def _add_hi(var: str, val: int) -> None:
        if var not in hi or val < hi[var]:
            hi[var] = val

    for var in unsigned_vars:
        lo.setdefault(var, 0)

    for raw_c in conjuncts:
        s = _strip_outer_parens(_normalize_unicode_ops(raw_c))
        if not s:
            continue
        if s.lower() == "false":
            return "literal `false` precondition"
        if s.startswith("!"):
            inner = _canonical_atom(s[1:].strip())
            if inner == "true":
                return "literal `!true` precondition"
            neg_atoms.add(inner)
            if inner in pos_atoms:
                return f"contradictory boolean condition `{inner}` and `!{inner}`"
            continue
        if _ATOM_RE.fullmatch(s):
            ca = _canonical_atom(s)
            pos_atoms.add(ca)
            if ca in neg_atoms:
                return f"contradictory boolean condition `{ca}` and `!{ca}`"
            continue

        cmp_parts = _split_top_level_cmp(s)
        if not cmp_parts:
            continue
        lhs, op, rhs = cmp_parts
        l_num = _parse_num_or_const(lhs, consts)
        r_num = _parse_num_or_const(rhs, consts)

        # Constant-constant comparison (e.g. `0 == 1`, `10 < 5`)
        if l_num is not None and r_num is not None:
            holds = {
                "==": l_num == r_num,
                "!=": l_num != r_num,
                "<": l_num < r_num,
                "<=": l_num <= r_num,
                ">": l_num > r_num,
                ">=": l_num >= r_num,
            }[op]
            if not holds:
                return f"unsatisfiable constant comparison `{lhs} {op} {rhs}`"
            continue

        # Variable vs constant
        if l_num is None and r_num is not None:
            v = _canonical_atom(lhs)
            if op == ">":
                _add_lo(v, r_num + 1)
            elif op == ">=":
                _add_lo(v, r_num)
            elif op == "<":
                _add_hi(v, r_num - 1)
            elif op == "<=":
                _add_hi(v, r_num)
            elif op == "==":
                _add_lo(v, r_num)
                _add_hi(v, r_num)
            elif op == "!=":
                neq_vals.setdefault(v, set()).add(r_num)
            continue

        if l_num is not None and r_num is None:
            v = _canonical_atom(rhs)
            fop = _flip_op(op)
            if fop == ">":
                _add_lo(v, l_num + 1)
            elif fop == ">=":
                _add_lo(v, l_num)
            elif fop == "<":
                _add_hi(v, l_num - 1)
            elif fop == "<=":
                _add_hi(v, l_num)
            elif fop == "==":
                _add_lo(v, l_num)
                _add_hi(v, l_num)
            elif fop == "!=":
                neq_vals.setdefault(v, set()).add(l_num)
            continue

        # Variable vs variable
        va = _canonical_atom(lhs)
        vb = _canonical_atom(rhs)
        if va == vb and op in ("<", ">", "!="):
            return f"irreflexive contradiction `{lhs} {op} {rhs}`"
        if op == "<":
            pair_ops.setdefault((va, vb), set()).add("<")
        elif op == "<=":
            pair_ops.setdefault((va, vb), set()).add("<=")
        elif op == ">":
            pair_ops.setdefault((vb, va), set()).add("<")
        elif op == ">=":
            pair_ops.setdefault((vb, va), set()).add("<=")
        elif op == "==":
            pair_ops.setdefault((va, vb), set()).add("==")
            pair_ops.setdefault((vb, va), set()).add("==")
        elif op == "!=":
            pair_ops.setdefault((va, vb), set()).add("!=")
            pair_ops.setdefault((vb, va), set()).add("!=")

    # Check per-variable interval satisfiability
    for v in sorted(set(lo.keys()) | set(hi.keys())):
        vlo = lo.get(v)
        vhi = hi.get(v)
        if vlo is not None and vhi is not None:
            if vlo > vhi:
                return f"empty domain for `{v}` (requires `{v} >= {vlo}` and `{v} <= {vhi}`)"
            if vlo == vhi and vlo in neq_vals.get(v, set()):
                return f"contradictory equality/inequality for `{v}` (`== {vlo}` and `!= {vlo}`)"

    # Check pairwise variable contradictions
    for (va, vb), ops in sorted(pair_ops.items()):
        rev_ops = pair_ops.get((vb, va), set())
        if "<" in ops and ("<" in rev_ops or "<=" in rev_ops or "==" in ops):
            return f"contradictory ordering between `{va}` and `{vb}`"
        if "==" in ops and "!=" in ops:
            return f"contradictory `{va} == {vb}` and `{va} != {vb}`"

    return None


def _negate_guard_to_conjuncts(guard: str) -> List[str]:
    """Convert an early-return `if bad { return ...; }` guard into fallthrough conjuncts."""
    norm = _normalize_unicode_ops(guard)
    if "&&" in norm:
        return []
    out: List[str] = []
    for disj in _split_top_level_logical(norm, "||"):
        s = _strip_outer_parens(disj)
        if s.lower() == "true":
            out.append("false")
            continue
        if s.startswith("!"):
            out.append(s[1:].strip())
            continue
        cmp_parts = _split_top_level_cmp(s)
        if cmp_parts:
            lhs, op, rhs = cmp_parts
            out.append(f"{lhs} {_negate_op(op)} {rhs}")
    return out


def _check_rat008_vacuous_preconditions(
    prog: RattleProgram,
    files: Dict[str, str],
) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for fn in prog.functions:
        req_contracts = [c for c in fn.contracts if c.kind == "requires"]
        if not req_contracts and not fn.domain_guards:
            continue

        unsigned_vars: Set[str] = set()
        for pname, ptype in fn.params:
            pt = ptype.strip().lstrip("&").replace("mut ", "").strip()
            if pt in _UNSIGNED_TYPES:
                unsigned_vars.add(_canonical_atom(pname))
            elif re.search(r"\[\s*(?:u8|u16|u32|u64|u128|usize)\s*;", pt):
                # Array elements like `state[0]`, `args[1]` are unsigned
                pass

        # Collect conjuncts from `requires` clauses (skip disjunctive `requires` that have top-level `||`)
        req_conjuncts: List[str] = []
        for rc in req_contracts:
            norm = _normalize_unicode_ops(rc.expr)
            if "||" not in norm:
                req_conjuncts.extend(_split_top_level_logical(norm, "&&"))
            elif _strip_outer_parens(norm).lower() == "false":
                req_conjuncts.append("false")

        reason = _find_contradiction_in_conjuncts(req_conjuncts, unsigned_vars, prog.consts)
        ev_line = req_contracts[0].line if req_contracts else fn.line
        source_kind = "precondition (`requires`)"

        # Check individual conjunctive `if <cond>` guards for self-contradiction
        # (e.g. `if count == 9 && count == 10 { return 1; }` -> contradiction;
        #  `if count != 9 && count != 10 && count != 11 { return ...; }` -> satisfiable allowlist!)
        if reason is None:
            for gline, g in fn.domain_guards:
                raw_g = g[7:] if g.startswith("ASSERT:") else g
                norm = _normalize_unicode_ops(raw_g)
                if "||" not in norm and "&&" in norm:
                    g_conjs = _split_top_level_logical(norm, "&&")
                    sub_reason = _find_contradiction_in_conjuncts(g_conjs, unsigned_vars, prog.consts)
                    if sub_reason is not None:
                        reason = sub_reason
                        ev_line = gline
                        source_kind = "domain guard / precondition"
                        break

        # Combine fallthroughs ONLY across unconditional top-level early-return guards (depth 0, not `else if`)
        # and `ASSERT:` guards so mutually exclusive nested `if` / `else if` branches never collide.
        if reason is None:
            base_line = fn.body_start_line if fn.body_start_line > 0 else fn.line
            top_guards = _extract_top_level_early_guards(fn.masked_body, base_line)
            guard_conjuncts: List[str] = []
            first_guard_line = top_guards[0][0] if top_guards else (fn.domain_guards[0][0] if fn.domain_guards else fn.line)
            for _, g in top_guards:
                guard_conjuncts.extend(_negate_guard_to_conjuncts(g))
            for _, g in fn.domain_guards:
                if g.startswith("ASSERT:"):
                    norm = _normalize_unicode_ops(g[7:])
                    if "||" not in norm:
                        guard_conjuncts.extend(_split_top_level_logical(norm, "&&"))
            if guard_conjuncts:
                combined = req_conjuncts + guard_conjuncts
                reason = _find_contradiction_in_conjuncts(combined, unsigned_vars, prog.consts)
                if reason is not None:
                    ev_line = first_guard_line
                    source_kind = "domain guard / precondition"

        if reason is not None:
            is_high = fn.is_total or any(c.kind == "ensures" for c in fn.contracts)
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RAT-008",
                    title=f"Vacuous {source_kind} deadlocks `{fn.name}`",
                    severity="high" if is_high else "medium",
                    category="Formal Verification / Vacuous Precondition",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Function `{fn.name}` has an unsatisfiable {source_kind}: {reason}."
                    ),
                    root_cause=(
                        "Contradictory `requires` clauses or mutually exclusive domain guards have an empty "
                        "input domain, causing every `ensures` postcondition to hold vacuously (ex falso quodlibet) "
                        "while deadlocking `#[total]` liveness."
                    ),
                    attack_scenario=(
                        f"Any caller invoking `{fn.name}` is unconditionally rejected (liveness deadlock), "
                        f"and formal proofs of `{fn.name}`'s `ensures` provide zero real behavioral assurance."
                    ),
                    recommendation=(
                        f"Fix the conflicting bounds in `{fn.name}` so the precondition domain is satisfiable "
                        f"and prove an existential progress witness (`∃ inputs, requires inputs`) in Lean 4."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale="Prove the precondition unsatisfiability counterexample and verify non-vacuity (`eligible_progress`) in Lean 4.",
                    evidence=[EvidenceRef(fn.file, ev_line, _snippet(files, fn.file, ev_line))],
                )
            )

    return findings


# ---------------------------------------------------------------------------
# Entrypoint
# ---------------------------------------------------------------------------


def run_rattle_detectors(
    ir: RattleIR,
    rattle_files: Dict[str, str],
    rattle_manifests: Optional[Dict[str, str]] = None,
) -> List[AuditFinding]:
    """Run all deterministic Solana Rattle security detectors (`RAT-001` through `RAT-008`)."""
    findings: List[AuditFinding] = []
    if not ir.programs and not ir.receipts and not ir.escapes and not ir.manifest_errors:
        return findings

    for prog in ir.programs:
        findings.extend(_check_rat001_contracts(prog, ir, rattle_files))
        findings.extend(_check_rat002_extern_boundaries(prog, rattle_files, ir=ir))
        findings.extend(_check_rat003_sentinel_and_tag(prog, rattle_files))
        findings.extend(_check_rat004_arithmetic(prog, rattle_files, ir=ir))
        findings.extend(_check_rat006_unsafe_loops_stack(prog, rattle_files, ir=ir))
        findings.extend(_check_rat007_economic_protocols(prog, rattle_files))
        findings.extend(_check_rat008_vacuous_preconditions(prog, rattle_files))

    findings.extend(_check_rat005_escapes_and_drift(ir, rattle_files, rattle_manifests))
    return findings
