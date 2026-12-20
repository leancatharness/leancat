"""Deterministic Rootbit v2.5 Solana security & formal-specification detectors."""
from __future__ import annotations

import hashlib
import re
from pathlib import PurePosixPath
from typing import Dict, List, Optional, Sequence, Set, Tuple

from leancat.analyze.detectors import AuditFinding, EvidenceRef
from leancat.analyze.rootbit_parser import (
    SPL_TOKEN_2022_PROGRAM_ID,
    SPL_TOKEN_PROGRAM_ID,
    RootbitAccount,
    RootbitIR,
    RootbitProgram,
    _safe_sha256,
)

ROOTBIT_RULE_TAXONOMY: Dict[str, Tuple[str, str]] = {
    "RB-001": ("CWE-285", "Rootbit: Missing Account Ownership or Authority Binding"),
    "RB-002": ("CWE-345", "Rootbit: Unchecked Enum or Missing Account Discriminant Guard"),
    "RB-003": ("CWE-284", "Rootbit: Unchecked Account Closure Beneficiary"),
    "RB-004": ("CWE-345", "Rootbit: Missing PDA Signer, Vault Authority, or Mint Binding"),
    "RB-005": ("CWE-693", "Rootbit: Unchecked Token-2022 Extensions or Raw SPL Invoke"),
    "RB-006": ("CWE-754", "Rootbit: Unvalidated Oracle Feed or Clock Sysvar Freshness"),
    "RB-007": ("CWE-682", "Rootbit: Division Truncation, Reserved Error Code, or Missing Formal Spec"),
    "RB-008": ("CWE-354", "Rootbit: Lockfile SHA-256 Vendor Integrity Mismatch"),
}

_AUTHORITY_FIELD_NAMES = frozenset({
    "authority",
    "admin",
    "owner",
    "governor",
    "operator",
    "updater",
    "minter",
    "pauser",
    "controller",
})

_DISCRIMINANT_FIELD_NAMES = frozenset({
    "kind",
    "disc",
    "discriminator",
})

_ORACLE_PRICE_FIELDS = (
    "price",
    "spot_price",
    "mark_price",
    "exchange_rate",
    "ema",
    "ema_price",
)

_ORACLE_UPDATED_FIELDS = (
    "updated",
    "updated_at",
    "publish_time",
    "timestamp",
    "last_updated",
    "posted",
    "slot",
)

_ORACLE_CONF_FIELDS = (
    "confidence",
    "conf",
    "ema_conf",
)

_VALUE_MOVING_OPS = frozenset({
    "invoke",
    "transfer_checked",
    "transfer_fee_checked",
    "mint_to_checked",
    "burn_checked",
})

_HEX64_RE = re.compile(r"^[a-f0-9]{64}$")
_PKG_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_PRIV_INNER_RE = re.compile(r"^(?:read|write|sign|write_sign)\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)$")
_ORACLE_ACCT_NAME_HINTS = ("oracle", "feed", "price_feed", "pyth", "switchboard")
_ORACLE_SPECIFIC_FIELDS = frozenset({
    "ema",
    "ema_price",
    "ema_conf",
    "confidence",
    "conf",
    "updated",
    "updated_at",
    "publish_time",
    "timestamp",
    "last_updated",
    "posted",
    "oracle",
    "feed",
    "price_feed",
})


def _snippet(files: Dict[str, str], relpath: str, line: int) -> str:
    lines = files.get(relpath, "").splitlines()
    if 1 <= line <= len(lines):
        return lines[line - 1].strip()
    return ""


def _base_type(type_str: str) -> str:
    return type_str.split("[", 1)[0].strip()


def _normalize_ws(expr: str) -> str:
    return re.sub(r"\s+", " ", expr.strip())


def _strip_outer_parens(expr: str) -> str:
    """Strip balanced outer parentheses from an expression, e.g. `(a == b)` -> `a == b`."""
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        wraps_all = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wraps_all = False
                    break
        if wraps_all and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _simplify_atomic_parens(expr: str) -> str:
    """Unwrap redundant parens around simple atoms like `(feed.price)` -> `feed.price`."""
    s = _strip_outer_parens(expr)
    prev = None
    atom_re = re.compile(r"\(\s*([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?|\d+)\s*\)")
    while s != prev:
        prev = s
        s = atom_re.sub(r"\1", s)
    return _strip_outer_parens(s)


def _split_top_level_op(expr: str, ops: Sequence[str]) -> Optional[Tuple[str, str, str]]:
    """Split `expr` on the first top-level operator from `ops` (ordered longest-first)."""
    s = _strip_outer_parens(expr)
    depth = 0
    in_str = False
    escaped = False
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            matched_op = None
            for op in ops:
                if s.startswith(op, i):
                    # Guard `<` / `>` against `<=` / `>=`, and `=` against `==` / `!=` / `<=` / `>=`
                    if op == "<" and i + 1 < n and s[i + 1] == "=":
                        continue
                    if op == ">" and i + 1 < n and s[i + 1] == "=":
                        continue
                    if op == "==" and ((i > 0 and s[i - 1] in "!<>==") or (i + 2 < n and s[i + 2] == "=")):
                        continue
                    matched_op = op
                    break
            if matched_op is not None:
                return (
                    _strip_outer_parens(s[:i]),
                    matched_op,
                    _strip_outer_parens(s[i + len(matched_op) :]),
                )
        i += 1
    return None


def _split_eq(cond: str) -> Optional[Tuple[str, str]]:
    parts = _split_top_level_op(cond, ("==",))
    if not parts:
        return None
    return parts[0], parts[2]


def _split_neq(cond: str) -> Optional[Tuple[str, str]]:
    parts = _split_top_level_op(cond, ("!=",))
    if not parts:
        return None
    return parts[0], parts[2]


def _split_cmp(cond: str) -> Optional[Tuple[str, str, str]]:
    return _split_top_level_op(cond, ("<=", ">=", "<", ">"))


def _build_local_var_exprs(prog: RootbitProgram) -> Dict[str, str]:
    """Map single-assignment local variable names (`let`/`var`) to their RHS expressions."""
    counts: Dict[str, int] = {}
    exprs: Dict[str, str] = {}
    for asn in prog.assigns:
        if "." in asn.target or "[" in asn.target:
            continue
        counts[asn.target] = counts.get(asn.target, 0) + 1
        if asn.kind in ("let", "var") and counts[asn.target] == 1:
            exprs[asn.target] = _strip_outer_parens(asn.expr)
        elif counts[asn.target] > 1:
            exprs.pop(asn.target, None)
    return exprs


def _expand_local_expr(expr: str, var_exprs: Dict[str, str], max_depth: int = 3) -> str:
    """Substitute local variable aliases into `expr` (bounded depth, safe against cycles)."""
    if not var_exprs:
        return _strip_outer_parens(expr)
    cur = _strip_outer_parens(expr)
    ident_re = re.compile(r"(?<!\.)\b([A-Za-z_][A-Za-z0-9_]*)\b(?!\s*(?:\.|\())")
    for _ in range(max_depth):
        changed = False

        def _sub(m: re.Match) -> str:
            nonlocal changed
            name = m.group(1)
            repl = var_exprs.get(name)
            if repl is not None and repl != name:
                changed = True
                return f"({repl})"
            return name

        nxt = ident_re.sub(_sub, cur)
        cur = nxt
        if not changed:
            break
    return _simplify_atomic_parens(cur)


def _has_eq_require(prog: RootbitProgram, lhs_pat: str, rhs_pat: str) -> bool:
    """Return True iff some `require` checks `lhs == rhs` (in either operand order)."""
    for req in prog.requires:
        pair = _split_eq(req.condition)
        if not pair:
            continue
        left, right = pair
        if (re.fullmatch(lhs_pat, left) and re.fullmatch(rhs_pat, right)) or (
            re.fullmatch(rhs_pat, left) and re.fullmatch(lhs_pat, right)
        ):
            return True
    return False


def _has_neq_require(prog: RootbitProgram, lhs_pat: str, rhs_pat: str) -> bool:
    """Return True iff some `require` checks `lhs != rhs` (in either operand order)."""
    for req in prog.requires:
        pair = _split_neq(req.condition)
        if not pair:
            continue
        left, right = pair
        if (re.fullmatch(lhs_pat, left) and re.fullmatch(rhs_pat, right)) or (
            re.fullmatch(rhs_pat, left) and re.fullmatch(lhs_pat, right)
        ):
            return True
    return False


def _all_statement_exprs(prog: RootbitProgram) -> List[str]:
    exprs: List[str] = []
    for req in prog.requires:
        exprs.append(req.condition)
    for asn in prog.assigns:
        exprs.append(asn.target)
        exprs.append(asn.expr)
    for inv in prog.invokes:
        exprs.extend(inv.accounts)
        exprs.extend(inv.payload)
    for _, cond in prog.if_conditions:
        exprs.append(cond)
    return exprs


def _account_is_read_value(prog: RootbitProgram, acct_name: str) -> bool:
    """Return True iff `acct_name.<field>` is read (excluding LHS-only assignment targets)."""
    pat = re.compile(rf"\b{re.escape(acct_name)}\.[A-Za-z_][A-Za-z0-9_]*\b")
    for req in prog.requires:
        if pat.search(req.condition):
            return True
    for asn in prog.assigns:
        if pat.search(asn.expr):
            return True
    for inv in prog.invokes:
        if any(pat.search(x) for x in inv.accounts) or any(pat.search(x) for x in inv.payload):
            return True
    for _, cond in prog.if_conditions:
        if pat.search(cond):
            return True
    return False


def _first_value_moving_invoke_line(prog: RootbitProgram) -> int:
    for inv in prog.invokes:
        if inv.kind in _VALUE_MOVING_OPS:
            return inv.line
    return prog.invokes[0].line if prog.invokes else prog.line


def _account_is_read(prog: RootbitProgram, acct_name: str) -> bool:
    pat = re.compile(rf"\b{re.escape(acct_name)}\.[A-Za-z_][A-Za-z0-9_]*\b")
    return any(pat.search(expr) for expr in _all_statement_exprs(prog))


def _mutated_accounts(prog: RootbitProgram) -> Set[str]:
    out: Set[str] = set()
    for asn in prog.assigns:
        if asn.is_account_mutation and asn.target_account:
            out.add(asn.target_account)
    return out


def _extract_invoke_acct_name(item: str) -> str:
    m = _PRIV_INNER_RE.match(item.strip())
    return m.group(1) if m else item.strip()


def _is_spl_transfer_opcode3(prog: RootbitProgram, callee_name: str, payload: Sequence[str]) -> bool:
    callees = prog.callee_map()
    callee = callees.get(callee_name)
    if callee is None or callee.address not in (SPL_TOKEN_PROGRAM_ID, SPL_TOKEN_2022_PROGRAM_ID):
        return False
    if not payload:
        return False
    first = re.sub(r"\s+", "", payload[0])
    return first == "u8(3)"


def _check_rb001_ownership_and_authority(
    prog: RootbitProgram, files: Dict[str, str]
) -> List[AuditFinding]:
    """RB-001: Missing `owned` on mutable data account or missing signer/authority binding."""
    findings: List[AuditFinding] = []
    accts = prog.account_map()
    signers = [a for a in accts.values() if a.is_signer]
    signer_names = {a.name for a in signers}
    mutated = _mutated_accounts(prog)
    inited_accounts = {
        inv.accounts[0]
        for inv in prog.invokes
        if inv.kind == "init" and inv.accounts and not inv.in_branch
    }
    branch_inited_accounts = {
        inv.accounts[0]
        for inv in prog.invokes
        if inv.kind == "init" and inv.accounts and inv.in_branch
    }

    # 1. Mutable non-token/non-clockvar/non-mint2022 account with structured fields missing `owned`
    for acct in prog.accounts:
        if not acct.is_mut or acct.is_owned:
            continue
        if acct.is_token or acct.is_token2022 or acct.is_mint2022 or acct.is_clockvar:
            continue
        if not acct.fields:
            continue
        # External account passed only with explicit owner check? Still warn unless owner is checked AND not directly mutated.
        owner_checked = _has_eq_require(prog, rf"{re.escape(acct.name)}\.owner", r".+")
        if owner_checked and acct.name not in mutated:
            continue
        severity = "critical" if acct.name in mutated else "high"
        findings.append(
            AuditFinding(
                id="",
                rule_id="RB-001",
                title=f"Missing `owned` modifier on mutable data account `{acct.name}` in `{prog.name}`",
                severity=severity,
                category="Access Control / Missing Ownership Check",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"Mutable account `{acct.name}` declares structured fields "
                    f"({', '.join(acct.fields.keys())}) without the `owned` program-ownership modifier."
                ),
                root_cause=(
                    "Without `owned`, Rootbit does not verify that `account.owner == program_id()` "
                    "on entry, allowing an attacker to supply a forged account owned by an arbitrary program."
                ),
                attack_scenario=(
                    f"An attacker creates a fake account with crafted bytes matching `{acct.name}`'s layout "
                    f"and passes it into `{prog.name}` to spoof state or manipulate downstream CPI calls."
                ),
                recommendation=(
                    f"Add `owned` to `account {acct.name} mut owned ...` (or, if `{acct.name}` belongs to an "
                    f"external program, explicitly verify `require {acct.name}.owner == <expected_program_id>`)."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale=(
                    "Enforce `owned` at the Rootbit account boundary and prove state integrity invariants in Lean 4."
                ),
                evidence=[EvidenceRef(acct.file, acct.line, _snippet(files, acct.file, acct.line))],
            )
        )

    # 2. Mutating / signing-with / closing an `owned` state account with an authority pubkey field
    #    without `state` being a signer or binding `require state.<auth> == <signer>.key`
    cpi_signed_accounts = {_extract_invoke_acct_name(s) for inv in prog.invokes for s in inv.signer_accounts}
    closed_accounts = {c.state_account for c in prog.closes}
    active_state_accounts = mutated | cpi_signed_accounts | closed_accounts

    for acct in accts.values():
        if not acct.is_owned or acct.name not in active_state_accounts:
            continue
        if acct.is_signer or acct.name in inited_accounts:
            continue
        auth_fields = [
            fname
            for fname, ftype in acct.fields.items()
            if fname.lower() in _AUTHORITY_FIELD_NAMES and _base_type(ftype) == "pubkey"
        ]
        if not auth_fields:
            continue

        bound = False
        if signer_names:
            sig_alt = "|".join(re.escape(s) for s in sorted(signer_names))
            for af in auth_fields:
                if _has_eq_require(
                    prog,
                    rf"{re.escape(acct.name)}\.{re.escape(af)}",
                    rf"(?:{sig_alt})\.key",
                ):
                    bound = True
                    break
        if not bound:
            af0 = auth_fields[0]
            detail = (
                f"declares no `signer` account"
                if not signer_names
                else f"never binds `{acct.name}.{af0}` to a declared `signer` key"
            )
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-001",
                    title=f"Missing authority binding on owned state account `{acct.name}` in `{prog.name}`",
                    severity="critical",
                    category="Access Control / Missing Authority Check",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Program `{prog.name}` mutates or acts as `{acct.name}` (which stores "
                        f"`{af0}:pubkey`) but {detail}."
                    ),
                    root_cause=(
                        "Declaring an `owned` account or an unrelated `signer` does not verify that the "
                        f"transaction signer matches `{acct.name}.{af0}`."
                    ),
                    attack_scenario=(
                        f"Any unprivileged caller can sign with their own keypair and invoke `{prog.name}` "
                        f"against a victim's `{acct.name}` account to mutate state or authorize PDA CPIs."
                    ),
                    recommendation=(
                        f"Declare a `signer` account (e.g. `account authority signer`) and enforce "
                        f"`require {acct.name}.{af0} == authority.key` before mutating `{acct.name}`."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "Patch the authority binding in Rootbit, then formally prove authorization "
                        "and non-vacuity in Lean 4."
                    ),
                    evidence=[EvidenceRef(acct.file, acct.line, _snippet(files, acct.file, acct.line))],
                )
            )

    # 3. Value-moving, debiting, or unauthenticated owned state mutation with ZERO signer accounts
    if not signers:
        owned_names = {name for name, a in accts.items() if a.is_owned}
        has_value_move = bool(prog.closes) or any(
            inv.kind in _VALUE_MOVING_OPS for inv in prog.invokes
        )

        # Track local aliases of `acct.field` (e.g. `let v = cell.value`) to catch `cell.value = v - amt`
        field_aliases: Dict[str, List[Tuple[str, int]]] = {}
        for asn in prog.assigns:
            if asn.kind in ("let", "var") and "." not in asn.target and "[" not in asn.target:
                rhs_clean = _strip_outer_parens(asn.expr)
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_]*", rhs_clean):
                    field_aliases.setdefault(rhs_clean, []).append((asn.target, asn.line))
                else:
                    for alist in field_aliases.values():
                        if any(alias == rhs_clean and aline <= asn.line for alias, aline in alist):
                            alist.append((asn.target, asn.line))

        debit_assigns = []
        for asn in prog.assigns:
            if not asn.is_account_mutation or asn.target_account not in owned_names:
                continue
            cands = [asn.target]
            for alias, aline in field_aliases.get(asn.target, []):
                if aline <= asn.line:
                    cands.append(alias)
            if any(re.search(rf"\b{re.escape(c)}\s*-", asn.expr) for c in cands):
                debit_assigns.append(asn)

        range_types = prog.range_map()
        unauth_mut_assigns = []
        for asn in prog.assigns:
            if not asn.is_account_mutation or asn.target_account not in owned_names:
                continue
            t_acct = accts.get(asn.target_account)
            if t_acct is None or t_acct.name in inited_accounts:
                continue
            field_name = asn.target.split(".", 1)[1].split("[", 1)[0]
            ftype = t_acct.fields.get(field_name, "")
            # Exempt pure range-typed config accounts (e.g. `config.fee = rate` where `fee:Bps`)
            if (
                t_acct.name == "config"
                and _base_type(ftype) in range_types
                and t_acct.name not in branch_inited_accounts
            ):
                continue
            # Exempt pure write-only output scratchpad buffers (`account out mut owned ...` never read)
            if (
                t_acct.name == "out"
                and not _account_is_read_value(prog, t_acct.name)
                and t_acct.name not in branch_inited_accounts
            ):
                continue
            unauth_mut_assigns.append(asn)

        if has_value_move or debit_assigns or unauth_mut_assigns:
            if debit_assigns:
                ev_line = debit_assigns[0].line
            elif prog.closes:
                ev_line = prog.closes[0].line
            elif has_value_move:
                ev_line = _first_value_moving_invoke_line(prog)
            else:
                ev_line = unauth_mut_assigns[0].line
            already_flagged = any(f.rule_id == "RB-001" for f in findings)
            if not already_flagged:
                is_critical = has_value_move or bool(debit_assigns) or any(
                    a.target_account in branch_inited_accounts for a in unauth_mut_assigns
                )
                title = (
                    f"State debit or value movement without any `signer` in `{prog.name}`"
                    if (has_value_move or debit_assigns)
                    else f"Unauthenticated owned state mutation without any `signer` in `{prog.name}`"
                )
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-001",
                        title=title,
                        severity="critical" if is_critical else "high",
                        category="Access Control / Missing Signer",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Program `{prog.name}` mutates/debits owned state or executes a value-moving "
                            f"CPI/close while declaring zero `signer` accounts."
                        ),
                        root_cause=(
                            "Rootbit only verifies transaction signatures for accounts explicitly marked `signer`."
                        ),
                        attack_scenario=(
                            f"Any anonymous caller can submit transactions invoking `{prog.name}` to modify "
                            f"state, debit balances, or trigger transfers without holding any authorized key."
                        ),
                        recommendation=(
                            "Add the `signer` flag to the authorizing account and bind it to the state account "
                            "with an explicit `require` check."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale="Prove that state-mutating transitions require a valid authorized signer.",
                        evidence=[EvidenceRef(prog.file, ev_line, _snippet(files, prog.file, ev_line))],
                    )
                )

    return findings


def _check_rb002_enums_and_discriminants(
    prog: RootbitProgram, files: Dict[str, str]
) -> List[AuditFinding]:
    """RB-002: Unchecked plain `enum` on stored account field or missing `kind`/`disc` guard."""
    findings: List[AuditFinding] = []
    enum_map = prog.enum_map()
    inited_accounts = {
        inv.accounts[0]
        for inv in prog.invokes
        if inv.kind == "init" and inv.accounts and not inv.in_branch
    }

    for acct in prog.accounts:
        if acct.is_token or acct.is_token2022 or acct.is_mint2022 or acct.is_clockvar:
            continue
        if acct.name in inited_accounts:
            continue

        flagged_fields: Set[str] = set()

        # 1. Unchecked plain `enum` used on a stored account field
        for fname, ftype in acct.fields.items():
            btype = _base_type(ftype)
            enum_decl = enum_map.get(btype)
            if enum_decl is None or enum_decl.checked:
                continue
            field_ref = rf"\b{re.escape(acct.name)}\.{re.escape(fname)}\b"
            has_guard = any(
                re.search(field_ref, req.condition)
                and re.search(r"(?:==|!=|<|<=)", req.condition)
                for req in prog.requires
            )
            if not has_guard:
                flagged_fields.add(fname)
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-002",
                        title=f"Unchecked plain `enum {enum_decl.name}` on stored field `{acct.name}.{fname}`",
                        severity="medium",
                        category="Account Validation / Discriminant Safety",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Stored account field `{acct.name}.{fname}` uses plain `enum {enum_decl.name}` "
                            f"without an explicit `require` discriminant check."
                        ),
                        root_cause=(
                            "Plain `enum` in Rootbit preserves the raw `u8` ABI and does NOT restrict stored "
                            "bytes to declared variants on entry or write."
                        ),
                        attack_scenario=(
                            f"Corrupted or unexpected tag bytes in `{acct.name}.{fname}` pass account loading "
                            f"unchecked and can bypass state-machine assumptions."
                        ),
                        recommendation=(
                            f"Upgrade `enum {enum_decl.name}` to `checked enum {enum_decl.name}` (Rootbit 2.4+) "
                            f"or add an explicit `require {acct.name}.{fname} == {enum_decl.name}.<Variant>` guard."
                        ),
                        fv_recommendation="patch_only",
                        fv_rationale="Enforce valid tag ranges directly via `checked enum` or explicit `require`.",
                        evidence=[
                            EvidenceRef(acct.file, acct.line, _snippet(files, acct.file, acct.line)),
                            EvidenceRef(
                                enum_decl.file,
                                enum_decl.line,
                                _snippet(files, enum_decl.file, enum_decl.line),
                            ),
                        ],
                    )
                )

        # 2. `owned` state account declaring `kind`/`disc` without `require <acct>.kind == ...`
        if not acct.is_owned:
            continue
        for fname in acct.fields:
            if fname.lower() not in _DISCRIMINANT_FIELD_NAMES or fname in flagged_fields:
                continue
            field_ref = rf"\b{re.escape(acct.name)}\.{re.escape(fname)}\b"
            has_disc_check = any(
                re.search(field_ref, req.condition)
                and re.search(r"(?<![!<>=])==(?!=)", req.condition)
                for req in prog.requires
            )
            if not has_disc_check:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-002",
                        title=f"Missing discriminant check on owned account `{acct.name}.{fname}` in `{prog.name}`",
                        severity="high",
                        category="Account Validation / Type Confusion",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Owned account `{acct.name}` declares discriminant field `{fname}` "
                            f"but `{prog.name}` never verifies `require {acct.name}.{fname} == <expected>`."
                        ),
                        root_cause=(
                            "Rootbit does not automatically insert Anchor-style 8-byte discriminators; "
                            "program-owned accounts rely on explicit `require <acct>.kind == ...` guards."
                        ),
                        attack_scenario=(
                            f"An attacker passes an uninitialized account (`{fname} == 0`) or a different "
                            f"program-owned account type with compatible byte length to cause account type confusion."
                        ),
                        recommendation=(
                            f"Add `require {acct.name}.{fname} == <EXPECTED_KIND>` before reading or mutating `{acct.name}`."
                        ),
                        fv_recommendation="patch_only",
                        fv_rationale="Account type discrimination must be enforced explicitly on entry via `require`.",
                        evidence=[EvidenceRef(acct.file, acct.line, _snippet(files, acct.file, acct.line))],
                    )
                )

    return findings


def _check_rb003_close_beneficiary(
    prog: RootbitProgram, files: Dict[str, str]
) -> List[AuditFinding]:
    """RB-003: Unchecked `close(state, recipient)` beneficiary."""
    findings: List[AuditFinding] = []
    accts = prog.account_map()
    signer_names = {name for name, a in accts.items() if a.is_signer}

    for cls in prog.closes:
        state_name = cls.state_account
        recip_name = cls.recipient_account
        recip_acct = accts.get(recip_name)

        # Safe if recipient itself is a declared signer
        if recip_acct is not None and recip_acct.is_signer:
            continue

        recip_key_pat = rf"{re.escape(recip_name)}\.key"
        state_field_pat = rf"{re.escape(state_name)}\.[A-Za-z_][A-Za-z0-9_]*"
        bound_to_state = _has_eq_require(prog, recip_key_pat, state_field_pat)

        bound_to_signer = False
        if signer_names:
            sig_alt = "|".join(re.escape(s) for s in sorted(signer_names))
            bound_to_signer = _has_eq_require(prog, recip_key_pat, rf"(?:{sig_alt})\.key")

        if not bound_to_state and not bound_to_signer:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-003",
                    title=f"Unchecked `close({state_name}, {recip_name})` lamport beneficiary in `{prog.name}`",
                    severity="critical",
                    category="Access Control / Unsafe Account Closure",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"`close({state_name}, {recip_name})` drains `{state_name}`'s lamports into "
                        f"`{recip_name}`, but `{recip_name}.key` is never bound to a `{state_name}.*` "
                        f"field or a declared `signer` key."
                    ),
                    root_cause=(
                        "Rootbit's `close(state, recipient)` checks only that `recipient` is writable and "
                        "distinct from `state` — application code must verify the intended beneficiary."
                    ),
                    attack_scenario=(
                        f"If transaction assembly or a delegated caller substitutes an arbitrary writable "
                        f"account for `{recip_name}`, all rent lamports from `{state_name}` are redirected "
                        f"to the attacker."
                    ),
                    recommendation=(
                        f"Bind `{recip_name}.key` before closing — e.g., "
                        f"`require {recip_name}.key == {state_name}.authority` (or require `{recip_name}` to be `signer`)."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "Constrain the closure recipient in Rootbit and prove lamport conservation and "
                        "beneficiary authorization in Lean 4."
                    ),
                    evidence=[EvidenceRef(cls.file, cls.line, _snippet(files, cls.file, cls.line))],
                )
            )

    return findings


def _check_rb004_pda_vault_mint_binding(
    prog: RootbitProgram, files: Dict[str, str]
) -> List[AuditFinding]:
    """RB-004: Missing PDA signer declaration, vault authority binding, or multi-token mint checks."""
    findings: List[AuditFinding] = []
    accts = prog.account_map()
    pda_map = prog.pda_map()
    token_accts = {a.name for a in prog.accounts if a.is_token or a.is_token2022}

    # 1. `sign(acct)` / `write_sign(acct)` in CPI for a non-signer account with no `pda` declaration
    flagged_missing_pda: Set[Tuple[str, int]] = set()
    for inv in prog.invokes:
        if inv.kind == "init":
            continue
        for raw_sname in inv.signer_accounts:
            sname = _extract_invoke_acct_name(raw_sname)
            acct = accts.get(sname)
            if acct is None:
                continue
            if not acct.is_signer and sname not in pda_map:
                key = (sname, inv.line)
                if key in flagged_missing_pda:
                    continue
                flagged_missing_pda.add(key)
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-004",
                        title=f"CPI signer `{sname}` is neither `signer` nor declared via `pda` in `{prog.name}`",
                        severity="high",
                        category="PDA Validation / CPI Authority",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{inv.kind}` uses `{sname}` as a CPI signer, but `{sname}` has neither the "
                            f"`signer` flag nor a `pda {sname} = [...]` canonical derivation."
                        ),
                        root_cause=(
                            "In Rootbit, CPI signing privilege (`sign(...)`) requires either a transaction "
                            "`signer` account or a canonical `pda` declaration that retains signer seeds."
                        ),
                        attack_scenario=(
                            f"Without a canonical `pda {sname} = [...]` declaration, `{sname}` lacks verified "
                            f"PDA derivation and signer seeds, exposing vault/authority confusion or CPI failure."
                        ),
                        recommendation=(
                            f"Declare `pda {sname} = [\"<seed_prefix>\", ...]` (or mark `{sname}` as `signer` "
                            f"if it is an external wallet)."
                        ),
                        fv_recommendation="patch_only",
                        fv_rationale="Canonical PDA derivation must be declared explicitly in Rootbit.",
                        evidence=[EvidenceRef(inv.file, inv.line, _snippet(files, inv.file, inv.line))],
                    )
                )

    # 2. Custody token account used with PDA without `require <custody>.authority == <pda>.key`
    #    Check both: (a) token accounts debited in a raw `invoke` signed by a PDA, and
    #    (b) token accounts bound to a PDA state field (`pda.<field> == tok.key`).
    checked_vault_pairs: Set[Tuple[str, str]] = set()

    def _verify_pda_vault_auth(pda_name: str, tok_name: str, ev_line: int) -> None:
        if tok_name not in token_accts or (pda_name, tok_name) in checked_vault_pairs:
            return
        checked_vault_pairs.add((pda_name, tok_name))
        if not _has_eq_require(
            prog,
            rf"{re.escape(tok_name)}\.authority",
            rf"{re.escape(pda_name)}\.key",
        ):
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-004",
                    title=f"Missing vault authority binding `require {tok_name}.authority == {pda_name}.key`",
                    severity="high",
                    category="PDA Validation / Vault Custody Binding",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Token vault `{tok_name}` is used with PDA `{pda_name}` in `{prog.name}`, "
                        f"but no `require {tok_name}.authority == {pda_name}.key` check enforces PDA custody."
                    ),
                    root_cause=(
                        "A token account passed as a protocol vault is not guaranteed to be owned/controlled "
                        "by the program's PDA unless its `.authority` field is explicitly checked against `<pda>.key`."
                    ),
                    attack_scenario=(
                        f"An attacker substitutes a token account `{tok_name}` controlled by their own wallet "
                        f"as the deposit destination or custody vault, allowing them to drain deposited funds."
                    ),
                    recommendation=f"Add `require {tok_name}.authority == {pda_name}.key` before executing CPIs.",
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "Add the custody authority guard in Rootbit and prove conservation + vault authority invariants."
                    ),
                    evidence=[EvidenceRef(prog.file, ev_line, _snippet(files, prog.file, ev_line))],
                )
            )

    for inv in prog.invokes:
        if inv.kind == "invoke" and _is_spl_transfer_opcode3(prog, inv.callee, inv.payload):
            if len(inv.accounts) >= 2:
                src_tok = _extract_invoke_acct_name(inv.accounts[0])
                for raw_sname in inv.signer_accounts:
                    sname = _extract_invoke_acct_name(raw_sname)
                    if sname in pda_map:
                        _verify_pda_vault_auth(sname, src_tok, inv.line)
        elif inv.kind in ("transfer_checked", "transfer_fee_checked") and len(inv.accounts) >= 4:
            src_tok = _extract_invoke_acct_name(inv.accounts[0])
            for raw_sname in inv.signer_accounts:
                sname = _extract_invoke_acct_name(raw_sname)
                if sname in pda_map:
                    _verify_pda_vault_auth(sname, src_tok, inv.line)

    for pda_name in pda_map:
        for req in prog.requires:
            pair = _split_eq(req.condition)
            if not pair:
                continue
            left, right = pair
            for a_side, b_side in ((left, right), (right, left)):
                if re.fullmatch(rf"{re.escape(pda_name)}\.[A-Za-z_][A-Za-z0-9_]*", a_side):
                    km = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)\.key", b_side)
                    if km and km.group(1) in token_accts:
                        # Exclude recipient/user external token account unless it's not a user-owned external account
                        tok_name = km.group(1)
                        # Only require PDA authority if `tok_name` is NOT explicitly bound to another signer's authority
                        other_signers = {a.name for a in prog.accounts if a.is_signer and a.name != pda_name}
                        is_user_owned = bool(other_signers) and _has_eq_require(
                            prog,
                            rf"{re.escape(tok_name)}\.authority",
                            rf"(?:{'|'.join(re.escape(s) for s in sorted(other_signers))})\.key",
                        )
                        # In escrow.root: `require external.key == state.recipient` is the user's payout destination!
                        # Only flag if the field name isn't `recipient`/`user`/`external`, OR if `tok_name` is also a PDA-signed source.
                        field_name = a_side.split(".", 1)[1].lower()
                        if not is_user_owned and field_name not in ("external", "user", "beneficiary"):
                            # In escrow.root, `state.recipient` is the user payout account (`external`), NOT a PDA vault!
                            # Distinguish by checking whether `tok_name` is signed by `pda_name` or has no user signer authority.
                            if field_name == "recipient" and not any(
                                pda_name in inv.signer_accounts
                                and inv.accounts
                                and _extract_invoke_acct_name(inv.accounts[0]) == tok_name
                                for inv in prog.invokes
                            ):
                                continue
                            _verify_pda_vault_auth(pda_name, tok_name, req.line)

    # 3. Multi-token program transferring between token accounts without cross-pair mint inequality checks
    transfer_pairs: List[Tuple[str, str, int, Optional[str]]] = []
    for inv in prog.invokes:
        if inv.kind == "invoke" and _is_spl_transfer_opcode3(prog, inv.callee, inv.payload):
            if len(inv.accounts) >= 2:
                src = _extract_invoke_acct_name(inv.accounts[0])
                dst = _extract_invoke_acct_name(inv.accounts[1])
                if src in token_accts and dst in token_accts:
                    transfer_pairs.append((src, dst, inv.line, None))
        elif inv.kind in ("transfer_checked", "transfer_fee_checked") and len(inv.accounts) >= 4:
            src, mint, dst = inv.accounts[0], inv.accounts[1], inv.accounts[2]
            if src in token_accts and dst in token_accts:
                transfer_pairs.append((src, dst, inv.line, mint))

    # Detect two distinct token pairs (e.g. swap/stake/repay/fill/liquidate with >= 4 distinct token accounts)
    distinct_pairs: List[Tuple[str, str, int, Optional[str]]] = []
    seen_sets: List[Set[str]] = []
    for src, dst, ln, mint in transfer_pairs:
        s = {src, dst}
        if not any(s == prev for prev in seen_sets):
            seen_sets.append(s)
            distinct_pairs.append((src, dst, ln, mint))

    if len(distinct_pairs) >= 2:
        # Build equivalence classes of mint expressions equated by `require X.mint == Y.mint` / `.key`
        mint_adj: Dict[str, Set[str]] = {}
        for req in prog.requires:
            pair = _split_eq(req.condition)
            if not pair:
                continue
            l_ex, r_ex = pair
            if (l_ex.endswith(".mint") or l_ex.endswith(".key")) and (
                r_ex.endswith(".mint") or r_ex.endswith(".key")
            ):
                mint_adj.setdefault(l_ex, set()).add(r_ex)
                mint_adj.setdefault(r_ex, set()).add(l_ex)

        def _expand_mint_equiv(seeds: Sequence[str]) -> Set[str]:
            visited: Set[str] = set(seeds)
            stack = list(seeds)
            while stack:
                cur = stack.pop()
                for nxt in mint_adj.get(cur, ()):
                    if nxt not in visited:
                        visited.add(nxt)
                        stack.append(nxt)
            return visited

        flagged_pair_sigs: Set[Tuple[frozenset, frozenset]] = set()
        for i_leg in range(len(distinct_pairs)):
            p0_src, p0_dst, p0_line, p0_mint = distinct_pairs[i_leg]
            for j_leg in range(i_leg + 1, len(distinct_pairs)):
                p1_src, p1_dst, p1_line, p1_mint = distinct_pairs[j_leg]
                if not {p0_src, p0_dst}.isdisjoint({p1_src, p1_dst}):
                    continue
                leg0_seeds = [f"{p0_src}.mint", f"{p0_dst}.mint"] + (
                    [f"{p0_mint}.key"] if p0_mint else []
                )
                leg1_seeds = [f"{p1_src}.mint", f"{p1_dst}.mint"] + (
                    [f"{p1_mint}.key"] if p1_mint else []
                )
                leg0_all = _expand_mint_equiv(leg0_seeds)
                leg1_all = _expand_mint_equiv(leg1_seeds)
                leg0_pat = "|".join(re.escape(m) for m in sorted(leg0_all))
                leg1_pat = "|".join(re.escape(m) for m in sorted(leg1_all))
                has_cross_neq = _has_neq_require(
                    prog,
                    rf"(?:{leg0_pat})",
                    rf"(?:{leg1_pat})",
                )
                if not has_cross_neq:
                    sig_a, sig_b = frozenset(leg0_all), frozenset(leg1_all)
                    pair_sig = (sig_a, sig_b) if sorted(sig_a) <= sorted(sig_b) else (sig_b, sig_a)
                    if pair_sig in flagged_pair_sigs:
                        continue
                    flagged_pair_sigs.add(pair_sig)
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="RB-004",
                            title=f"Multi-token transfers in `{prog.name}` lack cross-pair mint inequality check",
                            severity="high",
                            category="Token Validation / Mint Confusion",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"`{prog.name}` transfers across two token pairs (`{p0_src}` -> `{p0_dst}` and "
                                f"`{p1_src}` -> `{p1_dst}`) without enforcing `mint_a != mint_b`."
                            ),
                            root_cause=(
                                "Without asserting that the inbound and outbound token mints are distinct, a caller "
                                "can supply identical-mint token accounts for both legs of a swap or settlement."
                            ),
                            attack_scenario=(
                                "An attacker passes two accounts of a worthless or same-mint token for both legs "
                                "to exploit exchange-rate or fee formulas."
                            ),
                            recommendation=(
                                f"Add `require {p0_dst}.mint != {p1_src}.mint` (or compare the respective mint keys) "
                                f"before executing token CPIs."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale="Enforce distinct mints and verify dual-pair conservation invariants.",
                            evidence=[
                                EvidenceRef(prog.file, p0_line, _snippet(files, prog.file, p0_line)),
                                EvidenceRef(prog.file, p1_line, _snippet(files, prog.file, p1_line)),
                            ],
                        )
                    )

    return findings


def _check_rb005_token2022_and_raw_spl(
    prog: RootbitProgram, files: Dict[str, str]
) -> List[AuditFinding]:
    """RB-005: Token-2022 operations without `has_extension(...)` guard or raw SPL `invoke` without mint check."""
    findings: List[AuditFinding] = []
    accts = prog.account_map()
    callees = prog.callee_map()
    token_accts = {a.name for a in prog.accounts if a.is_token or a.is_token2022}

    has_t22_acct = any(a.is_token2022 or a.is_mint2022 for a in prog.accounts)
    t22_invokes = [
        inv
        for inv in prog.invokes
        if inv.kind in ("transfer_checked", "transfer_fee_checked", "mint_to_checked", "burn_checked")
        and (
            (callees.get(inv.callee) is not None and callees[inv.callee].address == SPL_TOKEN_2022_PROGRAM_ID)
            or any(
                (accts.get(_extract_invoke_acct_name(a)) is not None)
                and (accts[_extract_invoke_acct_name(a)].is_token2022 or accts[_extract_invoke_acct_name(a)].is_mint2022)
                for a in inv.accounts
            )
        )
    ] + [
        inv
        for inv in prog.invokes
        if inv.kind == "invoke"
        and callees.get(inv.callee) is not None
        and callees[inv.callee].address == SPL_TOKEN_2022_PROGRAM_ID
    ]

    # 1. Token-2022 operation without any `has_extension(...)` guard
    if has_t22_acct and t22_invokes:
        has_ext_guard = any(
            re.search(r"\bhas_extension\s*\(", req.condition) for req in prog.requires
        )
        if not has_ext_guard:
            first_inv = t22_invokes[0]
            is_transfer = first_inv.kind in ("transfer_checked", "transfer_fee_checked", "invoke")
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-005",
                    title=f"Token-2022 `{first_inv.kind}` without `has_extension(...)` guard in `{prog.name}`",
                    severity="high" if is_transfer else "medium",
                    category="Token-2022 Extension Safety",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"`{prog.name}` performs Token-2022 `{first_inv.kind}` without checking "
                        f"`has_extension(...)` for transfer fees, transfer hooks, CPI guard, or permanent delegates."
                    ),
                    root_cause=(
                        "Rootbit's Token-2022 operations verify base token layout and account type, but do NOT "
                        "automatically reject fee-bearing mints, transfer hooks, or dangerous TLV extensions."
                    ),
                    attack_scenario=(
                        "A Token-2022 mint with `TransferFeeConfig`, `TransferHook`, or `PermanentDelegate` "
                        "causes silent net-amount accounting mismatches (fee-on-transfer), unexpected CPI "
                        "callbacks, or unilateral vault drainage."
                    ),
                    recommendation=(
                        "Explicitly validate expected/disallowed extensions with `require has_extension(mint, ...) == 0` "
                        "(or `== 1` with `transfer_fee_checked` and `extension_u64`/`extension_u8` checks)."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Token-2022 TLV extension guards must be enforced at the Rootbit runtime boundary.",
                    evidence=[
                        EvidenceRef(
                            first_inv.file, first_inv.line, _snippet(files, first_inv.file, first_inv.line)
                        )
                    ],
                )
            )

    # 2. Raw `invoke(spl, [write(src), write(dst), ...], [u8(3), ...])` without mint validation
    for inv in prog.invokes:
        if inv.kind != "invoke" or not _is_spl_transfer_opcode3(prog, inv.callee, inv.payload):
            continue
        if len(inv.accounts) < 2:
            continue
        src = _extract_invoke_acct_name(inv.accounts[0])
        dst = _extract_invoke_acct_name(inv.accounts[1])
        if src not in token_accts or dst not in token_accts:
            continue

        # Accept direct `src.mint == dst.mint` OR both bound to the same mint expression
        direct_eq = _has_eq_require(prog, rf"{re.escape(src)}\.mint", rf"{re.escape(dst)}\.mint")
        indirect_eq = False
        if not direct_eq:
            src_mints: Set[str] = set()
            dst_mints: Set[str] = set()
            for req in prog.requires:
                pair = _split_eq(req.condition)
                if not pair:
                    continue
                l_expr, r_expr = pair
                if l_expr == f"{src}.mint":
                    src_mints.add(r_expr)
                elif r_expr == f"{src}.mint":
                    src_mints.add(l_expr)
                if l_expr == f"{dst}.mint":
                    dst_mints.add(r_expr)
                elif r_expr == f"{dst}.mint":
                    dst_mints.add(l_expr)
            indirect_eq = bool(src_mints & dst_mints)

        if not direct_eq and not indirect_eq:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-005",
                    title=f"Raw SPL transfer `invoke` (`{src}` -> `{dst}`) missing mint equality check",
                    severity="high",
                    category="Token Validation / Raw SPL CPI",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"`invoke({inv.callee}, ...)` executes raw SPL Transfer (`u8(3)`) from `{src}` to "
                        f"`{dst}` without `require {src}.mint == {dst}.mint` (or `transfer_checked`)."
                    ),
                    root_cause=(
                        "Unlike `transfer_checked`, raw SPL `invoke(..., [u8(3), ...])` does not emit "
                        "automatic mint-equality or decimal validation guards in Rootbit."
                    ),
                    attack_scenario=(
                        f"An attacker supplies a forged or mismatched-mint token account for `{src}` or `{dst}`, "
                        f"bypassing expected token-mint invariants."
                    ),
                    recommendation=(
                        f"Add `require {src}.mint == {dst}.mint` (or migrate to `transfer_checked(...)` "
                        f"with an explicit mint account and decimals)."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Enforce mint equality at the Rootbit guard layer before CPI execution.",
                    evidence=[EvidenceRef(inv.file, inv.line, _snippet(files, inv.file, inv.line))],
                )
            )

    return findings


def _is_clk_minus_upd(side: str, clk_re: str, upd_re: str) -> bool:
    sub = _split_top_level_op(side, ("-",))
    return bool(sub and re.search(clk_re, sub[0]) and re.search(upd_re, sub[2]))


def _has_valid_staleness_upper_bound(cond: str, clk_re: str, upd_re: str) -> bool:
    """Return True iff `cond` imposes an UPPER bound on elapsed age (`clk - upd <= max_age`).

    Explicitly rejects lower-bound-only checks like `time.unix_timestamp - feed.updated >= 0`
    or future-timestamp checks like `feed.updated <= time.unix_timestamp`.
    """
    parts = _split_cmp(cond)
    if not parts:
        return False
    lhs = _simplify_atomic_parens(parts[0])
    op = parts[1]
    rhs = _simplify_atomic_parens(parts[2])

    # Form A: clk - upd <= max_age  /  clk - upd < max_age
    if op in ("<=", "<") and _is_clk_minus_upd(lhs, clk_re, upd_re):
        return True
    # Form B: max_age >= clk - upd  /  max_age > clk - upd
    if op in (">=", ">") and _is_clk_minus_upd(rhs, clk_re, upd_re):
        return True
    # Form C: upd + max_age >= clk  /  upd + max_age > clk
    if (
        op in (">=", ">")
        and re.search(upd_re, lhs)
        and "+" in lhs
        and not re.search(clk_re, lhs)
        and re.search(clk_re, rhs)
        and not re.search(upd_re, rhs)
    ):
        return True
    # Form D: clk <= upd + max_age  /  clk < upd + max_age
    if (
        op in ("<=", "<")
        and re.search(clk_re, lhs)
        and not re.search(upd_re, lhs)
        and re.search(upd_re, rhs)
        and "+" in rhs
        and not re.search(clk_re, rhs)
    ):
        return True
    # Form E: clk - max_age <= upd  /  clk - max_age < upd
    if (
        op in ("<=", "<")
        and re.search(clk_re, lhs)
        and "-" in lhs
        and not re.search(upd_re, lhs)
        and re.search(upd_re, rhs)
        and not re.search(clk_re, rhs)
    ):
        return True
    # Form F: upd >= clk - max_age  /  upd > clk - max_age
    if (
        op in (">=", ">")
        and re.search(upd_re, lhs)
        and not re.search(clk_re, lhs)
        and re.search(clk_re, rhs)
        and "-" in rhs
        and not re.search(upd_re, rhs)
    ):
        return True
    return False


def _check_rb006_oracle_and_clockvar(
    prog: RootbitProgram, files: Dict[str, str]
) -> List[AuditFinding]:
    """RB-006: Oracle feed & `clockvar` validation (owner, staleness, positive price, confidence)."""
    findings: List[AuditFinding] = []
    clockvars = [a.name for a in prog.accounts if a.is_clockvar]
    var_exprs = _build_local_var_exprs(prog)
    expanded_reqs = [
        _expand_local_expr(req.condition, var_exprs) for req in prog.requires
    ]

    for acct in prog.accounts:
        if acct.is_token or acct.is_token2022 or acct.is_mint2022 or acct.is_clockvar:
            continue
        lower_fields = {k.lower(): k for k in acct.fields}
        price_fields = [lower_fields[f] for f in _ORACLE_PRICE_FIELDS if f in lower_fields]
        if not price_fields:
            continue
        # Do NOT flag owned non-oracle accounts (e.g. orderbook levels `price:u64 lots:u64`)
        # unless the account is non-owned, has oracle-specific fields/name, or pairs with `clockvar`.
        has_oracle_specific_field = any(f in lower_fields for f in _ORACLE_SPECIFIC_FIELDS)
        has_oracle_name = any(h in acct.name.lower() for h in _ORACLE_ACCT_NAME_HINTS)
        if acct.is_owned and not (has_oracle_specific_field or has_oracle_name or clockvars):
            continue
        # Only inspect oracle accounts that are actually read in program statements!
        if not _account_is_read(prog, acct.name):
            continue

        price_field = price_fields[0]
        updated_fields = [lower_fields[f] for f in _ORACLE_UPDATED_FIELDS if f in lower_fields]
        conf_fields = [lower_fields[f] for f in _ORACLE_CONF_FIELDS if f in lower_fields]

        missing: List[str] = []

        # 1. Owner check (unless account is already `owned`)
        if not acct.is_owned:
            owner_ref = rf"{re.escape(acct.name)}\.owner"
            has_owner_check = False
            for cond in expanded_reqs:
                pair = _split_eq(cond)
                if pair and (
                    re.fullmatch(owner_ref, _simplify_atomic_parens(pair[0]))
                    or re.fullmatch(owner_ref, _simplify_atomic_parens(pair[1]))
                ):
                    has_owner_check = True
                    break
            if not has_owner_check:
                missing.append(f"owner check (`require <expected_provider> == {acct.name}.owner`)")

        # 2. Positive price check (`feed.price > 0`, `0 < feed.price`, `feed.price >= <pos>`, incl. local aliases)
        has_pos_price = False
        for cond in expanded_reqs:
            parts = _split_cmp(cond)
            if not parts:
                continue
            lhs, op, rhs = _simplify_atomic_parens(parts[0]), parts[1], _simplify_atomic_parens(parts[2])
            for pf_name in price_fields:
                pf_ref = f"{acct.name}.{pf_name}"
                if lhs == pf_ref and (
                    (op == ">" and re.fullmatch(r"\d+", rhs))
                    or (op == ">=" and re.fullmatch(r"[1-9]\d*", rhs))
                ):
                    has_pos_price = True
                    break
                if rhs == pf_ref and (
                    (op == "<" and re.fullmatch(r"\d+", lhs))
                    or (op == "<=" and re.fullmatch(r"[1-9]\d*", lhs))
                ):
                    has_pos_price = True
                    break
            if has_pos_price:
                break
        if not has_pos_price:
            missing.append(f"positive price check (`require {acct.name}.{price_field} > 0`)")

        # 3. Staleness check against `clockvar` (`time.unix_timestamp` or `time.slot`)
        if updated_fields or clockvars:
            has_staleness = False
            if clockvars and updated_fields:
                clk_alt = "|".join(re.escape(c) for c in clockvars)
                upd_alt = "|".join(re.escape(u) for u in updated_fields)
                upd_ref = rf"\b{re.escape(acct.name)}\.(?:{upd_alt})\b"
                clk_ref = rf"\b(?:{clk_alt})\.(?:unix_timestamp|slot)\b"
                for cond in expanded_reqs:
                    if re.search(clk_ref, cond) and re.search(upd_ref, cond):
                        if _has_valid_staleness_upper_bound(cond, clk_ref, upd_ref):
                            has_staleness = True
                            break
            if not has_staleness:
                clk_hint = f"{clockvars[0]}.unix_timestamp" if clockvars else "time.unix_timestamp"
                upd_hint = f"{acct.name}.{updated_fields[0]}" if updated_fields else f"{acct.name}.updated"
                missing.append(f"staleness check (`require {clk_hint} - {upd_hint} <= <max_age>`)")

        # 4. Confidence interval check (if oracle exposes a confidence field)
        if conf_fields:
            conf_alt = "|".join(re.escape(c) for c in conf_fields)
            cf = rf"\b{re.escape(acct.name)}\.(?:{conf_alt})\b"
            has_conf_check = any(
                re.search(cf, cond) and re.search(r"(?:<=|<|==)", cond)
                for cond in expanded_reqs
            )
            if not has_conf_check:
                missing.append(
                    f"confidence bound (`require {acct.name}.{conf_fields[0]} * 100 <= {acct.name}.{price_field}`)"
                )

        if missing:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-006",
                    title=f"Incomplete oracle validation on `{acct.name}` in `{prog.name}` ({len(missing)} missing check(s))",
                    severity="high",
                    category="Oracle Security / Price & Freshness Validation",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Oracle account `{acct.name}` is read in `{prog.name}` without: "
                        + "; ".join(missing)
                        + "."
                    ),
                    root_cause=(
                        "External oracle accounts in Rootbit are raw untyped byte buffers unless the program "
                        "explicitly validates owner, price positivity, freshness against `clockvar`, and confidence width."
                    ),
                    attack_scenario=(
                        "An attacker supplies a spoofed oracle account, a stale/halted price feed, a zero price, "
                        "or an abnormally wide confidence interval to trigger mispriced liquidations or swaps."
                    ),
                    recommendation=(
                        f"Enforce all missing guards on `{acct.name}` before consuming `{acct.name}.{price_field}`: "
                        + "; ".join(missing)
                        + "."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "Add the missing oracle freshness/owner/bound guards and verify price-band arithmetic in Lean 4."
                    ),
                    evidence=[EvidenceRef(acct.file, acct.line, _snippet(files, acct.file, acct.line))],
                )
            )

    return findings


def _split_top_level_add_sub(expr: str) -> List[Tuple[str, str]]:
    """Split `expr` into top-level `(sign, term)` pairs where `sign` is `+` or `-`."""
    s = _strip_outer_parens(expr)
    terms: List[Tuple[str, str]] = []
    cur: List[str] = []
    sign = "+"
    depth = 0
    for ch in s:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif depth == 0 and ch in "+-":
            part = "".join(cur).strip()
            if part:
                terms.append((sign, part))
            sign = ch
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        terms.append((sign, tail))
    return terms


def _split_top_level_mul_div(expr: str) -> List[Tuple[str, str]]:
    """Split `expr` into top-level `(op, factor)` pairs where `op` is `*`, `/`, or `%`."""
    s = _strip_outer_parens(expr)
    factors: List[Tuple[str, str]] = []
    cur: List[str] = []
    op = "*"
    depth = 0
    for ch in s:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif depth == 0 and ch in "*/%":
            part = "".join(cur).strip()
            if part:
                factors.append((op, part))
            op = ch
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        factors.append((op, tail))
    return factors


def _is_ceiling_div_term(term: str) -> bool:
    """Return True iff `term` is a manual ceiling division `(num + D - 1) / D` or `(num + d - 1) / d`."""
    factors = _split_top_level_mul_div(term)
    if len(factors) < 2:
        return False
    # Look for a `/` whose preceding factor is `(...)` containing `+ (D - 1)` or `+ d - 1`
    div_indices = [i for i, (op, _) in enumerate(factors) if op == "/"]
    if not div_indices:
        return False
    for idx in div_indices:
        num_raw = factors[idx - 1][1]
        den_raw = _strip_outer_parens(factors[idx][1])
        num_inner = _strip_outer_parens(num_raw)
        add_terms = _split_top_level_add_sub(num_inner)
        if len(add_terms) < 2:
            return False
        if re.fullmatch(r"\d+", den_raw):
            d_val = int(den_raw)
            if d_val < 2:
                return False
            target = str(d_val - 1)
            if not any(sg == "+" and _strip_outer_parens(t) == target for sg, t in add_terms):
                return False
        else:
            has_pos_den = any(sg == "+" and _strip_outer_parens(t) == den_raw for sg, t in add_terms)
            has_neg_one = any(sg == "-" and _strip_outer_parens(t) == "1" for sg, t in add_terms)
            has_grouped = any(
                sg == "+" and re.fullmatch(rf"{re.escape(den_raw)}\s*-\s*1", _strip_outer_parens(t))
                for sg, t in add_terms
            )
            if not ((has_pos_den and has_neg_one) or has_grouped):
                return False
    return True


def _all_divs_are_ceiling(expr: str) -> bool:
    """Return True iff `expr` uses `/` exclusively via manual ceiling division and no floor `muldiv`."""
    if re.search(r"\b(?:muldiv|muldiv_strict)\s*\(", expr):
        return False
    terms = _split_top_level_add_sub(expr)
    div_terms = [t for _, t in terms if "/" in t]
    if not div_terms:
        return False
    return all(_is_ceiling_div_term(t) for t in div_terms)


def _match_const_plus_var(expr: str) -> Optional[Tuple[int, str]]:
    """Match `C + v` or `v + C` where `C` is a non-negative integer literal and `v` is an identifier."""
    terms = _split_top_level_add_sub(expr)
    if len(terms) != 2 or terms[0][0] != "+" or terms[1][0] != "+":
        return None
    t0, t1 = _strip_outer_parens(terms[0][1]), _strip_outer_parens(terms[1][1])
    if re.fullmatch(r"\d+", t0) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t1):
        return int(t0), t1
    if re.fullmatch(r"\d+", t1) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t0):
        return int(t1), t0
    return None


def _match_var_mul_const(expr: str) -> Optional[Tuple[str, int, int]]:
    """Match `v * F`, `F * v`, or `v * F - K` returning `(v, F, K)`."""
    terms = _split_top_level_add_sub(expr)
    sub_k = 0
    if len(terms) == 2 and terms[0][0] == "+" and terms[1][0] == "-" and re.fullmatch(r"\d+", terms[1][1]):
        sub_k = int(terms[1][1])
        core = terms[0][1]
    elif len(terms) == 1 and terms[0][0] == "+":
        core = terms[0][1]
    else:
        return None
    factors = _split_top_level_mul_div(core)
    if len(factors) == 2 and factors[0][0] == "*" and factors[1][0] == "*":
        f0, f1 = _strip_outer_parens(factors[0][1]), _strip_outer_parens(factors[1][1])
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", f0) and re.fullmatch(r"\d+", f1):
            return f0, int(f1), sub_k
        if re.fullmatch(r"\d+", f0) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", f1):
            return f1, int(f0), sub_k
    return None


def _eval_expr_lb(
    expr: str,
    lb: Dict[str, int],
    var_defs: Dict[str, str],
    depth: int = 0,
) -> int:
    """Compute a sound non-negative lower bound for an unsigned Rootbit arithmetic expression."""
    if depth > 6:
        return 0
    s = _strip_outer_parens(expr)
    if not s:
        return 0
    if re.fullmatch(r"\d+", s):
        return int(s)
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", s):
        return lb.get(s, 0)

    # Top-level `+` / `-`
    terms = _split_top_level_add_sub(s)
    if len(terms) > 1:
        if all(sg == "+" for sg, _ in terms):
            return sum(_eval_expr_lb(t, lb, var_defs, depth + 1) for _, t in terms)
        if len(terms) == 2 and terms[0][0] == "+" and terms[1][0] == "-":
            t0 = _strip_outer_parens(terms[0][1])
            t1 = _strip_outer_parens(terms[1][1])
            # Pattern `x - x / K` for constant K >= 2 => x * (K - 1) // K
            m_div = re.fullmatch(rf"{re.escape(t0)}\s*/\s*(\d+)", t1)
            if m_div:
                k_val = int(m_div.group(1))
                if k_val >= 2:
                    x_lb = _eval_expr_lb(t0, lb, var_defs, depth + 1)
                    return (x_lb * (k_val - 1)) // k_val
            if re.fullmatch(r"\d+", t1):
                return max(0, _eval_expr_lb(t0, lb, var_defs, depth + 1) - int(t1))
        return 0

    # `muldiv` / `muldiv_strict` / `muldiv_up`
    m_call = re.fullmatch(r"(muldiv|muldiv_strict|muldiv_up)\s*\((.*)\)", s)
    if m_call:
        fn_name = m_call.group(1)
        # Split top-level commas
        args: List[str] = []
        cur: List[str] = []
        d_p = 0
        for ch in m_call.group(2):
            if ch in "([{":
                d_p += 1
                cur.append(ch)
            elif ch in ")]}":
                d_p = max(0, d_p - 1)
                cur.append(ch)
            elif ch == "," and d_p == 0:
                args.append("".join(cur).strip())
                cur = []
            else:
                cur.append(ch)
        if cur:
            args.append("".join(cur).strip())
        if len(args) == 3:
            a_ex, b_ex, d_ex = args
            a_lb = _eval_expr_lb(a_ex, lb, var_defs, depth + 1)
            b_lb = _eval_expr_lb(b_ex, lb, var_defs, depth + 1)
            if fn_name == "muldiv_up":
                return 1 if (a_lb > 0 and b_lb > 0) else 0
            d_clean = _strip_outer_parens(d_ex)
            if re.fullmatch(r"\d+", d_clean):
                d_val = int(d_clean)
                return (a_lb * b_lb) // d_val if d_val > 0 else 0
            # Monotonic increasing `muldiv_strict(v, F, C + v)` -> plug v = lb[v]
            den_expr = var_defs.get(d_clean, d_clean)
            cpv = _match_const_plus_var(den_expr)
            if cpv is not None:
                c_val, v_name = cpv
                a_c, b_c = _strip_outer_parens(a_ex), _strip_outer_parens(b_ex)
                v_lb = lb.get(v_name, 0)
                if a_c == v_name and re.fullmatch(r"\d+", b_c) and (c_val + v_lb) > 0:
                    return (v_lb * int(b_c)) // (c_val + v_lb)
                if b_c == v_name and re.fullmatch(r"\d+", a_c) and (c_val + v_lb) > 0:
                    return (v_lb * int(a_c)) // (c_val + v_lb)
        return 0

    # Top-level `*` / `/` / `%`
    factors = _split_top_level_mul_div(s)
    if len(factors) > 1:
        if all(op == "*" for op, _ in factors):
            prod = 1
            for _, f in factors:
                prod *= _eval_expr_lb(f, lb, var_defs, depth + 1)
                if prod == 0:
                    return 0
            return prod
        # Evaluate left-to-right for `*` and `/`
        acc = _eval_expr_lb(factors[0][1], lb, var_defs, depth + 1)
        prev_expr = factors[0][1]
        for op, f in factors[1:]:
            if op == "*":
                acc *= _eval_expr_lb(f, lb, var_defs, depth + 1)
                prev_expr = f"{prev_expr} * {f}"
            elif op == "/":
                f_clean = _strip_outer_parens(f)
                if re.fullmatch(r"\d+", f_clean):
                    d_val = int(f_clean)
                    acc = acc // d_val if d_val > 0 else 0
                else:
                    # Monotonic increasing `(v * F - K) / (C + v)` where `prev_expr` may reference a local var
                    den_expr = var_defs.get(f_clean, f_clean)
                    cpv = _match_const_plus_var(den_expr)
                    num_resolved = _strip_outer_parens(prev_expr)
                    # Expand simple `high - 1` where `high = base * 1073000000`
                    vmc = _match_var_mul_const(num_resolved)
                    if vmc is None:
                        t_num = _split_top_level_add_sub(num_resolved)
                        if (
                            len(t_num) == 2
                            and t_num[0][0] == "+"
                            and t_num[1][0] == "-"
                            and re.fullmatch(r"\d+", t_num[1][1])
                            and t_num[0][1] in var_defs
                        ):
                            base_vmc = _match_var_mul_const(var_defs[t_num[0][1]])
                            if base_vmc is not None:
                                vmc = (base_vmc[0], base_vmc[1], base_vmc[2] + int(t_num[1][1]))
                        elif num_resolved in var_defs:
                            vmc = _match_var_mul_const(var_defs[num_resolved])
                    if cpv is not None and vmc is not None and cpv[1] == vmc[0]:
                        c_val, v_name = cpv
                        _, f_val, sub_k = vmc
                        v_lb = lb.get(v_name, 0)
                        if (c_val + v_lb) > 0:
                            acc = max(0, (v_lb * f_val - sub_k) // (c_val + v_lb))
                        else:
                            acc = 0
                    else:
                        acc = 0
                prev_expr = f"({prev_expr}) / {f}"
            else:
                acc = 0
        return acc

    return 0


def _apply_guard_to_lb(cond: str, lb: Dict[str, int], var_defs: Dict[str, str]) -> None:
    """Update `lb` from a guard condition (`require` or `if` branch predicate)."""
    parts = _split_cmp(cond)
    if parts:
        lhs, op, rhs = _simplify_atomic_parens(parts[0]), parts[1], _simplify_atomic_parens(parts[2])
        if op == ">":
            r_lb = _eval_expr_lb(rhs, lb, var_defs)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", lhs):
                lb[lhs] = max(lb.get(lhs, 0), r_lb + 1)
        elif op == ">=":
            r_lb = _eval_expr_lb(rhs, lb, var_defs)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", lhs):
                lb[lhs] = max(lb.get(lhs, 0), r_lb)
        elif op == "<":
            l_lb = _eval_expr_lb(lhs, lb, var_defs)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", rhs):
                lb[rhs] = max(lb.get(rhs, 0), l_lb + 1)
        elif op == "<=":
            l_lb = _eval_expr_lb(lhs, lb, var_defs)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", rhs):
                lb[rhs] = max(lb.get(rhs, 0), l_lb)
        return

    neq = _split_neq(cond)
    if neq:
        l_ex, r_ex = _simplify_atomic_parens(neq[0]), _simplify_atomic_parens(neq[1])
        if r_ex == "0" and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", l_ex):
            lb[l_ex] = max(lb.get(l_ex, 0), 1)
        elif l_ex == "0" and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", r_ex):
            lb[r_ex] = max(lb.get(r_ex, 0), 1)
        return

    eq = _split_eq(cond)
    if eq:
        l_ex, r_ex = _simplify_atomic_parens(eq[0]), _simplify_atomic_parens(eq[1])
        if re.fullmatch(r"[1-9]\d*", r_ex) and re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", l_ex
        ):
            lb[l_ex] = max(lb.get(l_ex, 0), int(r_ex))
        elif re.fullmatch(r"[1-9]\d*", l_ex) and re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?", r_ex
        ):
            lb[r_ex] = max(lb.get(r_ex, 0), int(l_ex))


def _analyze_program_lower_bounds(
    prog: RootbitProgram,
) -> Tuple[Dict[int, Dict[str, int]], Dict[int, Dict[str, str]], Dict[int, Set[Tuple[str, str]]]]:
    """Branch-sensitive lower-bound & `>=` delta analysis over `prog.source`.

    Returns:
      - `lb_at_line`: lower-bound map right after each line (plus post-require updates in the same block)
      - `defs_at_line`: local `let`/`var` expression map visible at each line
      - `geq_pairs_at_line`: set of `(X, Y)` pairs explicitly guarded by `require X >= Y` (non-strict)
    """
    lb_at_line: Dict[int, Dict[str, int]] = {}
    defs_at_line: Dict[int, Dict[str, str]] = {}
    geq_pairs_at_line: Dict[int, Set[Tuple[str, str]]] = {}

    # Stack entries: (pre_if_lb, then_lb_or_None, pre_if_defs, pre_if_geq)
    if_stack: List[Tuple[Dict[str, int], Optional[Dict[str, int]], Dict[str, str], Set[Tuple[str, str]]]] = []
    loop_iters_stack: List[int] = []
    cur_lb: Dict[str, int] = {}
    cur_defs: Dict[str, str] = {}
    cur_geq: Set[Tuple[str, str]] = set()
    in_fn = False
    fn_if_depth = 0

    let_re = re.compile(r"^(?:let|var)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*:\s*[A-Za-z_][A-Za-z0-9_]*)?\s*=(?!=)\s*(.+)$")
    assign_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)\s*=(?!=)\s*(.+)$")
    for_re = re.compile(r"^for\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+(\d+)\.\.(\d+)\s*$")

    # Map line_no -> list of assign lines defined in the same block for immediate post-requires
    pending_lines_in_block: List[Tuple[int, str]] = []

    for line_no, raw in enumerate(prog.source.splitlines(), 1):
        # Strip inline `#` comment
        s = raw.split("#", 1)[0].strip()
        if not s:
            continue
        words = s.split()
        head = words[0]

        if in_fn:
            if head == "if":
                fn_if_depth += 1
            elif s == "end":
                if fn_if_depth > 0:
                    fn_if_depth -= 1
                else:
                    in_fn = False
            continue

        if head == "fn" and "=" not in s:
            in_fn = True
            fn_if_depth = 0
            continue

        if head == "if":
            if_stack.append((dict(cur_lb), None, dict(cur_defs), set(cur_geq)))
            _apply_guard_to_lb(s[2:].strip(), cur_lb, cur_defs)
            pending_lines_in_block = []
            continue

        if head == "else" and if_stack:
            pre_lb, _, pre_defs, pre_geq = if_stack[-1]
            if_stack[-1] = (pre_lb, dict(cur_lb), pre_defs, pre_geq)
            cur_lb = dict(pre_lb)
            cur_defs = dict(pre_defs)
            cur_geq = set(pre_geq)
            pending_lines_in_block = []
            continue

        if head == "end" and if_stack:
            pre_lb, then_lb, pre_defs, pre_geq = if_stack.pop()
            if then_lb is None:
                # `if ... end` without `else`: merge `cur_lb` (then) with `pre_lb` (skipped)
                branch_a, branch_b = cur_lb, pre_lb
            else:
                branch_a, branch_b = then_lb, cur_lb
            merged: Dict[str, int] = {}
            for k in set(branch_a.keys()) & set(branch_b.keys()):
                v = min(branch_a[k], branch_b[k])
                if v > 0:
                    merged[k] = v
            cur_lb = merged
            cur_defs = dict(pre_defs)
            cur_geq = set(pre_geq)
            pending_lines_in_block = []
            continue

        if head == "for":
            fm = for_re.match(s)
            iters = max(0, int(fm.group(2)) - int(fm.group(1))) if fm else 1
            loop_iters_stack.append(iters)
            continue

        if head == "done" and loop_iters_stack:
            loop_iters_stack.pop()
            continue

        if head == "require":
            cond_raw = re.sub(r"\s+else\s+\S+\s*$", "", s[7:].strip())
            _apply_guard_to_lb(cond_raw, cur_lb, cur_defs)
            # Propagate post-definition `require w >= y` back to pending `let`/`var w` lines in this block
            for pline, pvar in pending_lines_in_block:
                if cur_lb.get(pvar, 0) > lb_at_line.get(pline, {}).get(pvar, 0):
                    lb_at_line.setdefault(pline, {})[pvar] = cur_lb[pvar]
            # Track explicit non-strict `require X >= Y` / `Y <= X`
            cmp_p = _split_cmp(cond_raw)
            if cmp_p:
                l_c, op_c, r_c = _simplify_atomic_parens(cmp_p[0]), cmp_p[1], _simplify_atomic_parens(cmp_p[2])
                if op_c == ">=":
                    cur_geq.add((l_c, r_c))
                elif op_c == "<=":
                    cur_geq.add((r_c, l_c))
            lb_at_line[line_no] = dict(cur_lb)
            defs_at_line[line_no] = dict(cur_defs)
            geq_pairs_at_line[line_no] = set(cur_geq)
            continue

        lm = let_re.match(s)
        if lm:
            vname, vexpr = lm.group(1), lm.group(2).strip()
            val_lb = _eval_expr_lb(vexpr, cur_lb, cur_defs)
            cur_lb[vname] = val_lb
            cur_defs[vname] = vexpr
            pending_lines_in_block.append((line_no, vname))
            lb_at_line[line_no] = dict(cur_lb)
            defs_at_line[line_no] = dict(cur_defs)
            geq_pairs_at_line[line_no] = set(cur_geq)
            continue

        am = assign_re.match(s)
        if am:
            vname, vexpr = am.group(1), am.group(2).strip()
            # Handle loop decrement `base = base - 1` inside `for j in 0..N`
            m_dec = re.fullmatch(rf"{re.escape(vname)}\s*-\s*(\d+)", _strip_outer_parens(vexpr))
            if m_dec and loop_iters_stack:
                total_iters = 1
                for it in loop_iters_stack:
                    total_iters *= it
                cur_lb[vname] = max(0, cur_lb.get(vname, 0) - int(m_dec.group(1)) * total_iters)
            else:
                cur_lb[vname] = _eval_expr_lb(vexpr, cur_lb, cur_defs)
                cur_defs[vname] = vexpr
            lb_at_line[line_no] = dict(cur_lb)
            defs_at_line[line_no] = dict(cur_defs)
            geq_pairs_at_line[line_no] = set(cur_geq)

    return lb_at_line, defs_at_line, geq_pairs_at_line


def _check_rb007_arithmetic_errors_and_specs(
    prog: RootbitProgram, files: Dict[str, str]
) -> List[AuditFinding]:
    """RB-007: Division truncation to zero, invalid range/error codes, and missing formal contracts."""
    findings: List[AuditFinding] = []
    lb_at_line, defs_at_line, geq_pairs_at_line = _analyze_program_lower_bounds(prog)

    # 1. Division truncation / missing positive-output check (`let x = ... / ...` used in transfer/state update)
    for idx, asn in enumerate(prog.assigns):
        if asn.kind not in ("let", "var"):
            continue
        has_floor_div = "/" in asn.expr or bool(re.search(r"\b(?:muldiv|muldiv_strict)\s*\(", asn.expr))
        if not has_floor_div:
            continue
        if re.search(r"\bmuldiv_up\s*\(", asn.expr):
            continue
        if _all_divs_are_ceiling(asn.expr):
            continue
        var_name = asn.target
        var_re = re.compile(rf"\b{re.escape(var_name)}\b")

        # Check whether `var_name` is used in any transfer/value-moving invoke or account mutation
        used_in_transfer = any(
            any(var_re.search(p) for p in inv.payload)
            for inv in prog.invokes
            if inv.kind in _VALUE_MOVING_OPS
        )
        mut_uses = [
            other
            for other in prog.assigns[idx + 1 :]
            if other.is_account_mutation and other.line > asn.line and var_re.search(other.expr)
        ]
        used_in_state_update = bool(mut_uses)
        if not (used_in_transfer or used_in_state_update):
            continue

        # Sound lower-bound & transitive positive guard check:
        # covers `require w > 0`, `require w >= y` (with `y > 0`), strictly positive additive terms
        # (`base + x / k` with `base >= 1`), and proved-positive `muldiv` / fractions.
        line_lb = lb_at_line.get(asn.line, {})
        line_defs = defs_at_line.get(asn.line, {})
        if line_lb.get(var_name, 0) >= 1 or _eval_expr_lb(asn.expr, line_lb, line_defs) >= 1:
            continue

        # Check explicit post-assignment positive or transitive-positive guard in `prog.requires`
        vpat = re.escape(var_name)
        has_pos_guard = False
        for req in prog.requires:
            if req.line < asn.line:
                continue
            cond = _strip_outer_parens(req.condition)
            if re.search(
                rf"\b{vpat}\s*>\s*0\b|\b0\s*<\s*{vpat}\b|\b{vpat}\s*>=\s*[1-9]\d*\b|\b{vpat}\s*!=\s*0\b|\b0\s*!=\s*{vpat}\b",
                cond,
            ):
                has_pos_guard = True
                break
            cmp_p = _split_cmp(cond)
            if cmp_p:
                l_c, op_c, r_c = _simplify_atomic_parens(cmp_p[0]), cmp_p[1], _simplify_atomic_parens(cmp_p[2])
                req_lb = lb_at_line.get(req.line, line_lb)
                if l_c == var_name and (op_c == ">" or (op_c == ">=" and _eval_expr_lb(r_c, req_lb, line_defs) >= 1)):
                    has_pos_guard = True
                    break
                if r_c == var_name and (op_c == "<" or (op_c == "<=" and _eval_expr_lb(l_c, req_lb, line_defs) >= 1)):
                    has_pos_guard = True
                    break
        if has_pos_guard:
            continue

        # Exempt non-transfer additive reward/accrual deltas `(X - Y)` explicitly permitted to be 0 (`require X >= Y`)
        if not used_in_transfer and mut_uses:
            geq_pairs = geq_pairs_at_line.get(asn.line, set())
            has_zero_delta = any(
                re.search(rf"\(\s*{re.escape(x)}\s*-\s*{re.escape(y)}\s*\)", asn.expr)
                for x, y in geq_pairs
            )
            only_additive_accum = all(
                bool(re.search(rf"\+\s*{vpat}\b|\b{vpat}\s*\+", other.expr))
                for other in mut_uses
            )
            if has_zero_delta and only_additive_accum:
                continue

        findings.append(
            AuditFinding(
                id="",
                rule_id="RB-007",
                title=f"Division result `{var_name}` can truncate to zero in `{prog.name}`",
                severity="medium",
                category="Arithmetic Safety / Division Truncation",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{asn.kind} {var_name} = {asn.expr}` uses integer floor division and feeds a "
                    f"transfer or state update without `require {var_name} > 0`."
                ),
                root_cause=(
                    "Integer division in Rootbit truncates toward zero. Small inputs can produce a "
                    "zero payout/share amount while still mutating protocol state or burning input tokens."
                ),
                attack_scenario=(
                    f"A caller submits dust inputs where `{var_name}` rounds down to `0`, causing "
                    f"zero-value transfers, free state transitions, or rounding-error extraction."
                ),
                recommendation=(
                    f"Add `require {var_name} > 0` immediately after computing `{var_name}` "
                    f"(or use `muldiv_up(...)` where ceiling rounding is required)."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale=(
                    "Guard against zero truncation and prove rounding direction / conservation bounds in Lean 4."
                ),
                evidence=[EvidenceRef(asn.file, asn.line, _snippet(files, asn.file, asn.line))],
            )
        )

    # 1b. Invalid integer range type bounds (`type T = u8 0..256` or `low > high`)
    for rt in prog.range_types:
        if not rt.is_valid:
            max_val = 255 if rt.base_type == "u8" else (1 << 64) - 1
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-007",
                    title=f"Invalid range type `{rt.name} = {rt.base_type} {rt.low}..{rt.high}` in `{prog.name}`",
                    severity="medium",
                    category="Arithmetic Safety / Invalid Type Range",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Range type `{rt.name}` specifies `{rt.base_type} {rt.low}..{rt.high}`, violating "
                        f"`0 <= low <= high <= {max_val}`."
                    ),
                    root_cause=(
                        f"Rootbit `{rt.base_type}` range types require `low <= high` and `high <= {max_val}`."
                    ),
                    attack_scenario=(
                        "An inverted or out-of-bounds range type breaks compilation or indicates misconfigured domain bounds."
                    ),
                    recommendation=(
                        f"Fix `type {rt.name} = {rt.base_type} {rt.low}..{rt.high}` so `0 <= low <= high <= {max_val}`."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Fix the range type bounds in Rootbit source.",
                    evidence=[EvidenceRef(rt.file, rt.line, _snippet(files, rt.file, rt.line))],
                )
            )

    # 2. Reserved / out-of-range error code outside 16..2147483647
    for ed in prog.errors:
        if ed.code < 16 or ed.code > 0x7FFFFFFF:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-007",
                    title=f"Invalid Rootbit error code `{ed.name} = {ed.code}` (out of valid range 16..2147483647)",
                    severity="medium",
                    category="Error Handling / ABI Safety",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Error declaration `{ed.name} = {ed.code}` uses a reserved/out-of-range code outside 16..2147483647."
                    ),
                    root_cause=(
                        "Rootbit reserves failure status codes 0..15 for built-in runtime checks and caps custom codes at 2147483647."
                    ),
                    attack_scenario=(
                        "Colliding with built-in status codes or overflowing i32 breaks compilation or confuses client error handling."
                    ),
                    recommendation=f"Change `error {ed.name} = {ed.code}` to a unique code in 16..2147483647 (e.g. >= 100).",
                    fv_recommendation="patch_only",
                    fv_rationale="Update the error constant directly in Rootbit source.",
                    evidence=[EvidenceRef(ed.file, ed.line, _snippet(files, ed.file, ed.line))],
                )
            )

    for req in prog.requires:
        if req.error_code is not None and req.resolved_error_code is not None:
            # Avoid double-reporting if the code came from a named `error` already flagged above
            is_literal = bool(re.fullmatch(r"-?\d+", req.error_code))
            if is_literal and (req.resolved_error_code < 16 or req.resolved_error_code > 0x7FFFFFFF):
                if req.resolved_error_code < 16:
                    err_title = f"Reserved `require ... else {req.error_code}` error code (< 16) in `{prog.name}`"
                    err_summary = (
                        f"`require` at line {req.line} uses error code `{req.error_code}`, which is "
                        f"in Rootbit's reserved built-in error range (< 16)."
                    )
                else:
                    err_title = (
                        f"Invalid `require ... else {req.error_code}` error code "
                        f"(out of valid range 16..2147483647) in `{prog.name}`"
                    )
                    err_summary = (
                        f"`require` at line {req.line} uses error code `{req.error_code}`, which is "
                        f"out of valid range 16..2147483647."
                    )
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-007",
                        title=err_title,
                        severity="medium",
                        category="Error Handling / ABI Safety",
                        confidence="high",
                        source="static_analyzer",
                        summary=err_summary,
                        root_cause=(
                            "Rootbit reserves failure codes below 16 for built-in checks and requires custom codes within 16..2147483647."
                        ),
                        attack_scenario=(
                            "Using a reserved or out-of-range error code causes compiler rejection or ambiguous failure diagnostics."
                        ),
                        recommendation=(
                            f"Replace `else {req.error_code}` with a named `error` declaration or integer code in 16..2147483647."
                        ),
                        fv_recommendation="patch_only",
                        fv_rationale="Use a valid custom error code in 16..2147483647 in Rootbit source.",
                        evidence=[EvidenceRef(req.file, req.line, _snippet(files, req.file, req.line))],
                    )
                )

    # 3. Value-moving program with zero `invariant` / `ensures` formal specifications (info severity)
    has_value_move = bool(prog.closes) or any(inv.kind in _VALUE_MOVING_OPS for inv in prog.invokes)
    has_formal_specs = any(c.kind in ("invariant", "ensures") for c in prog.contracts)
    if has_value_move and not has_formal_specs:
        ev_line = prog.closes[0].line if prog.closes else _first_value_moving_invoke_line(prog)
        findings.append(
            AuditFinding(
                id="",
                rule_id="RB-007",
                title=f"Value-moving Rootbit program `{prog.name}` has no `invariant`/`ensures` contracts",
                severity="info",
                category="Formal Verification Hygiene",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{prog.name}` executes value-moving operations (`invoke`/`close`/token CPI) "
                    f"without declaring any `invariant` or `ensures` verification contracts."
                ),
                root_cause=(
                    "Rootbit supports built-in `invariant` and `ensures` contracts (verified via Z3 and "
                    "convertible to Lean 4 theorems), but none are specified for this program."
                ),
                attack_scenario=(
                    "Without explicit conservation and postcondition contracts, arithmetic or authority regressions "
                    "during future edits may go undetected."
                ),
                recommendation=(
                    "Add `invariant` (e.g. balance conservation) and `ensures` (e.g. `signed(...) == 1`, "
                    "`derived(...) == 1`, minimum delivery bounds) contracts and verify them."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale=(
                    "Express conservation and authorization invariants in Rootbit contracts and discharge "
                    "them independently in Lean 4."
                ),
                evidence=[EvidenceRef(prog.file, ev_line, _snippet(files, prog.file, ev_line))],
            )
        )

    return findings


def _check_rb008_lockfile_integrity(
    ir: RootbitIR,
    rootbit_files: Dict[str, str],
    rootbit_manifests: Optional[Dict[str, str]],
) -> List[AuditFinding]:
    """RB-008: `Rootbit.lock` SHA-256 verification against `vendor/` files."""
    findings: List[AuditFinding] = []
    manifests = rootbit_manifests or ir.manifests
    all_files: Dict[str, str] = {}
    all_files.update(manifests)
    all_files.update(rootbit_files)

    # Precompute SHA-256 for any vendor `.root` file across manifests and source files
    vendor_hashes: Dict[str, str] = dict(ir.vendor_file_hashes)
    for relpath, content in all_files.items():
        if "vendor" in PurePosixPath(relpath).parts and relpath.endswith(".root"):
            vendor_hashes.setdefault(relpath, _safe_sha256(content))

    # 1. Malformed Rootbit.lock JSON
    for lock_path, err_msg in sorted(ir.lockfile_errors.items()):
        findings.append(
            AuditFinding(
                id="",
                rule_id="RB-008",
                title=f"Malformed `{lock_path}` lockfile",
                severity="high",
                category="Supply Chain / Lockfile Integrity",
                confidence="high",
                source="static_analyzer",
                summary=f"`{lock_path}` could not be parsed as a valid Rootbit lockfile: {err_msg}.",
                root_cause="Corrupted or malformed `Rootbit.lock` breaks content-addressed package verification.",
                attack_scenario="An attacker tampers with lockfile entries to disable or subvert dependency integrity checks.",
                recommendation=f"Restore `{lock_path}` to a valid JSON map of `package_name -> sha256_hex`.",
                fv_recommendation="patch_only",
                fv_rationale="Lockfile integrity is enforced at build and packaging time.",
                evidence=[EvidenceRef(lock_path, 1, _snippet(manifests, lock_path, 1))],
            )
        )

    # Collect imported module names across all programs
    imported_modules: Set[str] = {imp.module for p in ir.programs for imp in p.imports}
    verified_vendor_paths: Set[str] = set()

    # 2. Verify every lockfile entry against vendored `.root` files
    for lock_path, entries in sorted(ir.lockfiles.items()):
        lock_dir = str(PurePosixPath(lock_path).parent)
        prefix = "" if lock_dir in ("", ".") else f"{lock_dir}/"

        for pkg_name, expected in sorted(entries.items()):
            if (
                not isinstance(pkg_name, str)
                or not pkg_name
                or ".." in pkg_name
                or "/" in pkg_name
                or "\\" in pkg_name
                or not _PKG_IDENT_RE.fullmatch(pkg_name)
            ):
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-008",
                        title=f"Invalid or path-traversal package key `{pkg_name!r}` in `{lock_path}`",
                        severity="high",
                        category="Supply Chain / Lockfile Integrity",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Lockfile `{lock_path}` contains invalid package key `{pkg_name!r}`; "
                            f"Rootbit package keys must be valid identifiers without path separators or `..`."
                        ),
                        root_cause=(
                            "Rootbit requires every `Rootbit.lock` key to be a valid identifier (`[A-Za-z_][A-Za-z0-9_]*`) "
                            "to prevent path traversal and ambiguous module resolution."
                        ),
                        attack_scenario=(
                            "A crafted lockfile key containing `../`, path separators, or empty/non-identifier names "
                            "can confuse tooling or attempt path traversal outside `vendor/`."
                        ),
                        recommendation=(
                            f"Remove or rename `{pkg_name!r}` in `{lock_path}` to a valid identifier matching `use <pkg>`."
                        ),
                        fv_recommendation="patch_only",
                        fv_rationale="Enforce strict identifier validation on lockfile keys.",
                        evidence=[EvidenceRef(lock_path, 1, _snippet(manifests, lock_path, 1))],
                    )
                )
                continue

            if not isinstance(expected, str) or not _HEX64_RE.fullmatch(expected):
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-008",
                        title=f"Invalid SHA-256 digest for package `{pkg_name}` in `{lock_path}`",
                        severity="high",
                        category="Supply Chain / Lockfile Integrity",
                        confidence="high",
                        source="static_analyzer",
                        summary=f"Package `{pkg_name}` in `{lock_path}` has non-SHA-256 value `{expected!r}`.",
                        root_cause="Rootbit lockfile entries must be 64-character lowercase hexadecimal SHA-256 digests.",
                        attack_scenario="Malformed digest entries prevent deterministic verification of vendored modules.",
                        recommendation=f"Re-pin `{pkg_name}` with `rootbit add` so `{lock_path}` holds its exact SHA-256.",
                        fv_recommendation="patch_only",
                        fv_rationale="Re-generate and audit the pinned vendor digest.",
                        evidence=[EvidenceRef(lock_path, 1, _snippet(manifests, lock_path, 1))],
                    )
                )
                continue

            hash_vendor_path = f"{prefix}vendor/{expected}.root"
            name_vendor_path = f"{prefix}vendor/{pkg_name}.root"
            candidate_path: Optional[str] = None
            if hash_vendor_path in vendor_hashes:
                candidate_path = hash_vendor_path
            elif name_vendor_path in vendor_hashes:
                candidate_path = name_vendor_path

            if candidate_path is not None:
                verified_vendor_paths.add(candidate_path)
                actual = vendor_hashes[candidate_path]
                if actual != expected:
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="RB-008",
                            title=f"SHA-256 mismatch for vendored package `{pkg_name}` (`{candidate_path}`)",
                            severity="high",
                            category="Supply Chain / Lockfile Integrity",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"`{lock_path}` pins `{pkg_name}` to `{expected[:16]}...`, but "
                                f"`{candidate_path}` hashes to `{actual[:16]}...`."
                            ),
                            root_cause=(
                                "The vendored `.root` module bytes do not match the SHA-256 digest committed "
                                "in `Rootbit.lock`, indicating tampering or an unpinned edit."
                            ),
                            attack_scenario=(
                                f"A malicious modification to `{candidate_path}` alters helper functions, structs, "
                                f"or enums imported via `use {pkg_name}` without updating the audited lockfile."
                            ),
                            recommendation=(
                                f"Inspect the diff in `{candidate_path}`, restore the audited snapshot matching "
                                f"`{expected}`, or explicitly review and re-pin via `rootbit add`."
                            ),
                            fv_recommendation="patch_only",
                            fv_rationale="Verify cryptographic hash integrity before compiling or formally proving.",
                            evidence=[
                                EvidenceRef(lock_path, 1, _snippet(manifests, lock_path, 1)),
                                EvidenceRef(candidate_path, 1, _snippet(all_files, candidate_path, 1)),
                            ],
                        )
                    )
            elif pkg_name in imported_modules:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="RB-008",
                        title=f"Missing vendored file `{hash_vendor_path}` for imported package `{pkg_name}`",
                        severity="high",
                        category="Supply Chain / Lockfile Integrity",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{pkg_name}` is imported via `use {pkg_name}` and pinned in `{lock_path}`, "
                            f"but `{hash_vendor_path}` is missing from the workspace."
                        ),
                        root_cause="The vendored snapshot referenced by `Rootbit.lock` was not committed or was deleted.",
                        attack_scenario="Builds fail or risk substituting an unverified copy of the missing dependency.",
                        recommendation=f"Commit `{hash_vendor_path}` matching `{expected}` alongside `{lock_path}`.",
                        fv_recommendation="patch_only",
                        fv_rationale="Restore the content-addressed vendor snapshot.",
                        evidence=[EvidenceRef(lock_path, 1, _snippet(manifests, lock_path, 1))],
                    )
                )

    # 3. Any standalone content-addressed `vendor/<64-hex>.root` whose content hash != filename stem
    for vpath, actual in sorted(vendor_hashes.items()):
        if vpath in verified_vendor_paths:
            continue
        stem = PurePosixPath(vpath).stem
        if _HEX64_RE.fullmatch(stem) and actual != stem:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="RB-008",
                    title=f"Content-addressed vendor file `{vpath}` fails SHA-256 self-check",
                    severity="high",
                    category="Supply Chain / Lockfile Integrity",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Vendored file `{vpath}` is named by SHA-256 `{stem[:16]}...`, "
                        f"but its contents hash to `{actual[:16]}...`."
                    ),
                    root_cause="The file contents were modified after being snapshotted into `vendor/`.",
                    attack_scenario="Tampered vendor declarations silently alter any Rootbit program importing this module.",
                    recommendation=f"Restore `{vpath}` to the exact bytes hashing to `{stem}`.",
                    fv_recommendation="patch_only",
                    fv_rationale="Content-addressed vendor integrity must hold before verification.",
                    evidence=[EvidenceRef(vpath, 1, _snippet(all_files, vpath, 1))],
                )
            )

    return findings


def run_rootbit_detectors(
    ir: RootbitIR,
    rootbit_files: Dict[str, str],
    rootbit_manifests: Optional[Dict[str, str]] = None,
) -> List[AuditFinding]:
    """Run all deterministic Rootbit v2.5 security detectors (`RB-001` through `RB-008`)."""
    findings: List[AuditFinding] = []
    if not ir.programs and not ir.lockfiles and not ir.lockfile_errors and not ir.vendor_file_hashes:
        return findings

    for prog in ir.programs:
        if prog.is_library:
            continue
        findings.extend(_check_rb001_ownership_and_authority(prog, rootbit_files))
        findings.extend(_check_rb002_enums_and_discriminants(prog, rootbit_files))
        findings.extend(_check_rb003_close_beneficiary(prog, rootbit_files))
        findings.extend(_check_rb004_pda_vault_mint_binding(prog, rootbit_files))
        findings.extend(_check_rb005_token2022_and_raw_spl(prog, rootbit_files))
        findings.extend(_check_rb006_oracle_and_clockvar(prog, rootbit_files))
        findings.extend(_check_rb007_arithmetic_errors_and_specs(prog, rootbit_files))

    findings.extend(_check_rb008_lockfile_integrity(ir, rootbit_files, rootbit_manifests))
    return findings
