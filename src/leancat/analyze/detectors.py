"""Deterministic Solana & Anchor cybersecurity vulnerability detectors."""
from __future__ import annotations

import re
from dataclasses import asdict, dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from leancat.analyze.rust_parser import AccountField, AccountsStruct, FunctionItem, ProgramIR

SEVERITY_ORDER = {"critical": 0, "high": 1, "medium": 2, "low": 3, "info": 4}

AUTHORITY_FIELD_NAMES = frozenset({
    "authority",
    "admin",
    "owner",
    "governor",
    "operator",
    "updater",
    "minter",
    "pauser",
    "signer",
    "payer",
})

PROGRAM_FIELD_HINTS = frozenset({
    "program",
    "token_program",
    "target_program",
    "cpi_program",
    "callee_program",
    "external_program",
})


@dataclass
class EvidenceRef:
    file: str
    line: int
    snippet: str = ""


@dataclass
class AuditFinding:
    id: str
    rule_id: str
    title: str
    severity: str  # critical | high | medium | low | info
    category: str
    confidence: str  # high | medium | low
    source: str  # static_analyzer | llm_semantic
    summary: str
    root_cause: str
    attack_scenario: str
    recommendation: str
    fv_recommendation: str  # patch_only | verify_in_lean
    fv_rationale: str
    evidence: List[EvidenceRef] = field(default_factory=list)

    def to_dict(self) -> Dict[str, object]:
        d = asdict(self)
        return d


def _snippet(files: Dict[str, str], relpath: str, line: int) -> str:
    text = files.get(relpath, "")
    lines = text.splitlines()
    if 1 <= line <= len(lines):
        return lines[line - 1].strip()
    return ""


def _body_line(fn: FunctionItem, offset: int) -> int:
    """Compute exact 1-based line number for a character offset inside fn.masked_body."""
    base = fn.body_start_line if fn.body_start_line > 0 else (fn.end_line - fn.masked_body.count("\n"))
    return base + fn.masked_body.count("\n", 0, offset)


def _find_matching_paren(text: str, open_idx: int) -> int:
    depth = 0
    for idx in range(open_idx, len(text)):
        c = text[idx]
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                return idx
    return -1


def _split_macro_args(arg_text: str) -> List[str]:
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in arg_text:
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
    if tail:
        parts.append(tail)
    return parts


def _extract_macro_calls(text: str, macro_name: str) -> List[List[str]]:
    calls: List[List[str]] = []
    for m in re.finditer(rf"\b{re.escape(macro_name)}!\s*\(", text):
        open_idx = m.end() - 1
        close_idx = _find_matching_paren(text, open_idx)
        if close_idx != -1:
            calls.append(_split_macro_args(text[open_idx + 1 : close_idx]))
    return calls


def _account_aliases(masked_body: str) -> Dict[str, List[str]]:
    """Map context account field names to local variable aliases bound directly to them."""
    aliases: Dict[str, List[str]] = {}
    pat = re.compile(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*"
        r"&?(?:mut\s+)?ctx\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\s*"
        r"(?:;|\.(?:as_mut|as_ref|deref|deref_mut)\s*\(\s*\)\s*;)"
    )
    for m in pat.finditer(masked_body):
        var_name, field_name = m.group(1), m.group(2)
        if var_name != field_name:
            aliases.setdefault(field_name, []).append(var_name)
    return aliases


def _extract_seeds_block(raw_attrs: Sequence[str]) -> str:
    blob = "\n".join(raw_attrs)
    m = re.search(r"\bseeds\s*=\s*\[", blob)
    if not m:
        return ""
    open_idx = m.end() - 1
    depth = 0
    for idx in range(open_idx, len(blob)):
        c = blob[idx]
        if c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0:
                return blob[open_idx + 1 : idx]
    return ""


def is_authority_strictly_bound(
    struct: AccountsStruct,
    field: AccountField,
    auth_field_names: Sequence[str],
    body: str,
) -> bool:
    """Return True iff `field.<auth>` is strictly equality-bound to a declared Signer (or PDA signer seed)."""
    signers = [sf for sf in struct.fields if sf.is_signer]
    runtime_signers = [
        sf
        for sf in struct.fields
        if not sf.is_signer and re.search(rf"\b{re.escape(sf.name)}\.is_signer\b", body)
    ]
    all_signers = signers + runtime_signers
    if not all_signers:
        return False

    declared_signer_names = {sf.name for sf in all_signers}
    aliases = _account_aliases(body)
    acc_names = list(dict.fromkeys([field.name] + aliases.get(field.name, [])))
    sig_names = list(
        dict.fromkeys(
            [sf.name for sf in all_signers]
            + [a for sf in all_signers for a in aliases.get(sf.name, [])]
        )
    )
    acc_alt = "|".join(re.escape(n) for n in acc_names)
    sig_alt = "|".join(re.escape(n) for n in sig_names)

    all_constraints = [c for af_item in struct.fields for c in af_item.constraints]
    seeds_expr = _extract_seeds_block(field.raw_attrs) if (field.has_seeds and field.has_bump) else ""
    req_eq_calls = _extract_macro_calls(body, "require_keys_eq")

    for auth_name in auth_field_names:
        # 1. Anchor `has_one = <auth>` where `<auth>` is a declared signer
        if auth_name in field.has_one and auth_name in declared_signer_names:
            return True

        acc_auth_pat = rf"(?:ctx\.accounts\.)?(?:{acc_alt})\.{re.escape(auth_name)}(?:\.key\s*\(\))?\b"
        sig_key_pat = rf"(?:ctx\.accounts\.)?(?:{sig_alt})(?:\.key\s*\(\))?\b"

        # 2. Anchor `constraint = ...` equality clause comparing `<acc>.<auth> == <signer>.key()`
        for c in all_constraints:
            for clause in re.split(r"&&|\|\|", c):
                if "!=" in clause:
                    continue
                eq_m = re.search(r"(?<![!<>=])==(?!=)", clause)
                if not eq_m:
                    continue
                lhs = clause[: eq_m.start()].strip()
                rhs = clause[eq_m.end() :].strip()
                if (
                    (re.search(acc_auth_pat, lhs) and re.search(sig_key_pat, rhs))
                    or (re.search(sig_key_pat, lhs) and re.search(acc_auth_pat, rhs))
                ):
                    return True

        # 3. PDA derived directly from a declared signer's key seed
        if seeds_expr and any(re.search(rf"\b{re.escape(sn)}\b", seeds_expr) for sn in declared_signer_names):
            return True

        # 4. Runtime equality check in handler body (`==`, `require_keys_eq!`, or `if a != s { return Err... }`)
        if re.search(
            rf"{acc_auth_pat}\s*(?<![!<>=])==(?!=)\s*{sig_key_pat}|"
            rf"{sig_key_pat}\s*(?<![!<>=])==(?!=)\s*{acc_auth_pat}",
            body,
        ):
            return True

        for args in req_eq_calls:
            if len(args) >= 2:
                a0, a1 = args[0], args[1]
                if (
                    (re.search(acc_auth_pat, a0) and re.search(sig_key_pat, a1))
                    or (re.search(sig_key_pat, a0) and re.search(acc_auth_pat, a1))
                ):
                    return True

        if re.search(
            rf"\bif\b[^\{{\n]*(?:{acc_auth_pat}\s*!=\s*{sig_key_pat}|{sig_key_pat}\s*!=\s*{acc_auth_pat})",
            body,
        ):
            return True

    return False


def has_distinct_accounts_guard(
    n1: str,
    c1: Sequence[str],
    n2: str,
    c2: Sequence[str],
    body: str,
) -> bool:
    """Return True iff `n1` and `n2` are explicitly checked for key inequality (`!=` or `require_keys_neq!`)."""
    for c in list(c1) + list(c2):
        for clause in re.split(r"&&|\|\|", c):
            if "!=" not in clause:
                continue
            if re.search(rf"\b{re.escape(n1)}\b", clause) and re.search(rf"\b{re.escape(n2)}\b", clause):
                return True

    aliases = _account_aliases(body)
    names1 = list(dict.fromkeys([n1] + aliases.get(n1, [])))
    names2 = list(dict.fromkeys([n2] + aliases.get(n2, [])))
    alt1 = "|".join(re.escape(n) for n in names1)
    alt2 = "|".join(re.escape(n) for n in names2)
    p1 = rf"(?:ctx\.accounts\.)?(?:{alt1})(?:\.key\s*\(\))?"
    p2 = rf"(?:ctx\.accounts\.)?(?:{alt2})(?:\.key\s*\(\))?"

    if re.search(rf"\b{p1}\s*!=\s*{p2}\b|\b{p2}\s*!=\s*{p1}\b", body):
        return True

    for args in _extract_macro_calls(body, "require_keys_neq"):
        if len(args) >= 2:
            a0, a1 = args[0], args[1]
            if (
                (re.search(rf"\b(?:{alt1})\b", a0) and re.search(rf"\b(?:{alt2})\b", a1))
                or (re.search(rf"\b(?:{alt2})\b", a0) and re.search(rf"\b(?:{alt1})\b", a1))
            ):
                return True

    return False


def has_tail_return_expr(masked_body: str) -> bool:
    """Return True if a Rust function body ends with a non-Err tail return expression (e.g., helper/CPI call)."""
    stripped = masked_body.strip()
    if stripped.startswith("{") and stripped.endswith("}"):
        inner = stripped[1:-1].strip()
    else:
        inner = stripped
    if not inner or inner.endswith(";"):
        return False

    # Find the last top-level semicolon (outside (), [], {})
    depth = 0
    last_semi = -1
    for idx, ch in enumerate(inner):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ";" and depth == 0:
            last_semi = idx

    tail = inner[last_semi + 1 :].strip()
    if not tail:
        return False
    if re.match(r"^(?:return\s+)?(?:Err\s*\(|err!\s*\()", tail):
        return False
    return True


def _impl_blocks_in_file(masked: str) -> List[Tuple[int, int, str]]:
    """Return `(start_line, end_line, struct_name)` for `impl StructName { ... }` blocks."""
    out: List[Tuple[int, int, str]] = []
    impl_re = re.compile(
        r"\bimpl\b\s*(?:<[^>]*>\s*)?"
        r"(?:(?:[A-Za-z0-9_:]+(?:<[^>]*>)?)\s+for\s+)?"
        r"(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>]*>)?\s*"
        r"(?:where\b[^{]*)?\{"
    )
    for m in impl_re.finditer(masked):
        open_idx = m.end() - 1
        depth = 0
        close_idx = -1
        for idx in range(open_idx, len(masked)):
            ch = masked[idx]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    close_idx = idx
                    break
        if close_idx != -1:
            lo = masked.count("\n", 0, m.start()) + 1
            hi = masked.count("\n", 0, close_idx) + 1
            out.append((lo, hi, m.group(1)))
    return out


def _fn_impl_struct_name(ir: ProgramIR, fn: FunctionItem) -> Optional[str]:
    cache = getattr(ir, "_det_impl_blocks_cache", None)
    if cache is None:
        cache = {}
        setattr(ir, "_det_impl_blocks_cache", cache)
    blocks = cache.get(fn.file)
    if blocks is None:
        blocks = _impl_blocks_in_file(ir.masked_files.get(fn.file, ""))
        cache[fn.file] = blocks
    for lo, hi, sname in blocks:
        if lo < fn.start_line <= hi:
            return sname
    return None


def _leading_access_control_methods(ir: ProgramIR, fn: FunctionItem) -> List[str]:
    """Extract method names invoked via `#[access_control(ctx.accounts.<method>(...))]` above `fn`."""
    masked = ir.masked_files.get(fn.file, "")
    if not masked:
        return []
    lines = masked.splitlines()
    lo = max(0, fn.start_line - 6)
    hi = max(0, fn.start_line - 1)
    header = "\n".join(lines[lo:hi])
    methods: List[str] = []
    for m in re.finditer(
        r"#\[\s*access_control\s*\([^)]*?(?:ctx\.accounts|self)\.([A-Za-z_][A-Za-z0-9_]*)\s*\(",
        header,
        re.DOTALL,
    ):
        methods.append(m.group(1))
    return methods


def _linked_instructions(ir: ProgramIR, struct_name: str) -> List[FunctionItem]:
    out: List[FunctionItem] = []
    for fn in ir.instructions:
        if fn.context_struct == struct_name:
            out.append(fn)
        elif fn.context_struct == "Self" and _fn_impl_struct_name(ir, fn) == struct_name:
            out.append(fn)
    return out


def _instruction_bodies(ir: ProgramIR, struct_name: str) -> str:
    linked = _linked_instructions(ir, struct_name)
    bodies = [fn.masked_body for fn in linked]

    # Include Anchor `#[access_control(ctx.accounts.<method>(...))]` or direct `ctx.accounts.<method>(...)`
    # validation methods on `impl <struct_name>` ONLY when EVERY linked instruction invokes them.
    if linked:
        struct = ir.accounts_structs.get(struct_name)
        impl_methods: Dict[str, FunctionItem] = {}
        if struct is not None:
            for fn in ir.functions:
                if fn.file == struct.file and not fn.is_instruction:
                    if _fn_impl_struct_name(ir, fn) == struct_name:
                        impl_methods[fn.name] = fn
        if impl_methods:
            # Exclude thin `lib.rs` dispatchers that merely delegate to an `impl <Struct>` instruction
            real_linked = [
                fn for fn in linked
                if not (
                    struct is not None
                    and fn.file != struct.file
                    and re.search(rf"\b{re.escape(struct_name)}::[A-Za-z_][A-Za-z0-9_]*\s*\(", fn.masked_body)
                )
            ] or linked
            common_methods: Optional[set] = None
            for fn in real_linked:
                invoked = set(_leading_access_control_methods(ir, fn))
                for m in re.finditer(r"\bctx\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\s*\(", fn.masked_body):
                    invoked.add(m.group(1))
                invoked &= set(impl_methods.keys())
                common_methods = invoked if common_methods is None else (common_methods & invoked)
            for mname in sorted(common_methods or ()):
                bodies.append(impl_methods[mname].masked_body)

    return "\n".join(bodies)


def _check_missing_signer(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for s in ir.accounts_structs.values():
        bodies = _instruction_bodies(ir, s.name)
        has_any_signer = any(f.is_signer for f in s.fields)
        for f in s.fields:
            lname = f.name.lower()
            is_auth_name = any(tok in lname for tok in ("authority", "admin", "owner", "signer", "governor", "operator"))
            if not is_auth_name:
                continue
            if f.is_signer or f.wrapper_type == "Signer":
                continue
            if f.has_seeds and f.has_bump:
                continue
            if f.wrapper_type not in {"AccountInfo", "UncheckedAccount", "SystemAccount"}:
                continue
            if re.search(rf"\b{re.escape(f.name)}\.is_signer\b", bodies):
                continue
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-001",
                    title=f"Missing signer verification on `{f.name}` in `{s.name}`",
                    severity="critical",
                    category="Access Control / Missing Signer",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"Account `{f.name}` in `{s.name}` is typed as `{f.raw_type}` without a signer constraint.",
                    root_cause=(
                        f"Anchor does not verify transaction signature authority unless the account uses "
                        f"`Signer<'info>` or `#[account(signer)]` (or an explicit `.is_signer` runtime check)."
                    ),
                    attack_scenario=(
                        f"Any unprivileged caller can pass the legitimate `{f.name}` public key as a non-signing "
                        f"account and invoke instructions using `{s.name}` without holding the private key."
                    ),
                    recommendation=(
                        f"Change `pub {f.name}: {f.raw_type}` to `pub {f.name}: Signer<'info>` "
                        f"(or add `#[account(signer)]`)."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Enforce directly via Anchor's `Signer<'info>` type; prove authorization + non-vacuity in Lean after patching.",
                    evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                )
            )
        # Also detect mutable state account with authority field when struct has NO signer at all
        if not has_any_signer:
            for f in s.fields:
                if not f.is_mut or f.is_init or f.is_init_if_needed:
                    continue
                state = ir.state_structs.get(f.inner_type or "")
                if not state:
                    continue
                auth_fields = [sf for sf in state.fields if sf.name.lower() in AUTHORITY_FIELD_NAMES]
                if auth_fields and not re.search(r"\.is_signer\b", bodies):
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="SOL-001",
                            title=f"Mutable privileged account `{f.name}` in `{s.name}` has no signer",
                            severity="critical",
                            category="Access Control / Missing Signer",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"`{s.name}` mutates `{f.name}` (`{state.name}` stores `{auth_fields[0].name}`), "
                                f"but declares no `Signer<'info>` account."
                            ),
                            root_cause="Privileged state mutation lacks any transaction signer check in the Accounts struct.",
                            attack_scenario=(
                                f"Any arbitrary user can invoke the instruction to mutate `{state.name}` state "
                                f"without authorization from `{auth_fields[0].name}`."
                            ),
                            recommendation=(
                                f"Add `pub {auth_fields[0].name}: Signer<'info>` to `{s.name}` and bind it with "
                                f"`#[account(mut, has_one = {auth_fields[0].name})]`."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale="Patch signer/has_one in Rust, then formally verify authority preservation and non-vacuous execution in Lean 4.",
                            evidence=[
                                EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line)),
                                EvidenceRef(state.file, auth_fields[0].line, _snippet(ir.files, state.file, auth_fields[0].line)),
                            ],
                        )
                    )
    return findings


def _check_unchecked_account_info(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for s in ir.accounts_structs.values():
        bodies = _instruction_bodies(ir, s.name)
        for f in s.fields:
            if f.wrapper_type not in {"AccountInfo", "UncheckedAccount"}:
                continue
            if f.has_check_comment or f.has_address or f.has_owner or f.is_signer:
                continue
            # Skip if name already triggered SOL-001 as authority or SOL-006 as program
            lname = f.name.lower()
            if any(tok in lname for tok in ("authority", "admin", "owner", "signer", "program")):
                continue
            if re.search(rf"\b{re.escape(f.name)}\.(?:owner|key\s*\(\))", bodies):
                continue
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-002",
                    title=f"Unchecked `{f.wrapper_type}` field `{f.name}` in `{s.name}`",
                    severity="high",
                    category="Account Validation / Type Safety",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"`{f.name}` uses raw `{f.raw_type}` without owner/address constraints or `/// CHECK:` rationale.",
                    root_cause="Raw `AccountInfo` / `UncheckedAccount` bypasses Anchor's discriminator and owner validation.",
                    attack_scenario="An attacker can substitute an attacker-owned or forged account with arbitrary data bytes.",
                    recommendation=(
                        f"Replace `{f.raw_type}` with a typed `Account<'info, T>`, `Program<'info, T>`, or `SystemAccount<'info>`, "
                        f"or enforce explicit `owner`/`address` constraints with a `/// CHECK:` safety justification."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Account deserialization and owner checks belong at the Anchor type boundary.",
                    evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                )
            )
    return findings


def _check_missing_authority_binding(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    shared_pool_name_hints = ("pool", "market", "protocol", "registry", "global", "factory", "exchange", "amm")
    shared_pool_field_hints = frozenset({"total_liquidity", "total_assets", "total_deposited", "paused", "is_paused"})
    auth_field_set = frozenset({
        "authority",
        "owner",
        "admin",
        "governor",
        "operator",
        "pending_authority",
        "pending_owner",
        "pending_admin",
    })
    for s in ir.accounts_structs.values():
        signers = [f for f in s.fields if f.is_signer]
        if not signers:
            continue
        bodies = _instruction_bodies(ir, s.name)
        aliases = _account_aliases(bodies)
        any_bound_in_struct = False
        for af_item in s.fields:
            st_item = ir.state_structs.get(af_item.inner_type or "")
            if not st_item:
                continue
            item_auths = [
                sf.name
                for sf in st_item.fields
                if sf.name.lower() in auth_field_set and "Pubkey" in sf.raw_type
            ]
            if item_auths and is_authority_strictly_bound(s, af_item, item_auths, bodies):
                any_bound_in_struct = True
                break

        for f in s.fields:
            if not f.is_mut or f.is_init or f.is_init_if_needed:
                continue
            state = ir.state_structs.get(f.inner_type or "")
            if not state:
                continue
            auth_fields = [
                sf
                for sf in state.fields
                if sf.name.lower() in auth_field_set and "Pubkey" in sf.raw_type
            ]
            if not auth_fields:
                continue

            # Skip credit/recipient accounts or shared protocol pool accounts in user-facing actions
            # when another account in the struct is already strictly authority-bound AND this account's
            # authority/admin/pause fields are NOT mutated.
            lname = f.name.lower()
            acc_names = [f.name] + aliases.get(f.name, [])
            acc_alt = "|".join(re.escape(n) for n in dict.fromkeys(acc_names))
            mutates_privileged_field = bool(
                re.search(
                    rf"\b(?:{acc_alt})\.(?:authority|owner|admin|governor|operator|pending_authority|pending_owner|pending_admin|paused|is_paused|frozen|is_frozen)\s*=(?!=)",
                    bodies,
                )
            )
            if any_bound_in_struct and not mutates_privileged_field:
                if any(lname.startswith(pfx) for pfx in ("to_", "dest", "recipient", "receiver", "target_")):
                    continue
                is_shared_pool = (
                    any(tok in lname or tok in state.name.lower() for tok in shared_pool_name_hints)
                    and any(sf.name.lower() in shared_pool_field_hints for sf in state.fields)
                )
                if is_shared_pool:
                    continue

            bound = is_authority_strictly_bound(s, f, [af.name for af in auth_fields], bodies)
            if not bound:
                af = auth_fields[0]
                sig_name = signers[0].name
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-003",
                        title=f"Missing authority binding (`has_one`) between `{f.name}` and signer `{sig_name}`",
                        severity="critical",
                        category="Access Control / Missing Ownership Check",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{s.name}` checks that `{sig_name}` signed the transaction, but never verifies "
                            f"`{f.name}.{af.name} == {sig_name}.key()`."
                        ),
                        root_cause=(
                            f"Signer status alone only proves the caller signed with *some* keypair—not that "
                            f"they match the stored `{state.name}.{af.name}` Pubkey."
                        ),
                        attack_scenario=(
                            f"Any attacker can sign a transaction with their own keypair as `{sig_name}` and pass "
                            f"a victim's `{f.name}` (`{state.name}`) account to mutate or drain it."
                        ),
                        recommendation=(
                            f"Add `has_one = {af.name}` (or `constraint = {f.name}.{af.name} == {sig_name}.key()`) "
                            f"to `#[account(...)]` on `{f.name}`."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale=(
                            "Patch the `has_one` constraint in Rust, then formally prove in Lean 4 both "
                            "authorization (`caller = state.authority`) and eligible progress (non-vacuity)."
                        ),
                        evidence=[
                            EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line)),
                            EvidenceRef(state.file, af.line, _snippet(ir.files, state.file, af.line)),
                        ],
                    )
                )
    return findings


def _check_duplicate_mutable_accounts(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for s in ir.accounts_structs.values():
        bodies = _instruction_bodies(ir, s.name)
        mut_typed: Dict[str, List[Tuple[str, int, List[str]]]] = {}
        for f in s.fields:
            if f.is_mut and f.wrapper_type in {"Account", "InterfaceAccount", "AccountLoader"} and f.inner_type:
                mut_typed.setdefault(f.inner_type, []).append((f.name, f.line, f.constraints))
        for inner_type, items in mut_typed.items():
            if len(items) < 2:
                continue
            for idx in range(len(items)):
                for jdx in range(idx + 1, len(items)):
                    n1, l1, c1 = items[idx]
                    n2, l2, c2 = items[jdx]
                    if has_distinct_accounts_guard(n1, c1, n2, c2, bodies):
                        continue
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="SOL-004",
                            title=f"Duplicate mutable account aliasing possible (`{n1}` and `{n2}` of type `{inner_type}`)",
                            severity="high",
                            category="Account Aliasing / State Corruption",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"`{s.name}` accepts two mutable `{inner_type}` accounts (`{n1}`, `{n2}`) "
                                f"with no inequality check (`{n1}.key() != {n2}.key()`)."
                            ),
                            root_cause=(
                                "Anchor deserializes each `Account<'info, T>` independently into separate Rust copies. "
                                "If the caller passes the same account pubkey twice, writes to the second overwrite the first on serialization."
                            ),
                            attack_scenario=(
                                f"An attacker passes the same `{inner_type}` pubkey for both `{n1}` and `{n2}` "
                                f"(e.g., self-transfer), potentially duplicating balance credits or bypassing debits."
                            ),
                            recommendation=(
                                f"Add `#[account(mut, constraint = {n1}.key() != {n2}.key())]` in `{s.name}` "
                                f"or guard with `require_keys_neq!({n1}.key(), {n2}.key())`."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale=(
                                "Prove total balance conservation (`sum_before == sum_after`) across transfers "
                                "including distinct-account and edge-case inputs in Lean 4."
                            ),
                            evidence=[
                                EvidenceRef(s.file, l1, _snippet(ir.files, s.file, l1)),
                                EvidenceRef(s.file, l2, _snippet(ir.files, s.file, l2)),
                            ],
                        )
                    )
    return findings


def _check_pda_canonical_bump(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    # 1. Anchor seeds without bump
    for s in ir.accounts_structs.values():
        for f in s.fields:
            if f.has_seeds and not f.has_bump:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-005",
                        title=f"PDA `seeds` without `bump` constraint on `{f.name}` in `{s.name}`",
                        severity="high",
                        category="PDA Validation",
                        confidence="high",
                        source="static_analyzer",
                        summary=f"Account `{f.name}` specifies `seeds` without a `bump` constraint.",
                        root_cause="Without `bump`, Anchor cannot enforce canonical bump derivation for the PDA.",
                        attack_scenario="An attacker may derive or pass a non-canonical PDA bump to spoof or shadow state accounts.",
                        recommendation=f"Add `bump` (or `bump = {f.name}.bump`) to `#[account(seeds = ..., bump)]` on `{f.name}`.",
                        fv_recommendation="patch_only",
                        fv_rationale="Canonical bump checking is enforced directly by Anchor PDA constraints.",
                        evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                    )
                )
    # 2. Direct create_program_address calls
    for relpath, masked in ir.masked_files.items():
        for m in re.finditer(r"\bPubkey::create_program_address\s*\(|\bcreate_program_address\s*\(", masked):
            line = masked.count("\n", 0, m.start()) + 1
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-005",
                    title="Use of `create_program_address` instead of canonical `find_program_address`",
                    severity="high",
                    category="PDA Validation / Non-Canonical Bump",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"`create_program_address` called at `{relpath}:{line}` can accept non-canonical bump seeds.",
                    root_cause=(
                        "`create_program_address` validates only that the point is off-curve, not that the bump "
                        "is the highest valid (canonical) bump."
                    ),
                    attack_scenario=(
                        "If an attacker supplies an unvalidated bump parameter, they can create shadow PDAs "
                        "for the same user/mint seeds and bypass uniqueness assumptions."
                    ),
                    recommendation=(
                        "Use `Pubkey::find_program_address(seeds, program_id)` during initialization, store the "
                        "canonical bump on-chain, and validate against the stored bump on subsequent calls."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Use `find_program_address` / Anchor `bump` in Rust; document PDA uniqueness as an explicit boundary assumption in Lean.",
                    evidence=[EvidenceRef(relpath, line, _snippet(ir.files, relpath, line))],
                )
            )
    return findings


def _check_arbitrary_cpi(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for fn in ir.instructions:
        cpi_match = re.search(
            r"\b(invoke_signed|invoke|CpiContext::new_with_signer|CpiContext::new)\s*\(",
            fn.masked_body,
        )
        if not cpi_match or not fn.context_struct:
            continue
        struct = ir.accounts_structs.get(fn.context_struct)
        if not struct:
            continue
        raw_prog_fields = [
            f
            for f in struct.fields
            if f.wrapper_type in {"AccountInfo", "UncheckedAccount"}
            and not f.has_address
            and ("program" in f.name.lower() or f.name.lower() in PROGRAM_FIELD_HINTS)
        ]
        aliases = _account_aliases(fn.masked_body)
        req_eq_calls = _extract_macro_calls(fn.masked_body, "require_keys_eq")
        for pf in raw_prog_fields:
            pnames = list(dict.fromkeys([pf.name] + aliases.get(pf.name, [])))
            palt = "|".join(re.escape(n) for n in pnames)
            # Check if handler or constraint explicitly validates program key against a known ID
            checked_in_attr = any(
                re.search(r"(?<![!<>=])==(?!=)|check_id", c)
                and re.search(rf"\b{re.escape(pf.name)}\b", c)
                for c in pf.constraints
            )
            checked_in_body = bool(
                re.search(
                    rf"\b(?:{palt})\.key\s*\(\)\s*(?<![!<>=])==(?!=)|"
                    rf"(?<![!<>=])==(?!=)\s*(?:ctx\.accounts\.)?(?:{palt})\.key\s*\(\)|"
                    rf"check_id\s*\(\s*&?\s*(?:ctx\.accounts\.)?(?:{palt})\b",
                    fn.masked_body,
                )
                or any(
                    any(re.search(rf"\b(?:{palt})\b", arg) for arg in args[:2])
                    for args in req_eq_calls
                )
            )
            if checked_in_attr or checked_in_body:
                continue
            cpi_line = _body_line(fn, cpi_match.start())
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-006",
                    title=f"Arbitrary CPI via unverified program account `{pf.name}` in `{fn.name}`",
                    severity="critical",
                    category="Cross-Program Invocation (CPI)",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Instruction `{fn.name}` executes `{cpi_match.group(1)}` while `{pf.name}` is an "
                        f"unconstrained `{pf.raw_type}`."
                    ),
                    root_cause=(
                        "Passing an unvalidated `AccountInfo` as a CPI target allows the caller to substitute "
                        "an arbitrary malicious program ID."
                    ),
                    attack_scenario=(
                        f"An attacker supplies a malicious program in `{pf.name}` that mimics success (or abuses "
                        f"PDA signer privileges under `invoke_signed`) without transferring tokens or enforcing invariants."
                    ),
                    recommendation=(
                        f"Type `{pf.name}` as `Program<'info, Token>` (or `Interface<'info, TokenInterface>` / "
                        f"`#[account(address = expected_program::ID)]`)."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Pin CPI program IDs via Anchor's `Program<'info, T>` or `address =` constraint.",
                    evidence=[
                        EvidenceRef(struct.file, pf.line, _snippet(ir.files, struct.file, pf.line)),
                        EvidenceRef(fn.file, cpi_line, _snippet(ir.files, fn.file, cpi_line)),
                    ],
                )
            )
    return findings


def _check_init_if_needed(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for s in ir.accounts_structs.values():
        bodies = _instruction_bodies(ir, s.name)
        for f in s.fields:
            if not f.is_init_if_needed:
                continue
            if re.search(r"is_initialized|Pubkey::default\s*\(\)", bodies):
                continue
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-007",
                    title=f"`init_if_needed` on `{f.name}` in `{s.name}` without re-initialization guard",
                    severity="medium",
                    category="Account Lifecycle / Re-initialization",
                    confidence="medium",
                    source="static_analyzer",
                    summary=f"`{f.name}` uses `init_if_needed` without an explicit initialized-state guard in the handler.",
                    root_cause="`init_if_needed` succeeds on already-initialized accounts, allowing callers to overwrite fields if not guarded.",
                    attack_scenario="An attacker invokes the initialization handler a second time to reset `authority` or accounting balances.",
                    recommendation="Prefer `init` on dedicated creation instructions, or explicitly check `require!(!account.is_initialized, ...)`.",
                    fv_recommendation="verify_in_lean",
                    fv_rationale="Model account lifecycle transitions (`Uninitialized -> Initialized`) in Lean 4 to prove immutability of authority after init.",
                    evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                )
            )
    return findings


ARITH_BINOP_RE = re.compile(
    r"(?<!\.)([A-Za-z_][A-Za-z0-9_.]*|\))\s*(\+=|-=|\*=|/=|\+|-|\*|/)\s*([A-Za-z0-9_][A-Za-z0-9_.]*|\()"
)


_ARITH_IGNORED_LHS = frozenset({
    "return",
    "let",
    "const",
    "type",
    "pub",
    "fn",
    "use",
    "mod",
    "if",
    "else",
    "match",
    "as",
    "mut",
    "ref",
    "in",
    "unsafe",
    "move",
    "where",
    "while",
    "for",
})

_SIZE_HELPER_FN_NAMES = frozenset({
    "size",
    "space",
    "packed_len",
    "serialized_size",
    "account_size",
    "calc_size",
    "realloc_if_needed",
})

_LAYOUT_EXPR_RE = re.compile(
    r"\b(?:INIT_SPACE|DISCRIMINATOR\.len|TLV_HEADER_LEN|TLV_START_INDEX|BASE_LEN|"
    r"IX_HEADER_SIZE|NUM_ENTRIES_SIZE|ENTRY_SIZE|expected_data(?:_len)?|expected_accounts|bound_count)\b|"
    r"Vec::with_capacity\s*\("
)

_LOG_LINE_RE = re.compile(r"^\s*(?:msg|println|eprintln|format|debug_assert|debug_assert_eq|emit)!\s*\(")


def _is_guarded_subtraction(lhs: str, rhs: str, lines: Sequence[str], idx: int) -> bool:
    """Return True if `lhs - rhs` is guarded by an explicit `lhs < rhs` / `lhs >= rhs` check."""
    le = re.escape(lhs)
    re_rhs = re.escape(rhs)
    cur = lines[idx]
    # Same-line short-circuit guard: `offset < CONST || ... (offset - CONST)` or `offset >= CONST && ...`
    if re.search(rf"\b{le}\s*(?:<|<=)\s*{re_rhs}\b[^;\n]*\|\||\b{le}\s*(?:>=|>)\s*{re_rhs}\b[^;\n]*&&", cur):
        return True
    # Preceding lines early-return guard: `if index < self.static_accounts.len() { return ...; }`
    window = "\n".join(lines[max(0, idx - 6) : idx])
    if re.search(rf"\bif\s+{le}\s*(?:<|<=)\s*{re_rhs}\b", window) and re.search(r"\breturn\b|\bErr\s*\(|\bfalse\b", window):
        return True
    return False


def _check_unchecked_arithmetic(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    has_release_checks = any(c.has_release_overflow_checks for c in ir.cargo_summaries)
    for fn in ir.functions:
        if not (fn.is_instruction or fn.is_pure_math or "Result" in fn.return_type):
            continue
        if fn.name in _SIZE_HELPER_FN_NAMES and not fn.is_instruction:
            continue
        is_library_file = ir.file_crate_kinds.get(fn.file) == "library"
        lines = fn.masked_body.splitlines()
        orig_lines = fn.body.splitlines()
        body_start = fn.body_start_line if fn.body_start_line > 0 else (fn.end_line - fn.masked_body.count("\n"))
        found_lines: List[Tuple[int, str]] = []
        for idx, mline in enumerate(lines):
            # Skip pure logging/formatting lines
            if _LOG_LINE_RE.match(mline):
                continue
            # Ignore range expressions like 1..=100, arrow ->, attributes, raw pointers `*mut`/`*const`, unary derefs
            cleaned = re.sub(r"->", "  ", mline)
            cleaned = re.sub(r"\.\.=?", "  ", cleaned)
            cleaned = re.sub(r"#\[[^\]]*\]", "", cleaned)
            cleaned = re.sub(r"\*\s*(?:mut|const)\b", "  ", cleaned)
            cleaned = re.sub(r"&\s*(?:mut\s+)?\*+", "  ", cleaned)
            cleaned = re.sub(r"(?<![A-Za-z0-9_.)])\*+\s*(?=[A-Za-z_(])", "  ", cleaned)
            if "checked_" in cleaned or "saturating_" in cleaned:
                continue
            match = ARITH_BINOP_RE.search(cleaned)
            if not match:
                continue
            lhs, op, rhs = match.group(1), match.group(2), match.group(3)
            # Ignore Rust keywords or negative literal signs after return/comma
            if lhs in _ARITH_IGNORED_LHS:
                continue
            if op == "-" and rhs.isdigit() and lhs in {"", "return"}:
                continue
            # Division by a non-zero integer constant literal >= 2 (or LAMPORTS_PER_SOL) on unsigned values
            # cannot overflow or divide by zero (keep if rhs is 0 or a variable)
            if op == "/" and (
                (rhs.isdigit() and int(rhs) >= 2 and not re.search(r"\bi(?:8|16|32|64|128|size)\b", mline))
                or rhs == "LAMPORTS_PER_SOL"
            ):
                # Only skip if there's no OTHER unchecked arithmetic operator on this line
                rest_line = cleaned[: match.start()] + " " + cleaned[match.end() :]
                if not ARITH_BINOP_RE.search(rest_line):
                    continue
            # Skip pure account/buffer layout sizing expressions (INIT_SPACE, DISCRIMINATOR.len(), TLV constants, Vec::with_capacity)
            if _LAYOUT_EXPR_RE.search(mline):
                continue
            # Skip library-only low-level buffer/pointer/TLV/loop-index arithmetic (keep financial math!)
            if is_library_file and (
                re.search(r"\b(?:data_len|buffer_len|tail_len|offset|size_of)\b", mline)
                or (op == "+=" and rhs == "1" and lhs in {"i", "j", "k", "idx", "index"})
            ):
                continue
            # Skip bounds-guarded subtraction (`if index < len { return ... } let index = index - len;`)
            if op == "-" and _is_guarded_subtraction(lhs, rhs, lines, idx):
                continue
            abs_line = body_start + idx
            snippet = orig_lines[idx].strip() if idx < len(orig_lines) else ""
            found_lines.append((abs_line, snippet))
        if found_lines:
            severity = "medium" if has_release_checks else "high"
            ev = [EvidenceRef(fn.file, ln, snip) for ln, snip in found_lines[:3]]
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-008",
                    title=f"Unchecked arithmetic in `{fn.name}`",
                    severity=severity,
                    category="Arithmetic Safety",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Function `{fn.name}` performs raw arithmetic ({len(found_lines)} occurrence(s)) "
                        f"without `checked_*` / `saturating_*`."
                    ),
                    root_cause=(
                        "In Rust release/BPF builds, raw integer arithmetic wraps silently on overflow/underflow "
                        "unless `overflow-checks = true` is configured (and even then panics instead of returning a typed error)."
                    ),
                    attack_scenario=(
                        "An attacker supplies extreme deposit/withdraw/fee amounts to trigger silent wraparound "
                        "(e.g., underflowing a balance to `u64::MAX`) or division by zero."
                    ),
                    recommendation=(
                        "Replace raw `+`, `-`, `*`, `/` with `checked_add`, `checked_sub`, `checked_mul`, `checked_div` "
                        "returning a custom Anchor error, and enable `overflow-checks = true` in `[profile.release]`."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "High-ROI Lean 4 target: prove bounds preservation, non-overflow over all `u64`/`u128` inputs, "
                        "and protocol-favorable rounding direction."
                    ),
                    evidence=ev,
                )
            )
    return findings


def _check_cargo_overflow_checks(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for cargo in ir.cargo_summaries:
        # Pure library/SDK crates, CLI/client crates, and virtual workspace roots are not compiled as on-chain SBF programs
        if cargo.crate_kind in {"library", "cli_client", "workspace_root"} and not cargo.is_program_crate:
            continue
        if not (cargo.is_program_crate or cargo.uses_anchor or cargo.uses_solana_program or cargo.has_release_section):
            continue
        if cargo.has_release_overflow_checks:
            continue
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-009",
                title=f"Missing `overflow-checks = true` in `[profile.release]` ({cargo.file})",
                severity="medium",
                category="Build Hardening / Arithmetic Safety",
                confidence="high",
                source="static_analyzer",
                summary=f"`{cargo.file}` does not enable `overflow-checks = true` under `[profile.release]`.",
                root_cause="Solana SBF/BPF programs are compiled in release mode, where Rust disables integer overflow traps by default.",
                attack_scenario="Any overlooked unchecked `+`, `-`, or `*` silently wraps modulo 2^N in production.",
                recommendation="Add `[profile.release]\noverflow-checks = true` to workspace `Cargo.toml`.",
                fv_recommendation="patch_only",
                fv_rationale="Build-profile hardening in `Cargo.toml`; pair with Lean 4 arithmetic proofs on core math.",
                evidence=[EvidenceRef(cargo.file, cargo.release_line, "[profile.release]")],
            )
        )
    return findings


CAST_RE = re.compile(r"\bas\s+(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)\b")
_INT_INFO: Dict[str, Tuple[bool, int]] = {
    "u8": (False, 8),
    "u16": (False, 16),
    "u32": (False, 32),
    "u64": (False, 64),
    "usize": (False, 64),
    "u128": (False, 128),
    "i8": (True, 8),
    "i16": (True, 16),
    "i32": (True, 32),
    "i64": (True, 64),
    "isize": (True, 64),
    "i128": (True, 128),
}
_KNOWN_U8_NAMES = frozenset({"bump", "decimals"})


def _crate_type_index(ir: ProgramIR) -> Tuple[Dict[str, str], Dict[str, str], Dict[str, str]]:
    """Index unambiguous struct field types, local `enum` repr types, and function integer return types."""
    cached = getattr(ir, "_det_type_index_cache", None)
    if cached is not None:
        return cached

    enum_reprs: Dict[str, str] = {}
    field_types: Dict[str, Optional[str]] = {}
    fn_ret_types: Dict[str, Optional[str]] = {}

    # 1. Index local enums (and any #[repr(u8/u16/u32/u64)] attribute)
    enum_re = re.compile(r"\b(?:pub(?:\s*\([^)]*\))?\s+)?enum\s+([A-Z][A-Za-z0-9_]*)\b")
    for masked in ir.masked_files.values():
        for m in enum_re.finditer(masked):
            ename = m.group(1)
            header = masked[max(0, m.start() - 180) : m.start()]
            rm = re.search(r"#\[\s*repr\s*\(\s*(u8|u16|u32|u64|usize|i8|i16|i32|i64)\s*\)\s*\]", header)
            enum_reprs[ename] = rm.group(1) if rm else "u8"

    # 2. Index struct fields across all Rust files (covers non-Anchor structs like SPL StakePool/Fee/BigVec)
    struct_re = re.compile(r"\b(?:pub(?:\s*\([^)]*\))?\s+)?struct\s+[A-Z][A-Za-z0-9_]*[^{;]*\{")
    field_re = re.compile(
        r"\b(?:pub(?:\s*\([^)]*\))?\s+)?([a-z_][A-Za-z0-9_]*)\s*:\s*"
        r"(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|bool|(?:[A-Za-z0-9_]+::)*([A-Z][A-Za-z0-9_]*))\s*,"
    )
    for masked in ir.masked_files.values():
        for sm in struct_re.finditer(masked):
            open_idx = sm.end() - 1
            depth = 0
            close_idx = -1
            for idx in range(open_idx, len(masked)):
                if masked[idx] == "{":
                    depth += 1
                elif masked[idx] == "}":
                    depth -= 1
                    if depth == 0:
                        close_idx = idx
                        break
            if close_idx == -1:
                continue
            sbody = masked[open_idx + 1 : close_idx]
            for fm in field_re.finditer(sbody):
                fname, ftype, enum_cand = fm.group(1), fm.group(2), fm.group(3)
                norm_t: Optional[str] = None
                if ftype in _INT_INFO:
                    norm_t = ftype
                elif ftype == "bool":
                    norm_t = "u8"
                elif enum_cand and enum_cand in enum_reprs:
                    norm_t = enum_reprs[enum_cand]
                if norm_t is None:
                    continue
                key = f".{fname}"
                if key not in field_types:
                    field_types[key] = norm_t
                elif field_types[key] != norm_t:
                    field_types[key] = None  # Ambiguous across structs

    # 3. Index function return integer types (including `Result<T, E>` / `Option<T>`)
    int_ret_re = re.compile(
        r"^(?:(?:core::result::|std::result::)?Result\s*<\s*|(?:core::option::|std::option::)?Option\s*<\s*)?"
        r"(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|bool)\b"
    )
    for fn in ir.functions:
        rt = fn.return_type.strip()
        m_rt = int_ret_re.match(rt)
        if not m_rt:
            continue
        norm_rt = "u8" if m_rt.group(1) == "bool" else m_rt.group(1)
        if fn.name not in fn_ret_types:
            fn_ret_types[fn.name] = norm_rt
        elif fn_ret_types[fn.name] != norm_rt:
            fn_ret_types[fn.name] = None

    clean_fields = {k: v for k, v in field_types.items() if v is not None}
    clean_fns = {k: v for k, v in fn_ret_types.items() if v is not None}
    result = (clean_fields, enum_reprs, clean_fns)
    setattr(ir, "_det_type_index_cache", result)
    return result


def _infer_fn_var_types(ir: ProgramIR, fn: FunctionItem) -> Dict[str, str]:
    struct_fields, enum_reprs, fn_ret_types = _crate_type_index(ir)
    types: Dict[str, str] = dict(struct_fields)
    for fn_name, rt in fn_ret_types.items():
        types[f"fn:{fn_name}"] = rt

    # Parameter annotations: `name: u64`, `name: bool`, `name: SomeEnum`
    for m in re.finditer(
        r"\b([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(?:&?\s*(?:mut\s+)?)?"
        r"(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|bool|(?:[A-Za-z0-9_]+::)*([A-Z][A-Za-z0-9_]*))\b",
        fn.params,
    ):
        pname, ptype, enum_cand = m.group(1), m.group(2), m.group(3)
        if ptype in _INT_INFO:
            types[pname] = ptype
        elif ptype == "bool":
            types[pname] = "u8"
        elif enum_cand and enum_cand in enum_reprs:
            types[pname] = enum_reprs[enum_cand]

    # Local let annotations: `let x: u128 = ...`
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:\s*"
        r"(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|bool)\b",
        fn.masked_body,
    ):
        types[m.group(1)] = "u8" if m.group(2) == "bool" else m.group(2)

    # Local assignments from `u128::from(...)` / `u32::from_le_bytes(...)` / `u32::try_from_slice(...)` / `i64::try_from(...)`
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*"
        r"(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)::(?:from|try_from|try_from_slice|from_le_bytes|from_be_bytes|from_ne_bytes)\b",
        fn.masked_body,
    ):
        types.setdefault(m.group(1), m.group(2))
    # Local assignments from `.len()` or `size_of::<...>()` -> `usize`
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*[^;\n]*(?:\.len\s*\(\s*\)|\bsize_of\s*::\s*<[^>]+>\s*\(\s*\))",
        fn.masked_body,
    ):
        types.setdefault(m.group(1), "usize")
    # Local assignments from `let x = expr.method(...)` where crate method has unambiguous integer return type
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*[^;\n]*\.([a-z_][A-Za-z0-9_]*)\s*\(",
        fn.masked_body,
    ):
        rt = types.get(f"fn:{m.group(2)}")
        if rt:
            types.setdefault(m.group(1), rt)
    # Local assignments from `let x = ...field;` where RHS accesses known struct field
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*[^;\n]*\.([a-z_][A-Za-z0-9_]*)\s*;",
        fn.masked_body,
    ):
        ft = types.get(f".{m.group(2)}")
        if ft:
            types.setdefault(m.group(1), ft)
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=\s*ctx\.bumps\.[A-Za-z_][A-Za-z0-9_]*\b",
        fn.masked_body,
    ):
        types[m.group(1)] = "u8"
    # StateStruct field types (field_name -> int type when unambiguous)
    for st in ir.state_structs.values():
        for sf in st.fields:
            ft = sf.raw_type.strip()
            if ft in _INT_INFO:
                types.setdefault(f".{sf.name}", ft)
            elif ft == "bool":
                types.setdefault(f".{sf.name}", "u8")
    return types


def _is_lossless_cast(
    prefix: str,
    dst_type: str,
    var_types: Dict[str, str],
    preceding_body: str = "",
) -> bool:
    """Return True iff the cast expression immediately preceding `as <dst_type>` is provably lossless widening."""
    dst_signed, dst_bits = _INT_INFO[dst_type]
    lhs = prefix.rstrip()

    # Pointer-to-address & uppercase size/address constant casts (`*const _ as u64`, `as_ptr() as usize`, `MAX_HEAP_LENGTH as usize`)
    if not dst_signed and dst_bits >= 64:
        if re.search(
            r"\*\s*(?:const|mut)\s+[^,;]+$|\.(?:as_ptr|as_mut_ptr)\s*\(\s*\)$|"
            r"\b[A-Z][A-Z0-9_]*(?:ADDRESS|LENGTH|LEN|SIZE|OFFSET|CAPACITY)\b$",
            lhs,
        ):
            return True

    # Strip trailing unmatched closing parens wrapping a simple expression e.g. `(bump)` or `*(... as *const u64)`
    if lhs.endswith(")"):
        # Check dereferenced typed pointer `*(... as *const u64)` -> src_type = u64
        deref_ptr_m = re.search(
            r"\*\s*\([^()]*\bas\s+\*(?:const|mut)\s+(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)\s*\)$",
            lhs,
        )
        if deref_ptr_m:
            src_signed, src_bits = _INT_INFO[deref_ptr_m.group(1)]
            if not src_signed and not dst_signed:
                return src_bits <= dst_bits
            if src_signed and dst_signed:
                return src_bits <= dst_bits
            if not src_signed and dst_signed:
                return src_bits < dst_bits
            return False

        # Check `*.len()` -> `usize` (64-bit unsigned on Solana SBF/BPF)
        if re.search(r"\.len\s*\(\s*\)$", lhs):
            if not dst_signed and dst_bits >= 64:
                return True
            if dst_signed and dst_bits > 64:
                return True

        # Check `size_of::<T>()` / `align_of::<T>()` -> fits in u32/u64/usize/u128
        if re.search(r"\b(?:size_of|align_of)\s*::\s*<[^>]+>\s*\(\s*\)$", lhs):
            if not dst_signed and dst_bits >= 32:
                return True

        # Check `u16::from_le_bytes(...)` / `u32::from_le_bytes(...)` / `u64::from_le_bytes(...)` etc.
        depth = 0
        open_idx = -1
        for idx in range(len(lhs) - 1, -1, -1):
            if lhs[idx] == ")":
                depth += 1
            elif lhs[idx] == "(":
                depth -= 1
                if depth == 0:
                    open_idx = idx
                    break
        if open_idx != -1:
            before_call = lhs[:open_idx].rstrip()
            from_bytes_m = re.search(
                r"\b(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)::"
                r"(?:from_le_bytes|from_be_bytes|from_ne_bytes|from)$",
                before_call,
            )
            if from_bytes_m:
                src_signed, src_bits = _INT_INFO[from_bytes_m.group(1)]
                if not src_signed and not dst_signed:
                    return src_bits <= dst_bits
                if src_signed and dst_signed:
                    return src_bits <= dst_bits
                if not src_signed and dst_signed:
                    return src_bits < dst_bits
                return False
            # `cmp::min`/`cmp::max` on unsigned values whose known argument type widens losslessly
            if re.search(r"(?:^|::)(?:min|max)$", before_call) and not dst_signed:
                inner_cmp = lhs[open_idx + 1 : -1]
                cmp_idents = re.findall(r"\b([a-z_][A-Za-z0-9_]*)\b", inner_cmp)
                cmp_types = [var_types[cid] for cid in cmp_idents if cid in var_types and var_types[cid] in _INT_INFO]
                if cmp_types and all(
                    (not _INT_INFO[t][0]) and (_INT_INFO[t][1] <= dst_bits) for t in cmp_types
                ):
                    return True
            # Known crate function/method return type (e.g. `self.load_current_index() as i64`)
            fn_call_m = re.search(r"(?:^|[^A-Za-z0-9_])([a-z_][A-Za-z0-9_]*)$", before_call)
            if fn_call_m:
                ret_t = var_types.get(f"fn:{fn_call_m.group(1)}")
                if ret_t in _INT_INFO:
                    src_signed, src_bits = _INT_INFO[ret_t]
                    if not src_signed and not dst_signed:
                        return src_bits <= dst_bits
                    if src_signed and dst_signed:
                        return src_bits <= dst_bits
                    if not src_signed and dst_signed:
                        return src_bits < dst_bits
                    return False
            # Otherwise unwrap parenthesized sub-expression `(expr)`
            if not before_call or before_call[-1] in " (,=[{!&|+-*/;":
                lhs = lhs[open_idx + 1 : -1].strip()
                # Re-check pointer casts inside parens like `(bytes.as_ptr() as usize)`
                if not dst_signed and dst_bits >= 64 and re.search(
                    r"\.(?:as_ptr|as_mut_ptr)\s*\(\s*\)$|\b[A-Z0-9_]*ADDRESS\b$",
                    lhs,
                ):
                    return True

    # Try-unwrapped function call e.g. `read_u32(data)? as usize`
    if lhs.endswith("?)"):
        pass
    elif lhs.endswith("?"):
        inner_q = lhs[:-1].rstrip()
        if inner_q.endswith(")"):
            return _is_lossless_cast(inner_q, dst_type, var_types)

    # C-like Enum variant cast: `ExtensionDiscriminator::CpiGuard as u8`, `StakeError::InsufficientDelegation as u32`
    if not dst_signed and re.search(r"\b[A-Z][A-Za-z0-9_]*::[A-Z][A-Za-z0-9_]*$", lhs):
        return True

    # Non-negative integer literal (e.g. `100 as u64`, `0 as u128`, `10u8 as u64`)
    lit_m = re.search(r"(?<![A-Za-z0-9_.-])(\d[\d_]*)(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)?$", lhs)
    if lit_m:
        # Check not preceded by unary minus
        before_lit = lhs[: lit_m.start()].rstrip()
        if not before_lit.endswith("-"):
            val = int(lit_m.group(1).replace("_", ""))
            max_val = (1 << (dst_bits - 1)) - 1 if dst_signed else (1 << dst_bits) - 1
            if val <= max_val:
                return True

    # Extract trailing identifier / field chain
    ident_m = re.search(r"([A-Za-z_][A-Za-z0-9_.]*)$", lhs)
    if not ident_m:
        return False
    token = ident_m.group(1)
    leaf = token.rsplit(".", 1)[-1]

    src_type = var_types.get(token) or var_types.get(f".{leaf}") or var_types.get(leaf)
    if src_type is None and leaf in _KNOWN_U8_NAMES:
        src_type = "u8"
    elif src_type is None and token.startswith("ctx.bumps."):
        src_type = "u8"
    elif src_type is None and leaf == "unix_timestamp":
        src_type = "i64"
    elif src_type is None and leaf == "slot":
        src_type = "u64"
    elif src_type is None and dst_type == "u128" and re.search(
        r"(?:^|_)(?:amount|amt|supply|lamports|balance|fee|num|denom|numerator|denominator|shares|tokens|liquidity|reserve|total)(?:$|_)",
        leaf,
        re.IGNORECASE,
    ):
        # Unsigned financial quantities widened to u128 are lossless
        src_type = "u64"

    if src_type is None:
        return False

    src_signed, src_bits = _INT_INFO[src_type]
    if not src_signed and not dst_signed:
        return src_bits <= dst_bits
    if src_signed and dst_signed:
        return src_bits <= dst_bits
    if not src_signed and dst_signed:
        return src_bits < dst_bits
    # Signed -> Unsigned is lossless ONLY if explicitly guarded non-negative immediately before (`if x < 0 { return ... }`)
    # and destination width >= source width
    if src_signed and not dst_signed and dst_bits >= src_bits and preceding_body:
        te = re.escape(leaf)
        if re.search(
            rf"\bif\s+{te}\s*<\s*0\b[^\{{\n]*\{{[^}}]*(?:\breturn\b|\bErr\s*\()|"
            rf"\brequire(?:_gte)?!\s*\([^;\n]*\b{te}\s*(?:>=|,)\s*0\b",
            preceding_body,
        ):
            return True
    return False


def _check_lossy_casts(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for fn in ir.functions:
        if not (fn.is_instruction or fn.is_pure_math or "Result" in fn.return_type):
            continue
        var_types = _infer_fn_var_types(ir, fn)
        hits: List[Tuple[int, str, str]] = []
        lines = fn.masked_body.splitlines()
        orig_lines = fn.body.splitlines()
        body_start = fn.body_start_line if fn.body_start_line > 0 else (fn.end_line - fn.masked_body.count("\n"))
        for idx, mline in enumerate(lines):
            for m in CAST_RE.finditer(mline):
                dst_type = m.group(1)
                prefix = mline[: m.start()]
                preceding = "\n".join(lines[max(0, idx - 8) : idx])
                if _is_lossless_cast(prefix, dst_type, var_types, preceding_body=preceding):
                    continue
                abs_line = body_start + idx
                snip = orig_lines[idx].strip() if idx < len(orig_lines) else ""
                hits.append((abs_line, dst_type, snip))
                break
        if hits:
            ev = [EvidenceRef(fn.file, ln, snip) for ln, _, snip in hits[:3]]
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-010",
                    title=f"Potentially lossy integer cast (`as {hits[0][1]}`) in `{fn.name}`",
                    severity="medium",
                    category="Arithmetic Safety / Truncation",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"`{fn.name}` casts an integer with `as {hits[0][1]}` instead of checked conversion.",
                    root_cause="Rust `as` integer casts silently truncate upper bits or wrap negative signed values (e.g., `u128 as u64`, `i64 as u128`) without returning an error.",
                    attack_scenario="A large intermediate `u128` result wraps modulo `2^64` (or a negative signed value wraps to a huge unsigned integer) when cast with `as`, letting an attacker pay near-zero tokens or mint excessive shares.",
                    recommendation=f"Replace `x as {hits[0][1]}` with `{hits[0][1]}::try_from(x).map_err(|_| ErrorCode::MathOverflow)?`.",
                    fv_recommendation="verify_in_lean",
                    fv_rationale="Prove in Lean 4 that intermediate `u128` calculations stay within `u64` bounds for all valid protocol states.",
                    evidence=ev,
                )
            )
    return findings


def _only_forwarded_to_context_new(body: str) -> bool:
    """Return True if every `remaining_accounts` occurrence in `body` is solely forwarded inside `Context::new(...)`."""
    ctx_spans: List[Tuple[int, int]] = []
    for cm in re.finditer(r"\bContext::new\s*\(", body):
        open_p = cm.end() - 1
        close_p = _find_matching_paren(body, open_p)
        if close_p != -1:
            ctx_spans.append((open_p, close_p))
    if not ctx_spans:
        return False
    matches = list(re.finditer(r"\bremaining_accounts\b", body))
    if not matches:
        return False
    return all(any(lo <= m.start() <= hi for lo, hi in ctx_spans) for m in matches)


def _check_remaining_accounts(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for fn in ir.instructions:
        m = re.search(r"\bremaining_accounts\b", fn.masked_body)
        if not m:
            continue
        if re.search(r"\.owner\b|\.is_signer\b|Account::<|try_deserialize", fn.masked_body):
            continue
        if _only_forwarded_to_context_new(fn.masked_body):
            continue
        abs_line = _body_line(fn, m.start())
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-011",
                title=f"Unvalidated `remaining_accounts` in `{fn.name}`",
                severity="high",
                category="Account Validation",
                confidence="medium",
                source="static_analyzer",
                summary=f"Instruction `{fn.name}` reads `remaining_accounts` without visible owner/signer/type deserialization checks.",
                root_cause="Anchor performs zero automatic constraint or owner checks on `ctx.remaining_accounts`.",
                attack_scenario="An attacker injects arbitrary accounts into `remaining_accounts` to bypass accounting or trigger unintended state mutations.",
                recommendation="Explicitly verify `.owner`, discriminator (via `Account::try_from`), and expected keys for every element of `ctx.remaining_accounts`.",
                fv_recommendation="patch_only",
                fv_rationale="Validate remaining accounts explicitly at the Anchor entrypoint.",
                evidence=[EvidenceRef(fn.file, abs_line, _snippet(ir.files, fn.file, abs_line))],
            )
        )
    return findings


def _is_intentionally_deprecated_stub(ir: ProgramIR, fn: FunctionItem) -> bool:
    """Return True if an instruction is an intentional deprecated/disabled tombstone stub."""
    if (fn.context_struct or "").lower() in {"deprecated", "disabled", "removed"}:
        return True
    if re.search(r"\b[A-Za-z0-9_]*(?:Deprecated|Unsupported|Disabled|Removed)\b", fn.masked_body):
        return True
    masked = ir.masked_files.get(fn.file, "")
    if masked:
        lines = masked.splitlines()
        header = "\n".join(lines[max(0, fn.start_line - 5) : max(0, fn.start_line - 1)])
        if re.search(r"#\[\s*deprecated\b", header):
            return True
    return False


def _check_vacuous_instructions(ir: ProgramIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    for fn in ir.instructions:
        if "Result" not in fn.return_type:
            continue
        if _is_intentionally_deprecated_stub(ir, fn):
            continue
        body = fn.masked_body
        has_ok = bool(re.search(r"\bOk\s*\(", body)) or has_tail_return_expr(body)
        has_err = bool(re.search(r"\bErr\s*\(|err!\s*\(", body))
        has_require_false = bool(re.search(r"\brequire!\s*\(\s*false\b", body))
        # Empty/inverted inclusive range e.g. (100..=1).contains(...)
        inverted_range = None
        for rm in re.finditer(r"\(\s*(\d+)\s*\.\.=\s*(\d+)\s*\)\.contains\b", body):
            if int(rm.group(1)) > int(rm.group(2)):
                inverted_range = rm
                break

        if (has_err and not has_ok) or has_require_false or inverted_range is not None:
            reason = (
                "an inverted range guard that can never be satisfied"
                if inverted_range is not None
                else ("an unconditional `require!(false, ...)`" if has_require_false else "no `Ok(...)` return path")
            )
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-012",
                    title=f"Vacuous / unreachable success path in instruction `{fn.name}`",
                    severity="high",
                    category="Liveness / Vacuous Security Guard",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"Instruction `{fn.name}` appears unable to ever succeed due to {reason}.",
                    root_cause=(
                        "Any safety property conditioned on successful execution (e.g., 'if withdraw succeeds, caller is owner') "
                        "holds vacuously while legitimate users are permanently denied service."
                    ),
                    attack_scenario="Protocol funds or configuration updates are permanently deadlocked; eligible users can never execute the promised operation.",
                    recommendation=f"Restore the valid `Ok(())` execution path in `{fn.name}` and pair authorization checks with an explicit liveness/progress test.",
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "Signature LEAN CAT target: prove BOTH authorization safety AND an existential/progress "
                        "theorem showing an eligible request succeeds (ruling out vacuous proofs)."
                    ),
                    evidence=[EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line))],
                )
            )
    return findings


def run_static_detectors(ir: ProgramIR) -> List[AuditFinding]:
    """Run all deterministic Solana/Anchor vulnerability detectors and assign stable IDs."""
    raw: List[AuditFinding] = []
    raw.extend(_check_missing_signer(ir))
    raw.extend(_check_missing_authority_binding(ir))
    raw.extend(_check_arbitrary_cpi(ir))
    raw.extend(_check_duplicate_mutable_accounts(ir))
    raw.extend(_check_pda_canonical_bump(ir))
    raw.extend(_check_unchecked_account_info(ir))
    raw.extend(_check_remaining_accounts(ir))
    raw.extend(_check_unchecked_arithmetic(ir))
    raw.extend(_check_vacuous_instructions(ir))
    raw.extend(_check_init_if_needed(ir))
    raw.extend(_check_lossy_casts(ir))
    raw.extend(_check_cargo_overflow_checks(ir))

    raw.sort(
        key=lambda f: (
            SEVERITY_ORDER.get(f.severity, 9),
            f.rule_id,
            f.evidence[0].file if f.evidence else "",
            f.evidence[0].line if f.evidence else 0,
        )
    )
    for idx, finding in enumerate(raw, 1):
        finding.id = f"LC-{idx:03d}"
    return raw
