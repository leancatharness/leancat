"""Deep Solana, Anchor, and DeFi vulnerability detectors (SOL-013 through SOL-025)."""
from __future__ import annotations

import re
from typing import Dict, List, Optional, Set, Tuple

from leancat.analyze.detectors import AuditFinding, EvidenceRef, SEVERITY_ORDER, _fn_impl_struct_name
from leancat.analyze.rust_parser import AccountField, AccountsStruct, FunctionItem, ProgramIR, StateStruct

PAUSE_FIELD_NAMES = frozenset({
    "paused",
    "is_paused",
    "frozen",
    "is_frozen",
    "emergency_stop",
    "is_emergency_stopped",
    "halted",
    "is_halted",
})

SYSVAR_NAME_RE = re.compile(
    r"(?:^|_)(?:clock|rent|instructions|sysvar|slot_hashes|epoch_schedule|stake_history|recent_blockhashes|ix_sysvar)(?:$|_)",
    re.IGNORECASE,
)
SYSVAR_NON_SYSVAR_HINTS = (
    "payer",
    "recipient",
    "destination",
    "receiver",
    "refund",
    "treasury",
    "vault",
    "collector",
    "beneficiary",
    "fee",
    "wallet",
)

USER_STATE_HINTS = frozenset({
    "user",
    "position",
    "stake",
    "staker",
    "depositor",
    "profile",
    "ledger",
    "balance",
    "ticket",
    "order",
    "receipt",
    "member",
    "borrower",
    "lender",
    "claimer",
    "player",
    "trader",
    "wallet",
    "account_state",
    "user_account",
    "user_state",
    "user_vault",
    "user_pool",
})

SINGLETON_STATE_HINTS = frozenset({
    "config",
    "global",
    "protocol",
    "factory",
    "registry",
    "admin",
    "treasury",
    "escrow",
    "state",
    "authority",
    "program_state",
    "global_state",
})

CPI_CALL_RE = re.compile(
    r"\b(?:invoke_signed|invoke|"
    r"(?:anchor_spl::)?(?:token|token_2022|token_interface|spl_token|spl_token_2022)::"
    r"(?:transfer_checked|transfer|mint_to|burn|close_account|approve|revoke|set_authority|sync_native))\s*\("
)

TOKEN_CPI_RE = re.compile(
    r"\b(?:anchor_spl::)?(?:token|token_2022|token_interface|spl_token|spl_token_2022)::"
    r"(?:transfer_checked|transfer|mint_to|burn|close_account|approve|revoke|set_authority|sync_native)\s*\("
)

TOKEN_2022_TRANSFER_RE = re.compile(
    r"\b(?:(?:anchor_spl::)?(?:token_interface|token_2022|spl_token_2022)::(?:transfer_checked|transfer)|"
    r"transfer_checked)\s*\("
)

SLIPPAGE_HANDLER_RE = re.compile(
    r"(?:^|_)(?:swap|redeem|withdraw_liquidity|deposit_liquidity|add_liquidity|remove_liquidity|exchange|trade)(?:$|_)",
    re.IGNORECASE,
)

SLIPPAGE_PARAM_RE = re.compile(
    r"\b(min_out|max_in|min_amount_out|max_amount_in|minimum_amount_out|maximum_amount_in|"
    r"min_shares|max_shares|min_lp|max_lp|min_out_amount|max_in_amount|min_received|min_return|"
    r"max_cost|min_assets|max_assets|min_token_[a-z0-9_]+|max_token_[a-z0-9_]+|"
    r"sqrt_price_limit(?:_x64)?|price_limit|limit_price|min_a|min_b|max_a|max_b|slippage(?:_bps)?)\b",
    re.IGNORECASE,
)

AUTH_TRANSFER_HANDLER_RE = re.compile(
    r"(?:^|_)(?:set_authority|transfer_authority|update_authority|change_authority|"
    r"transfer_ownership|set_owner|update_owner|change_owner|"
    r"set_admin|transfer_admin|update_admin|change_admin)(?:$|_)",
    re.IGNORECASE,
)

ACCEPT_AUTH_HANDLER_RE = re.compile(
    r"(?:^|_)(?:accept|claim|confirm|complete|finalize)_(?:authority|ownership|owner|admin)(?:$|_)",
    re.IGNORECASE,
)

INIT_HANDLER_RE = re.compile(r"(?:^(?:init|initialize|create|new)(?:$|_)|(?:^|_)(?:init|initialize)$)", re.IGNORECASE)

PAUSE_MGMT_HANDLER_RE = re.compile(
    r"(?:^|_)(?:pause|unpause|set_pause|set_paused|toggle_pause|freeze|unfreeze|"
    r"set_frozen|emergency_stop|halt|unhalt|resume|set_emergency|emergency_withdraw|rescue)(?:$|_)",
    re.IGNORECASE,
)

AUTH_MGMT_HANDLER_RE = re.compile(
    r"(?:^|_)(?:set|transfer|propose|nominate|accept|claim|confirm|update|change|renounce)_"
    r"(?:pending_)?(?:authority|ownership|owner|admin|governor)(?:$|_)",
    re.IGNORECASE,
)

ORACLE_INDICATOR_RE = re.compile(
    r"\b(?:get_price_unchecked|get_price_no_older_than|load_price_feed_from_account_info|"
    r"price_message|PriceUpdateV2|PriceFeed|AggregatorAccountData|PullFeedAccountData)\b"
)

ORACLE_FIELD_ACCESS_RE = re.compile(
    r"\b(?:price_feed|pyth_feed|oracle_feed|oracle_account|price_update|switchboard_feed)\b"
    r"[^\n;]*\.(?:get_price|price|get_result|latest_confirmed_round|try_borrow_data|load)"
)


def _snippet(files: Dict[str, str], relpath: str, line: int) -> str:
    lines = files.get(relpath, "").splitlines()
    if 1 <= line <= len(lines):
        return lines[line - 1].strip()
    return ""


def _body_line(fn: FunctionItem, offset: int) -> int:
    """Compute exact 1-based line number for a character offset inside fn.masked_body."""
    body_start_line = fn.body_start_line if fn.body_start_line > 0 else (fn.end_line - fn.masked_body.count("\n"))
    return body_start_line + fn.masked_body.count("\n", 0, offset)


def _linked_instructions(ir: ProgramIR, struct_name: str) -> List[FunctionItem]:
    return [fn for fn in ir.instructions if fn.context_struct == struct_name]


def _instruction_bodies(ir: ProgramIR, struct_name: str) -> str:
    return "\n".join(fn.masked_body for fn in _linked_instructions(ir, struct_name))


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


def _is_token_account(field: AccountField) -> bool:
    if field.wrapper_type not in {"Account", "InterfaceAccount"}:
        return False
    inner = (field.inner_type or "").strip()
    return inner == "TokenAccount" or inner.endswith("::TokenAccount")


def _is_mint_account(field: AccountField) -> bool:
    if field.wrapper_type not in {"Account", "InterfaceAccount"}:
        return False
    inner = (field.inner_type or "").strip()
    return inner == "Mint" or inner.endswith("::Mint")


def _check_unsafe_account_closing(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-013: Manual lamport zeroing without zeroing data/discriminator or safe close."""
    findings: List[AuditFinding] = []
    lamport_zero_pats = (
        re.compile(
            r"(?:try_borrow_mut_lamports\s*\(\)\s*\??|lamports\s*\(\)\.borrow_mut\s*\(\)|"
            r"lamports\.borrow_mut\s*\(\))\s*=\s*0\b"
        ),
        re.compile(r"\*\*[^;\n]*lamports[^;\n]*=\s*0\b"),
        re.compile(r"\.sub_lamports\s*\(\s*[^)]*\.lamports\s*\(\)"),
    )
    for fn in ir.functions:
        if fn.is_pure_math:
            continue
        body = fn.masked_body
        hit = None
        for pat in lamport_zero_pats:
            hit = pat.search(body)
            if hit:
                break
        if hit is None and "close" in fn.name.lower():
            m_sub = re.search(r"\.sub_lamports\s*\(", body)
            if m_sub and re.search(r"\.add_lamports\s*\(", body):
                hit = m_sub
        if hit is None:
            continue

        # Check for safe closing mitigations
        has_closed_disc = bool(re.search(r"\bCLOSED_ACCOUNT_DISCRIMINATOR\b", body))
        has_anchor_close = bool(re.search(r"\.close\s*\(", body))
        has_data_mut = bool(
            re.search(r"(?:try_borrow_mut_data|data\.borrow_mut)\s*\(\)|\.realloc\s*\(\s*0\b", body)
        )
        has_data_wipe = bool(
            re.search(r"\.fill\s*\(\s*0\s*\)|\.assign\s*\(|copy_from_slice|0xff|255", body)
        )
        if has_closed_disc or has_anchor_close or (has_data_mut and has_data_wipe):
            continue

        line = _body_line(fn, hit.start())
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-013",
                title=f"Unsafe manual account closing / revival risk in `{fn.name}`",
                severity="high",
                category="Account Lifecycle / Account Revival",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{fn.name}` manually zeroes or drains account lamports without wiping data/discriminator "
                    f"or reassigning ownership to the System Program."
                ),
                root_cause=(
                    "Solana only garbage-collects zero-lamport accounts at the end of a transaction. "
                    "Draining lamports without zeroing data/writing `CLOSED_ACCOUNT_DISCRIMINATOR` and "
                    "reassigning owner leaves valid account bytes intact for subsequent instructions."
                ),
                attack_scenario=(
                    "An attacker bundles a refund transfer in the same transaction right after closing, "
                    "reviving the closed account with its prior state and replaying withdrawals or claims."
                ),
                recommendation=(
                    "Use Anchor's `#[account(mut, close = destination)]` constraint (or call `AccountsClose::close`), "
                    "or zero all account data, write `CLOSED_ACCOUNT_DISCRIMINATOR`, and call `assign(&system_program::ID)`."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Enforce safe closing directly via Anchor's `close = <dest>` constraint.",
                evidence=[EvidenceRef(fn.file, line, _snippet(ir.files, fn.file, line))],
            )
        )
    return findings


def _check_realloc_hazards(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-014: realloc::zero = false or realloc without explicit payer/size bound."""
    findings: List[AuditFinding] = []
    static_size_re = re.compile(
        r"^[0-9_\s+*()]+$|INIT_SPACE|::LEN\b|::SIZE\b|size_of\s*::"
    )
    size_check_re = re.compile(
        r"\b(?:MAX_|max_len|max_size|MAX_SIZE|MAX_LEN|MAX_REALLOC)\w*\b|"
        r"(?:<=|<)\s*(?:\d+|MAX_|max_)|require!\s*\([^)]*(?:<=|<)"
    )

    for s in ir.accounts_structs.values():
        bodies = _instruction_bodies(ir, s.name)
        for f in s.fields:
            if not f.has_realloc:
                continue
            attr_blob = "\n".join(f.raw_attrs)
            issues: List[str] = []
            if re.search(r"realloc::zero\s*=\s*false\b", attr_blob):
                issues.append("`realloc::zero = false` can expose stale bytes when growing accounts")
            if not re.search(r"realloc::payer\s*=", attr_blob):
                issues.append("missing explicit `realloc::payer = ...` constraint")

            m_expr = re.search(r"\brealloc\s*=\s*([^,\]]+)", attr_blob)
            if m_expr:
                expr = m_expr.group(1).strip()
                if not static_size_re.search(expr):
                    constraints_blob = " ".join(f.constraints)
                    if not (size_check_re.search(constraints_blob) or size_check_re.search(bodies)):
                        issues.append(f"dynamic realloc size `{expr}` lacks an explicit upper-bound check")

            if issues:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-014",
                        title=f"`realloc` hazard on `{f.name}` in `{s.name}`",
                        severity="medium",
                        category="Account Lifecycle / Realloc Safety",
                        confidence="high",
                        source="static_analyzer",
                        summary=f"Account `{f.name}` uses `realloc` with safety gap(s): {'; '.join(issues)}.",
                        root_cause=(
                            "Reallocating accounts with `realloc::zero = false` leaves stale heap/account bytes "
                            "visible on shrink-then-grow sequences, and unbounded or payer-less reallocations can "
                            "exhaust rent or fail unpredictably."
                        ),
                        attack_scenario=(
                            "An attacker shrinks and regrows an account to resurrect stale bytes or supplies an "
                            "unbounded size parameter to drain the payer's SOL or exceed Solana's 10 KiB realloc limit."
                        ),
                        recommendation=(
                            "Set `realloc::zero = true`, explicitly bind `realloc::payer = <signer>`, and enforce "
                            "an explicit upper size bound (`require!(new_size <= MAX_SIZE, ...)`)."
                        ),
                        fv_recommendation="patch_only",
                        fv_rationale="Enforce zero-initialization, payer binding, and size caps directly in Anchor attributes and handler guards.",
                        evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                    )
                )

    # Also check raw AccountInfo::realloc calls in function bodies
    for fn in ir.functions:
        if fn.is_pure_math:
            continue
        body = fn.masked_body
        m_false = re.search(r"\.realloc\s*\(\s*([^,\n]+),\s*false\s*\)", body)
        if m_false and m_false.group(1).strip() != "0":
            line = _body_line(fn, m_false.start())
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-014",
                    title=f"Raw `.realloc(..., false)` leaks stale bytes in `{fn.name}`",
                    severity="medium",
                    category="Account Lifecycle / Realloc Safety",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"`{fn.name}` calls `.realloc(..., false)` without zero-initializing newly allocated space.",
                    root_cause="Passing `zero_init = false` to `AccountInfo::realloc` retains previously written bytes.",
                    attack_scenario="Previously freed or shrunken fields can be re-read as valid data after regrowing the account.",
                    recommendation="Pass `true` (`acc.realloc(new_len, true)?`) and enforce an explicit maximum size and rent check.",
                    fv_recommendation="patch_only",
                    fv_rationale="Set `zero_init = true` and bound reallocation size directly in Rust.",
                    evidence=[EvidenceRef(fn.file, line, _snippet(ir.files, fn.file, line))],
                )
            )
            continue
        m_raw = re.search(r"\.realloc\s*\(\s*([^,\n]+),\s*true\s*\)", body)
        if m_raw:
            size_arg = m_raw.group(1).strip()
            if size_arg != "0" and not size_check_re.search(body):
                has_rent = bool(re.search(r"Rent::get|minimum_balance|lamports", body))
                if not has_rent:
                    line = _body_line(fn, m_raw.start())
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="SOL-014",
                            title=f"Raw `.realloc` without size or rent check in `{fn.name}`",
                            severity="medium",
                            category="Account Lifecycle / Realloc Safety",
                            confidence="medium",
                            source="static_analyzer",
                            summary=f"`{fn.name}` calls raw `.realloc` without an explicit max-size bound or rent-exemption check.",
                            root_cause="Raw `AccountInfo::realloc` does not verify rent exemption or application-level size caps.",
                            attack_scenario="Growing an account without topping up rent or capping length can leave it rent-violating or DoS callers.",
                            recommendation="Validate `new_len <= MAX_SIZE` and transfer sufficient lamports using `Rent::get()?.minimum_balance(new_len)`.",
                            fv_recommendation="patch_only",
                            fv_rationale="Enforce explicit length bounds and rent checks in the handler.",
                            evidence=[EvidenceRef(fn.file, line, _snippet(ir.files, fn.file, line))],
                        )
                    )
    return findings


def _check_unvalidated_sysvar(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-015: Sysvar passed as AccountInfo/UncheckedAccount without Sysvar<> or address =."""
    findings: List[AuditFinding] = []
    for s in ir.accounts_structs.values():
        bodies = _instruction_bodies(ir, s.name)
        for f in s.fields:
            if f.wrapper_type not in {"AccountInfo", "UncheckedAccount"}:
                continue
            if f.has_address:
                continue
            lname = f.name.lower()
            if not SYSVAR_NAME_RE.search(lname):
                continue
            if "sysvar" not in lname and any(h in lname for h in SYSVAR_NON_SYSVAR_HINTS):
                continue
            # Skip accounts explicitly used as `close = <field>` lamport recipients in the same struct
            is_close_target = any(
                bool(re.search(rf"\bclose\s*=\s*{re.escape(f.name)}\b", "\n".join(peer.raw_attrs)))
                for peer in s.fields
                if peer.name != f.name
            )
            if is_close_target:
                continue

            constraints_blob = " ".join(f.constraints)
            checked_in_constraint = bool(
                re.search(r"sysvar|::ID\b|::id\s*\(\)|check_id", constraints_blob, re.IGNORECASE)
            )
            checked_in_body = bool(
                re.search(
                    rf"\b{re.escape(f.name)}\.key\s*\(\)\s*==|"
                    rf"==\s*(?:ctx\.accounts\.)?{re.escape(f.name)}\.key\s*\(\)|"
                    rf"require_keys_eq!\s*\([^)]*\b{re.escape(f.name)}\b|"
                    rf"check_id\s*\(\s*&?\s*(?:ctx\.accounts\.)?{re.escape(f.name)}|"
                    rf"(?:Clock|Rent|EpochSchedule|SlotHashes|StakeHistory)::from_account_info\s*\([^)]*\b{re.escape(f.name)}\b",
                    bodies,
                )
            )
            if checked_in_constraint or checked_in_body:
                continue

            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-015",
                    title=f"Unvalidated sysvar `{f.name}` ({f.wrapper_type}) in `{s.name}`",
                    severity="high",
                    category="Account Validation / Sysvar Spoofing",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Sysvar account `{f.name}` in `{s.name}` uses raw `{f.raw_type}` without "
                        f"`Sysvar<'info, ...>` or an `address = sysvar::...::ID` constraint."
                    ),
                    root_cause=(
                        "Passing a sysvar via `AccountInfo`/`UncheckedAccount` skips sysvar ID verification; "
                        "functions like `load_instruction_at_checked` do not verify the sysvar account key on their own."
                    ),
                    attack_scenario=(
                        f"An attacker supplies a fake attacker-controlled account with crafted bytes as `{f.name}`, "
                        f"forging instruction introspection, timestamps, or rent parameters (classic sysvar spoofing)."
                    ),
                    recommendation=(
                        f"Replace `{f.raw_type}` with `Sysvar<'info, ...>` (or `Clock::get()?`/`Rent::get()?`), "
                        f"or enforce `#[account(address = anchor_lang::solana_program::sysvar::instructions::ID)]`."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Pin sysvar account IDs directly via Anchor's `Sysvar` wrapper or `address =` constraint.",
                    evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                )
            )
    return findings


def _check_missing_token_constraints(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-016: Missing token mint or authority constraint on TokenAccount / InterfaceAccount."""
    findings: List[AuditFinding] = []
    for s in ir.accounts_structs.values():
        linked = _linked_instructions(ir, s.name)
        bodies = "\n".join(fn.masked_body for fn in linked)
        all_aliases: Dict[str, List[str]] = {}
        for fn in linked:
            for k, vs in _account_aliases(fn.masked_body).items():
                all_aliases.setdefault(k, []).extend(vs)

        for f in s.fields:
            if not _is_token_account(f):
                continue
            if f.has_address:
                continue
            if f.has_seeds and f.has_bump:
                continue

            # Check cross-field pinning: another account in the same struct pins this token account via has_one or equality constraint (never `!=`)
            pinned_by_peer = False
            for peer in s.fields:
                if peer.name == f.name:
                    continue
                if f.name in peer.has_one:
                    pinned_by_peer = True
                    break
                for c in peer.constraints:
                    for clause in re.split(r"&&|\|\|", c):
                        if "!=" in clause:
                            continue
                        if re.search(r"(?<![!<>=])==(?!=)", clause) and re.search(rf"\b{re.escape(f.name)}\b", clause):
                            pinned_by_peer = True
                            break
                    if pinned_by_peer:
                        break
                if pinned_by_peer:
                    break
            if pinned_by_peer:
                continue

            attr_blob = "\n".join(f.raw_attrs)
            constraints_blob = " ".join(f.constraints)
            names = [f.name] + all_aliases.get(f.name, [])
            name_alt = "|".join(re.escape(n) for n in dict.fromkeys(names))

            has_mint = bool(
                re.search(r"(?:associated_)?token::mint\s*=", attr_blob)
                or any("mint" in h.lower() for h in f.has_one)
                or re.search(r"\bmint\b", constraints_blob)
                or re.search(rf"\b(?:{name_alt})\.mint\b", bodies)
            )
            has_auth = bool(
                re.search(r"(?:associated_)?token::authority\s*=", attr_blob)
                or any(h.lower() in {"authority", "owner"} for h in f.has_one)
                or re.search(r"\.(?:owner|authority)\b|\b(?:owner|authority)\b", constraints_blob)
                or re.search(rf"\b(?:{name_alt})\.(?:owner|authority)\b", bodies)
            )

            lname = f.name.lower()
            is_protocol_vault = any(
                tok in lname for tok in ("vault", "pool", "escrow", "treasury", "reserve", "fee")
            )

            missing: List[str] = []
            if not has_mint:
                missing.append("mint")
            if not has_auth and (not has_mint or is_protocol_vault):
                missing.append("authority/owner")

            if not missing:
                continue

            missing_str = " and ".join(missing)
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-016",
                    title=f"Missing token {missing_str} constraint on `{f.name}` in `{s.name}`",
                    severity="high",
                    category="Account Validation / SPL Token Constraints",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Token account `{f.name}` (`{f.raw_type}`) in `{s.name}` lacks {missing_str} validation "
                        f"(`token::mint` / `token::authority` / `constraint` / runtime check)."
                    ),
                    root_cause=(
                        "Anchor's `Account<'info, TokenAccount>` and `InterfaceAccount<'info, TokenAccount>` only "
                        "verify that the account is a valid SPL Token account—not its mint or owner."
                    ),
                    attack_scenario=(
                        f"An attacker substitutes a fake-mint or attacker-controlled token account as `{f.name}` "
                        f"to deposit worthless tokens or redirect protocol funds."
                    ),
                    recommendation=(
                        f"Add `token::mint = <expected_mint>` and `token::authority = <expected_authority>` "
                        f"(or explicit `constraint = {f.name}.mint == ... && {f.name}.owner == ...`) on `{f.name}`."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Enforce token mint and authority bindings directly in Anchor account constraints.",
                    evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                )
            )
    return findings


def _check_stale_account_after_cpi(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-017: Reading deserialized Account/InterfaceAccount fields after CPI without .reload()."""
    findings: List[AuditFinding] = []
    non_field_props = frozenset({"key", "reload", "to_account_info", "exit", "lamports"})
    immutable_token_props = frozenset({"decimals", "mint", "owner", "is_initialized", "state", "is_native"})
    transfer_only_cpi_re = re.compile(
        r"\b(?:anchor_spl::)?(?:token|token_2022|token_interface|spl_token|spl_token_2022)::"
        r"(?:transfer_checked|transfer)\s*\("
    )

    for fn in ir.instructions:
        if not fn.context_struct:
            continue
        struct = ir.accounts_structs.get(fn.context_struct)
        if not struct:
            continue

        body = fn.masked_body
        cpi_matches = list(CPI_CALL_RE.finditer(body))
        if not cpi_matches:
            continue

        aliases = _account_aliases(body)
        deser_fields = [
            f for f in struct.fields if f.wrapper_type in {"Account", "InterfaceAccount"}
        ]
        if not deser_fields:
            continue

        reported_fields: Set[str] = set()
        for cpi_m in cpi_matches:
            paren_idx = cpi_m.end() - 1
            close_paren = _find_matching_paren(body, paren_idx)
            if close_paren == -1:
                continue
            stmt_end = body.find(";", close_paren)
            if stmt_end == -1:
                stmt_end = close_paren + 1
            else:
                stmt_end += 1

            is_token_cpi = bool(TOKEN_CPI_RE.match(body, cpi_m.start()))
            is_transfer_only = bool(transfer_only_cpi_re.match(body, cpi_m.start()))
            pre_and_call = body[:stmt_end]
            after_cpi = body[stmt_end:]
            if not after_cpi.strip():
                continue

            for f in deser_fields:
                if f.name in reported_fields:
                    continue
                names = [f.name] + aliases.get(f.name, [])
                name_alt = "|".join(re.escape(n) for n in dict.fromkeys(names))

                # Determine whether this account can be mutated by the CPI
                in_cpi = False
                if is_token_cpi:
                    if is_transfer_only:
                        # Token transfer / transfer_checked mutates TokenAccount.amount, never Mint fields
                        if _is_token_account(f) and re.search(rf"\b(?:{name_alt})\b", pre_and_call):
                            in_cpi = True
                    elif _is_token_account(f) or _is_mint_account(f):
                        if re.search(rf"\b(?:{name_alt})\b", pre_and_call):
                            in_cpi = True
                else:
                    # Generic invoke / invoke_signed: check if account is passed into CPI call or account infos
                    cpi_call_text = body[cpi_m.start() : stmt_end]
                    if re.search(rf"\b(?:{name_alt})\b", cpi_call_text):
                        in_cpi = True
                    elif re.search(
                        rf"\b(?:{name_alt})\.to_account_info\s*\(\)", pre_and_call
                    ):
                        in_cpi = True

                if not in_cpi:
                    continue

                # Find field reads of this account after the CPI
                read_re = re.compile(
                    rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.([A-Za-z_][A-Za-z0-9_]*)\b(?!\s*\()"
                )
                for rm in read_re.finditer(after_cpi):
                    prop = rm.group(1)
                    if prop in non_field_props:
                        continue
                    if is_token_cpi and prop in immutable_token_props:
                        continue
                    # Skip pure LHS overwrite like `acc.field = ...` (not `==` and not `+=`)
                    tail = after_cpi[rm.end() :]
                    if re.match(r"\s*=(?!=)", tail):
                        continue

                    between = after_cpi[: rm.start()]
                    reloaded = bool(
                        re.search(rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.reload\s*\(\s*\)", between)
                    )
                    if reloaded:
                        continue

                    reported_fields.add(f.name)
                    cpi_line = _body_line(fn, cpi_m.start())
                    read_line = _body_line(fn, stmt_end + rm.start())
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="SOL-017",
                            title=f"Stale account data read on `{f.name}.{prop}` after CPI in `{fn.name}`",
                            severity="high",
                            category="CPI Safety / Stale Deserialized State",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"Instruction `{fn.name}` reads `{f.name}.{prop}` after a CPI without calling "
                                f"`{f.name}.reload()?` first."
                            ),
                            root_cause=(
                                "Anchor deserializes `Account`/`InterfaceAccount` structs before the handler runs and "
                                "does not automatically refresh them after a CPI mutates the underlying on-chain account."
                            ),
                            attack_scenario=(
                                f"Post-CPI balance or supply checks using `{f.name}.{prop}` observe pre-CPI stale values, "
                                f"breaking accounting invariants, transfer-fee deltas, or collateral checks."
                            ),
                            recommendation=(
                                f"Call `ctx.accounts.{f.name}.reload()?;` immediately after the CPI before reading "
                                f"`{f.name}.{prop}`."
                            ),
                            fv_recommendation="patch_only",
                            fv_rationale="Call `.reload()?` after CPI to synchronize Anchor's in-memory struct with on-chain account bytes.",
                            evidence=[
                                EvidenceRef(fn.file, cpi_line, _snippet(ir.files, fn.file, cpi_line)),
                                EvidenceRef(fn.file, read_line, _snippet(ir.files, fn.file, read_line)),
                            ],
                        )
                    )
                    break
    return findings


def _extract_seeds_expr(raw_attrs: List[str]) -> Optional[str]:
    blob = "\n".join(raw_attrs)
    m = re.search(r"\bseeds\s*=\s*\[", blob)
    if not m:
        return None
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
    return None


def _check_weak_pda_seeds(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-018: Weak/global PDA seeds without user/mint scoping or bump binding for user state."""
    findings: List[AuditFinding] = []
    dynamic_seed_re = re.compile(
        r"\.key\s*\(\)|\.as_ref\s*\(\)|\.to_le_bytes\s*\(\)|\.to_be_bytes\s*\(\)|"
        r"\.as_bytes\s*\(\)|&\s*[a-z_][a-z0-9_]*\b"
    )
    literal_seed_re = re.compile(
        r'^(?:&?\s*b"[^"]*"(?:\.as_ref\(\)|\.as_bytes\(\))?|'
        r'&?\s*"[^"]*"(?:\.as_bytes\(\)|\.as_ref\(\))?|'
        r'&?\s*(?:[A-Za-z0-9_]+::)*[A-Z][A-Z0-9_]*(?:\.as_bytes\(\)|\.as_ref\(\))?|'
        r'&\s*\[[^\]]*\](?:\.as_ref\(\))?)$'
    )

    for s in ir.accounts_structs.values():
        # Detect #[instruction(...)] parameter names on the Accounts struct (if present in source)
        src_lines = ir.files.get(s.file, "").splitlines()
        struct_header = "\n".join(src_lines[max(0, s.start_line - 1) : min(len(src_lines), s.start_line + 4)])
        ix_arg_names: Set[str] = set()
        m_ix = re.search(r"#\[\s*instruction\s*\(([^)]*)\)\s*\]", struct_header)
        if m_ix:
            for part in m_ix.group(1).split(","):
                pname = part.split(":", 1)[0].strip()
                if pname:
                    ix_arg_names.add(pname)

        for f in s.fields:
            if not (f.has_seeds and f.has_bump):
                continue
            attr_blob = "\n".join(f.raw_attrs)

            # Sub-case 1: bump bound to an unvalidated instruction argument rather than canonical/stored bump
            m_bump_arg = re.search(r"\bbump\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\b(?!\s*\.)", attr_blob)
            if m_bump_arg and m_bump_arg.group(1) in ix_arg_names:
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-018",
                        title=f"Unbound instruction-argument bump on PDA `{f.name}` in `{s.name}`",
                        severity="medium",
                        category="PDA Validation / Weak Seed or Bump Binding",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"PDA `{f.name}` binds `bump = {m_bump_arg.group(1)}` from an instruction argument "
                            f"instead of Anchor's canonical `bump` or a stored on-chain bump field."
                        ),
                        root_cause=(
                            "Accepting an arbitrary bump parameter allows callers to pass non-canonical bump seeds "
                            "that still derive valid off-curve PDAs."
                        ),
                        attack_scenario=(
                            "An attacker supplies a non-canonical bump to create or access a shadow PDA, bypassing "
                            "per-user uniqueness or rate-limit invariants."
                        ),
                        recommendation=(
                            f"Use canonical `bump` on initialization, persist the bump in `{f.inner_type or 'state'}.bump`, "
                            f"and validate with `bump = {f.name}.bump` on subsequent instructions."
                        ),
                        fv_recommendation="patch_only",
                        fv_rationale="Enforce canonical bump verification directly in Anchor PDA constraints.",
                        evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                    )
                )
                continue

            # Sub-case 2: User-state PDA with only static/global constant seeds (missing user/mint scoping)
            seeds_inner = _extract_seeds_expr(f.raw_attrs)
            if seeds_inner is None:
                continue
            seed_parts = [p.strip() for p in seeds_inner.split(",") if p.strip()]
            if not seed_parts:
                continue

            has_dynamic_seed = False
            for part in seed_parts:
                if literal_seed_re.match(part):
                    continue
                if dynamic_seed_re.search(part):
                    has_dynamic_seed = True
                    break
                # Any non-literal lowercase identifier (like `id.as_ref()` or `seed_var`) counts as dynamic
                if re.search(r"\b[a-z][a-z0-9_]*\b", part) and not part.startswith('b"'):
                    has_dynamic_seed = True
                    break
            if has_dynamic_seed:
                continue

            fname_l = f.name.lower()
            itype_l = (f.inner_type or "").lower()
            is_user_named = any(tok in fname_l or tok in itype_l for tok in USER_STATE_HINTS)
            is_singleton_named = (
                not is_user_named
                and any(tok in fname_l or tok in itype_l for tok in SINGLETON_STATE_HINTS)
            )
            if is_singleton_named:
                continue

            state = ir.state_structs.get(f.inner_type or "")
            has_user_state_fields = bool(
                state
                and any(
                    sf.name.lower() in {"user", "staker", "depositor", "borrower", "lender", "shares", "staked", "deposited"}
                    for sf in state.fields
                )
            )
            if not (is_user_named or (f.is_init and has_user_state_fields)):
                continue

            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-018",
                    title=f"Weak/global PDA seeds on user-state account `{f.name}` in `{s.name}`",
                    severity="medium",
                    category="PDA Validation / Weak Seed Scoping",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"User-state PDA `{f.name}` (`{f.inner_type or f.raw_type}`) uses only static seeds "
                        f"`[{seeds_inner.strip()}]` with no user/mint/owner key scoping."
                    ),
                    root_cause=(
                        "Deriving a per-user state PDA solely from constant seeds maps every user to a single "
                        "global PDA address, causing account collisions or denial-of-service."
                    ),
                    attack_scenario=(
                        "The first caller initializes the single global PDA, permanently blocking all other users "
                        "(or mixing state across users/mints in the same PDA)."
                    ),
                    recommendation=(
                        f"Scope `seeds` with the owning user and/or mint pubkey, e.g. "
                        f"`seeds = [b\"{f.name}\", user.key().as_ref()], bump`."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Scope PDA derivation seeds with user/mint keys in Anchor constraints.",
                    evidence=[EvidenceRef(s.file, f.line, _snippet(ir.files, s.file, f.line))],
                )
            )
    return findings


def _skip_chain_wrappers(text: str, pos: int) -> int:
    """Advance past whitespace and chained `.ok_or(...)`/`.ok_or_else(...)`/`.map_err(...)`/`.unwrap()`/`?`."""
    n = len(text)
    while pos < n:
        while pos < n and text[pos].isspace():
            pos += 1
        if pos < n and text[pos] == "?":
            pos += 1
            continue
        m = re.match(r"\.(?:ok_or_else|ok_or|map_err|unwrap|expect)\s*\(", text[pos:])
        if m:
            open_idx = pos + m.end() - 1
            close_idx = _find_matching_paren(text, open_idx)
            if close_idx == -1:
                break
            pos = close_idx + 1
            continue
        break
    return pos


def _check_division_before_multiplication(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-019: Precision loss via integer division before multiplication."""
    findings: List[AuditFinding] = []
    div_call_re = re.compile(r"\.(?:checked_div|saturating_div)\s*\(")
    mul_call_re = re.compile(r"\.(?:checked_mul|saturating_mul)\s*\(")
    paren_div_mul_re = re.compile(
        r"\([^()\n]*/\s*([A-Za-z_][A-Za-z0-9_.]*|\d+)[^()\n]*\)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*|\d+|\()"
    )
    inline_div_mul_re = re.compile(
        r"(?:[A-Za-z_][A-Za-z0-9_.]*|\))\s*/\s*([A-Za-z_][A-Za-z0-9_.]*|\d+)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*|\d+|\()"
    )
    let_div_re = re.compile(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*([^;]+);"
    )

    for fn in ir.functions:
        if not (fn.is_instruction or fn.is_pure_math or "Result" in fn.return_type):
            continue
        body = fn.masked_body
        hits: List[Tuple[int, str]] = []

        # 1. Direct chained checked_div(...) ... .checked_mul(...) (handles multi-line rustfmt & nested parens)
        for m in div_call_re.finditer(body):
            div_open = m.end() - 1
            div_close = _find_matching_paren(body, div_open)
            if div_close == -1:
                continue
            denom = " ".join(body[div_open + 1 : div_close].split())
            after = _skip_chain_wrappers(body, div_close + 1)
            mul_m = mul_call_re.match(body, after)
            if not mul_m:
                continue
            mul_open = mul_m.end() - 1
            mul_close = _find_matching_paren(body, mul_open)
            if mul_close == -1:
                continue
            factor = " ".join(body[mul_open + 1 : mul_close].split())
            if denom == factor:
                continue  # Intentional floor-to-multiple: (x / step) * step
            ln = _body_line(fn, m.start())
            if not any(existing_ln == ln for existing_ln, _ in hits):
                hits.append((ln, _snippet(ir.files, fn.file, ln)))

        # 2. Direct (a / b) * c or a / b * c
        for pat in (paren_div_mul_re, inline_div_mul_re):
            for m in pat.finditer(body):
                denom = m.group(1).strip()
                factor = m.group(2).strip()
                if denom == factor:
                    continue
                ln = _body_line(fn, m.start())
                if not any(existing_ln == ln for existing_ln, _ in hits):
                    hits.append((ln, _snippet(ir.files, fn.file, ln)))

        # 3. Two-step (including multi-line rustfmt `let q = a\n  .checked_div(b)\n  .ok_or_else(|| error!(...))?;`)
        if not hits:
            for lm in let_div_re.finditer(body):
                var_name, rhs = lm.group(1), lm.group(2)
                is_div_rhs = bool(
                    re.search(r"\.(?:checked_div|saturating_div)\s*\(|\s/\s", rhs)
                )
                if not is_div_rhs:
                    continue
                # Extract divisor to avoid flagging intentional grid rounding `(x / step) * step`
                divisor = ""
                div_m = div_call_re.search(rhs)
                if div_m:
                    d_close = _find_matching_paren(rhs, div_m.end() - 1)
                    if d_close != -1:
                        divisor = " ".join(rhs[div_m.end() : d_close].split())
                else:
                    div_arg_m = re.search(r"/\s*([A-Za-z_][A-Za-z0-9_.]*|\d+)", rhs)
                    if div_arg_m:
                        divisor = div_arg_m.group(1).strip()
                # Look ahead up to 10 lines after the `let` semicolon for multiplication using var_name
                after_lines = body[lm.end() :].splitlines()[:10]
                window = "\n".join(after_lines)
                mul_m = re.search(
                    rf"\b{re.escape(var_name)}\s*(?:\.(?:checked_mul|saturating_mul)\s*\(\s*([^)]+)|\*\s*([A-Za-z0-9_.]+))|"
                    rf"(?:\.(?:checked_mul|saturating_mul)\s*\(\s*(?:u128::from\s*\(\s*)?{re.escape(var_name)}\b|"
                    rf"\*\s*(?:u128::from\s*\(\s*)?{re.escape(var_name)}\b)",
                    window,
                )
                if not mul_m:
                    continue
                factor = " ".join((mul_m.group(1) or mul_m.group(2) or "").split()) if mul_m.lastindex else ""
                if divisor and factor and divisor == factor:
                    continue
                ln = _body_line(fn, lm.start())
                hits.append((ln, _snippet(ir.files, fn.file, ln)))
                break

        if hits:
            hits.sort(key=lambda t: t[0])
            ev = [EvidenceRef(fn.file, ln, snip) for ln, snip in hits[:3]]
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-019",
                    title=f"Precision loss via division before multiplication in `{fn.name}`",
                    severity="high",
                    category="Arithmetic Safety / Precision Loss",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"`{fn.name}` performs integer division before multiplication, amplifying truncation error."
                    ),
                    root_cause=(
                        "Integer division truncates toward zero. Multiplying after dividing scales the rounding error "
                        "and can round fees, interest, or shares down to 0."
                    ),
                    attack_scenario=(
                        "An attacker splits operations into small amounts where `amount / denom == 0`, paying zero "
                        "fees or extracting rounding dust repeatedly from the pool."
                    ),
                    recommendation=(
                        "Promote operands to `u128`, multiply before dividing (`a.checked_mul(c)?.checked_div(b)`), "
                        "and choose explicit floor/ceil rounding favoring the protocol."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "High-ROI Lean 4 target: formally prove error bounds, non-overflow in `u128`, and "
                        "protocol-favorable rounding monotonicity over all `u64` inputs."
                    ),
                    evidence=ev,
                )
            )
    return findings


def _check_vault_share_inflation(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-020: Vault share inflation / first-depositor rounding attack."""
    findings: List[AuditFinding] = []
    share_var_re = re.compile(r"\b(?:shares|lp_amount|lp_tokens|mint_shares|shares_to_mint|user_shares)\b")
    denom_re = re.compile(
        r"(?:/|\.(?:checked_div|saturating_div)\s*\()\s*"
        r"(?:u128::from\s*\(\s*)?[^;\n]*\b(?:total_assets|total_supply|vault_balance|pool_balance|total_deposited|tvl)\b"
    )
    first_dep_re = re.compile(
        r"\b(?:total_shares|total_supply|share_supply|lp_supply)\s*==\s*0\b"
    )
    deposit_name_re = re.compile(
        r"(?:^|_)(?:deposit|mint_shares|stake|supply|add_liquidity|enter)(?:$|_)", re.IGNORECASE
    )

    virtual_offset_re = re.compile(
        r"\b(?:VIRTUAL_SHARES|VIRTUAL_ASSETS|VIRTUAL_OFFSET|DECIMALS_OFFSET|virtual_shares|virtual_assets|"
        r"MINIMUM_LIQUIDITY|MIN_LIQUIDITY|DEAD_SHARES|LOCKED_SHARES|INITIAL_SHARES|min_liquidity|virtual_offset)\b|"
        r"(?:total_assets|total_shares|total_supply|vault_balance)\s*\)?\s*"
        r"(?:\+|\.(?:checked_add|saturating_add)\s*\()\s*(?:u128::from\s*\(\s*)?(?:[1-9][0-9_]*|[A-Z][A-Z0-9_]*)"
    )
    nonzero_share_guard_re = re.compile(
        r"require!\s*\([^;]*\b(?:shares|lp_amount|lp_tokens|mint_shares|shares_to_mint)\s*(?:>|>=|!=)\s*(?:0|1|min_\w*)|"
        r"require_gt!\s*\(\s*(?:shares|lp_amount|lp_tokens|mint_shares|shares_to_mint)\s*,\s*0\b|"
        r"require_gte!\s*\(\s*(?:shares|lp_amount|lp_tokens|mint_shares|shares_to_mint)\s*,\s*(?:1|min_\w*)|"
        r"require_neq!\s*\(\s*(?:shares|lp_amount|lp_tokens|mint_shares|shares_to_mint)\s*,\s*0\b|"
        r"if\s+(?:shares|lp_amount|lp_tokens|mint_shares|shares_to_mint)\s*(?:==\s*0|<=?\s*0)\b"
    )

    for fn in ir.functions:
        body = fn.masked_body
        if not share_var_re.search(body):
            continue
        denom_m = denom_re.search(body)
        if not denom_m:
            continue

        # Scope tightly to vault/deposit instructions or functions with an explicit first-depositor branch
        # (avoids false positives on standalone pure math helpers like evals/solana/staking-math-fixed)
        has_first_dep_branch = bool(first_dep_re.search(body))
        is_deposit_ix = fn.is_instruction and (
            bool(deposit_name_re.search(fn.name)) or has_first_dep_branch
        )
        if not (is_deposit_ix or has_first_dep_branch):
            continue

        if virtual_offset_re.search(body) or nonzero_share_guard_re.search(body):
            continue

        line = _body_line(fn, denom_m.start())
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-020",
                title=f"Vault share inflation / first-depositor rounding vulnerability in `{fn.name}`",
                severity="high",
                category="DeFi Economics / Vault Share Inflation",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{fn.name}` computes vault/LP shares by dividing by total assets/supply without a virtual "
                    f"offset, minimum dead liquidity, or non-zero minted share guard."
                ),
                root_cause=(
                    "Without virtual shares/assets offsets (ERC-4626 style), dead initial shares, or a `shares > 0` "
                    "check, direct token donations inflate the asset-to-share ratio so subsequent deposits truncate to 0 shares."
                ),
                attack_scenario=(
                    "An attacker deposits 1 unit to receive 1 share, donates tokens directly to the vault to inflate "
                    "`total_assets`, and causes the next victim's deposit to round down to 0 shares—stealing the victim's deposit."
                ),
                recommendation=(
                    "Add virtual shares/assets offsets (`(amount * (total_shares + VIRTUAL_SHARES)) / (total_assets + VIRTUAL_ASSETS)`), "
                    "lock `MINIMUM_LIQUIDITY` dead shares on first deposit, and enforce `require!(shares > 0, ...)`."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale=(
                    "High-ROI Lean 4 target: prove share-value monotonicity, non-zero share minting bounds, and "
                    "bounded donation-attack profitability under virtual offsets."
                ),
                evidence=[EvidenceRef(fn.file, line, _snippet(ir.files, fn.file, line))],
            )
        )
    return findings


def _strip_log_macros(body: str) -> str:
    """Remove msg!(...) and emit!(...) macro invocations so log statements never satisfy security checks."""
    out: List[str] = []
    pos = 0
    n = len(body)
    for m in re.finditer(r"\b(?:msg|emit|emit_cpi)!\s*\(", body):
        if m.start() < pos:
            continue
        out.append(body[pos : m.start()])
        close_idx = _find_matching_paren(body, m.end() - 1)
        if close_idx == -1:
            pos = m.end()
        else:
            out.append(" " * (close_idx - m.start() + 1))
            pos = close_idx + 1
    out.append(body[pos:n])
    return "".join(out)


def _check_oracle_validation(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-021: Oracle staleness, confidence, or positive-price validation missing."""
    findings: List[AuditFinding] = []
    staleness_api_re = re.compile(r"\b(?:get_price_no_older_than|check_staleness)\s*\(")
    staleness_time_re = re.compile(
        r"\b(?:publish_time|unix_timestamp|last_update_slot|clock\.slot|max_age|MAX_AGE|"
        r"staleness|MAX_STALENESS|MAX_STALE|max_slot_age)\b"
    )
    staleness_guard_re = re.compile(
        r"(?:require!|require_lte!|require_lt!|require_gte!|require_gt!|\bif\b)\s*[\(\s][^;\n]*?"
        r"(?:publish_time|unix_timestamp|last_update_slot|clock\.slot|max_age|MAX_AGE|staleness|MAX_STALENESS|MAX_STALE|max_slot_age|\bage\b|\bslot_age\b)"
        r"|"
        r"(?:publish_time|last_update_slot|\bage\b|\bslot_age\b)\s*(?:<=|<|>=|>)"
        r"|"
        r"(?:<=|<|>=|>)\s*(?:MAX_AGE|max_age|MAX_STALE|MAX_STALENESS|max_slot_age|MAX_ORACLE_AGE\w*)"
    )
    conf_token_re = re.compile(
        r"\.conf\b|\b(?:confidence|max_conf|MAX_CONF|std_dev|std_deviation|max_variance|conf_ratio|max_uncertainty)\b"
    )
    conf_guard_re = re.compile(
        r"(?:require!|require_lte!|require_lt!|require_gte!|require_gt!|\bif\b)\s*[\(\s][^;\n]*?"
        r"(?:\.conf\b|conf_bps|conf_ratio|confidence|max_conf|MAX_CONF|std_dev|std_deviation|max_variance|max_uncertainty)"
        r"|"
        r"(?:\.conf\b|conf_bps|conf_ratio|confidence|std_dev|std_deviation)\s*(?:<=|<|>=|>)"
        r"|"
        r"(?:<=|<|>=|>)\s*(?:MAX_CONF\w*|max_conf\w*|max_variance|max_uncertainty)"
    )
    positive_re = re.compile(
        r"\b[A-Za-z0-9_.]*price[A-Za-z0-9_]*\s*(?:>\s*0|>=\s*1|<=\s*0|<\s*1|==\s*0)\b|"
        r"\b(?:0\s*<|1\s*<=)\s*[A-Za-z0-9_.]*price[A-Za-z0-9_]*\b|"
        r"require_gt!\s*\([^,]*price[^,]*,\s*0\b|"
        r"require_gte!\s*\([^,]*price[^,]*,\s*1\b|"
        r"\.is_positive\s*\(\s*\)"
    )
    try_from_price_re = re.compile(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*"
        r"u(?:8|16|32|64|128|size)::try_from\s*\([^;]*?\.price\b"
    )

    for fn in ir.functions:
        if fn.is_pure_math:
            continue
        body = fn.masked_body
        m_oracle = ORACLE_INDICATOR_RE.search(body) or ORACLE_FIELD_ACCESS_RE.search(body)
        if not m_oracle:
            continue

        check_body = _strip_log_macros(body)
        uses_unchecked = bool(re.search(r"\bget_price_unchecked\b", check_body))
        is_switchboard = bool(re.search(r"\b(?:AggregatorAccountData|PullFeedAccountData|switchboard)\b", check_body, re.IGNORECASE))

        has_staleness = bool(
            staleness_api_re.search(check_body)
            or (staleness_time_re.search(check_body) and staleness_guard_re.search(check_body))
        )
        has_positive = bool(positive_re.search(check_body))
        if not has_positive:
            for pm in try_from_price_re.finditer(check_body):
                pvar = re.escape(pm.group(1))
                if re.search(
                    rf"\b{pvar}\s*(?:>\s*0|>=\s*1|!=\s*0|<=\s*0|<\s*1|==\s*0)\b|"
                    rf"\b(?:0\s*<|1\s*<=)\s*{pvar}\b|"
                    rf"require_(?:gt|neq)!\s*\(\s*{pvar}\s*,\s*0\b|"
                    rf"require_gte!\s*\(\s*{pvar}\s*,\s*1\b",
                    check_body,
                ):
                    has_positive = True
                    break

        has_conf = bool(conf_token_re.search(check_body) and conf_guard_re.search(check_body))
        if not has_conf and conf_token_re.search(check_body):
            # Also catch derived local variable from `.conf` checked in a comparison
            for cm in re.finditer(
                r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=[^;]*?\.conf\b",
                check_body,
            ):
                cvar = re.escape(cm.group(1))
                if re.search(rf"\b{cvar}\s*(?:<=|<|>=|>)|(?:<=|<|>=|>)\s*{cvar}\b", check_body):
                    has_conf = True
                    break

        missing: List[str] = []
        if not has_staleness:
            missing.append("staleness/age check")
        if not has_positive:
            missing.append("positive price (`price > 0`) check")
        if not has_conf and not is_switchboard:
            missing.append("confidence interval (`.conf`) check")

        if not missing:
            continue

        line = _body_line(fn, m_oracle.start())
        unchecked_note = " (uses `get_price_unchecked`)" if uses_unchecked else ""
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-021",
                title=f"Incomplete oracle price validation in `{fn.name}` ({', '.join(missing)})",
                severity="high",
                category="Oracle Security",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{fn.name}` consumes oracle price data{unchecked_note} without enforcing "
                    f"{', '.join(missing)}."
                ),
                root_cause=(
                    "Oracle feeds (Pyth/Switchboard) can return stale, wide-confidence, zero, or negative prices "
                    "during market halts or validator outages; `get_price_unchecked` skips staleness validation."
                ),
                attack_scenario=(
                    "An attacker exploits a stale or wide-confidence oracle price to borrow against inflated "
                    "collateral, liquidate healthy accounts, or swap at off-market rates."
                ),
                recommendation=(
                    "Use `get_price_no_older_than(&clock, MAX_AGE)` (or verify `clock.unix_timestamp - publish_time <= MAX_AGE`), "
                    "enforce `require!(price.price > 0, ...)`, and bound confidence (`price.conf * MAX_RATIO <= price.price`)."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Enforce staleness, positive-price, and confidence-ratio guards directly at the oracle read site.",
                evidence=[EvidenceRef(fn.file, line, _snippet(ir.files, fn.file, line))],
            )
        )
    return findings


def _check_token2022_transfer_fee(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-022: Token-2022 transfer fee accounting mismatch crediting nominal amount."""
    findings: List[AuditFinding] = []
    cargo_uses_2022 = any(c.uses_token_2022 for c in ir.cargo_summaries)
    outbound_handler_re = re.compile(
        r"(?:^|_)(?:withdraw|redeem|claim|unstake|payout|refund|harvest|collect_fees|distribute)(?:$|_)",
        re.IGNORECASE,
    )
    outbound_counter_fields = frozenset({
        "withdrawn",
        "total_withdrawn",
        "claimed",
        "total_claimed",
        "redeemed",
        "total_redeemed",
        "burned",
        "total_burned",
        "paid_out",
        "total_paid",
    })

    for fn in ir.instructions:
        if outbound_handler_re.search(fn.name):
            continue
        body = fn.masked_body
        file_src = ir.masked_files.get(fn.file, "")
        ctx_name = fn.context_struct or ""
        if ctx_name == "Self":
            ctx_name = _fn_impl_struct_name(ir, fn) or ""
        struct = ir.accounts_structs.get(ctx_name)
        uses_token_2022_ctx = (
            cargo_uses_2022
            or "token_interface" in file_src
            or "spl_token_2022" in file_src
            or "token_2022" in file_src
            or bool(
                struct
                and any(
                    f.wrapper_type in {"Interface", "InterfaceAccount"}
                    for f in struct.fields
                )
            )
        )
        if not uses_token_2022_ctx:
            continue

        m_xfer = TOKEN_2022_TRANSFER_RE.search(body)
        if not m_xfer:
            continue

        # Skip pure outbound vault-to-user transfers (e.g. `from: vault_ata, to: user_ata`)
        from_m = re.search(r"\bfrom\s*:\s*[^,\n}]+", body)
        to_m = re.search(r"\bto\s*:\s*[^,\n}]+", body)
        if from_m and to_m:
            from_txt = from_m.group(0).lower()
            to_txt = to_m.group(0).lower()
            if (
                any(tok in from_txt for tok in ("vault", "pool", "escrow", "treasury", "reserve"))
                and any(tok in to_txt for tok in ("user", "recipient", "dest", "receiver", "owner", "claimer"))
                and not re.search(r"(?:^|_)(?:deposit|stake|supply|fund)(?:$|_)", fn.name, re.IGNORECASE)
            ):
                continue

        # Check if protocol accounts for transfer fees via pre/post balance delta or fee extension API
        has_fee_api = bool(
            re.search(
                r"\b(?:TransferFeeConfig|calculate_epoch_fee|calculate_fee|transfer_fee|withheld_amount)\b",
                body,
            )
        )
        has_balance_delta = bool(
            re.search(r"\.reload\s*\(\s*\)", body)
            and (
                re.search(
                    r"\b(?:post_balance|after_balance|balance_after|received|actual_amount|net_amount|delta)\b|"
                    r"(?:checked_sub|saturating_sub)\s*\(\s*(?:pre_balance|before_balance|balance_before|pre|before)\b",
                    body,
                )
                or (
                    len(re.findall(r"\.amount\b", body)) >= 2
                    and bool(re.search(r"\.(?:checked_sub|saturating_sub)\s*\(|\s-\s", body))
                )
            )
        )
        if has_fee_api or has_balance_delta:
            continue

        # Extract the nominal amount argument passed to transfer / transfer_checked if possible
        amt_names = {"amount", "deposit", "deposit_amount", "amount_in"}
        close_p = _find_matching_paren(body, m_xfer.end() - 1)
        if close_p != -1:
            call_args = [a.strip() for a in body[m_xfer.end() : close_p].split(",")]
            if len(call_args) >= 2 and re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", call_args[1]):
                amt_names.add(call_args[1])
        amt_alt = "|".join(re.escape(n) for n in sorted(amt_names))

        # Confirm this instruction credits state/user balances with nominal amount (ignoring outbound counters)
        credits_nominal = False
        for cm in re.finditer(
            rf"(?:\.([A-Za-z_][A-Za-z0-9_]*)\s*)?(?:\.(?:checked_add|saturating_add)\s*\([^)]*\b(?:{amt_alt})\b|"
            rf"\+=\s*(?:{amt_alt})\b)",
            body,
        ):
            lhs_field = (cm.group(1) or "").lower()
            if lhs_field in outbound_counter_fields:
                continue
            # Also inspect immediate preceding token for multi-line `.total_withdrawn\n  .checked_add(amount)`
            pre_ctx = body[max(0, cm.start() - 80) : cm.start()]
            pre_field_m = re.search(r"\.([A-Za-z_][A-Za-z0-9_]*)\s*$", pre_ctx)
            if pre_field_m and pre_field_m.group(1).lower() in outbound_counter_fields:
                continue
            credits_nominal = True
            break
        if not credits_nominal:
            credits_nominal = bool(
                re.search(
                    rf"\.(?:balance|deposited|staked|total_assets|total_deposited|shares)\s*=\s*(?:{amt_alt})\b",
                    body,
                )
            )
        if not credits_nominal:
            continue

        line = _body_line(fn, m_xfer.start())
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-022",
                title=f"Token-2022 transfer fee accounting mismatch in `{fn.name}`",
                severity="high",
                category="DeFi Economics / Token-2022 Transfer Fee",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{fn.name}` transfers Token-2022/interface tokens and credits the nominal `amount` without "
                    f"measuring `post_balance - pre_balance` or deducting transfer fees."
                ),
                root_cause=(
                    "Token-2022 mints with the `TransferFeeConfig` extension withhold a fee during `transfer_checked`, "
                    "so the vault receives fewer tokens than the nominal `amount` argument."
                ),
                attack_scenario=(
                    "Depositors are credited for full nominal `amount` while the vault receives `amount - fee`, "
                    "causing systematic insolvency where later withdrawers cannot redeem their balances."
                ),
                recommendation=(
                    "Record `pre_balance = vault_token.amount`, execute `transfer_checked`, call `vault_token.reload()?`, "
                    "and credit `received = vault_token.amount.checked_sub(pre_balance)?` (or deduct `TransferFeeConfig` fee)."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale=(
                    "High-ROI Lean 4 target: prove vault solvency (`vault_actual_balance >= sum(user_credits)`) "
                    "under arbitrary non-zero Token-2022 transfer fee rates."
                ),
                evidence=[EvidenceRef(fn.file, line, _snippet(ir.files, fn.file, line))],
            )
        )
    return findings


def _check_missing_slippage_protection(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-023: Missing slippage protection in swap/redeem/liquidity handlers."""
    findings: List[AuditFinding] = []
    for fn in ir.instructions:
        if not SLIPPAGE_HANDLER_RE.search(fn.name):
            continue
        m_param = SLIPPAGE_PARAM_RE.search(fn.params)
        if not m_param:
            # Also allow slippage bounds supplied via a params struct (e.g., `params.min_amount_out`) and checked in body
            has_body_slippage = bool(
                SLIPPAGE_PARAM_RE.search(fn.masked_body)
                and re.search(r"(?:>=|<=|>|<|require_gte!|require_lte!|require_gt!|require_lt!|require!)", fn.masked_body)
            )
            if has_body_slippage:
                continue
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-023",
                    title=f"Missing slippage protection parameter in `{fn.name}`",
                    severity="medium",
                    category="DeFi / MEV & Slippage Protection",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Handler `{fn.name}` performs a swap/redeem/liquidity operation without a user-supplied "
                        f"slippage bound (e.g., `min_amount_out`, `max_amount_in`, `min_shares`)."
                    ),
                    root_cause=(
                        "Without an on-chain minimum-output / maximum-input guard, execution accepts any price "
                        "resulting from pool state changes before transaction inclusion."
                    ),
                    attack_scenario=(
                        "MEV searchers sandwich the user's transaction by moving the pool price prior to execution "
                        "and back-running afterward, extracting value up to 100% of the trade."
                    ),
                    recommendation=(
                        f"Add a slippage argument (e.g., `min_amount_out: u64`) to `{fn.name}` and enforce "
                        f"`require!(amount_out >= min_amount_out, ErrorCode::SlippageExceeded)`."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Enforce user-supplied slippage bounds directly in the instruction handler.",
                    evidence=[EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line))],
                )
            )
            continue

        # Parameter exists: verify it is actually enforced in the body (not ignored)
        param_name = m_param.group(1)
        enforced = bool(re.search(rf"\b{re.escape(param_name)}\b", fn.masked_body))
        if not enforced:
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-023",
                    title=f"Unused slippage parameter `{param_name}` in `{fn.name}`",
                    severity="medium",
                    category="DeFi / MEV & Slippage Protection",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Handler `{fn.name}` accepts `{param_name}` in its signature but never checks it in the body."
                    ),
                    root_cause="Declaring a slippage bound without checking it provides zero MEV protection.",
                    attack_scenario="Transactions execute at arbitrarily bad prices even when callers specify a strict slippage limit.",
                    recommendation=f"Enforce `require!(output >= {param_name}, ErrorCode::SlippageExceeded)` in `{fn.name}`.",
                    fv_recommendation="patch_only",
                    fv_rationale="Add the missing slippage comparison in the instruction body.",
                    evidence=[EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line))],
                )
            )
    return findings


def _check_single_step_authority_transfer(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-024: Single-step authority/ownership transfer without two-step accept or non-default check."""
    findings: List[AuditFinding] = []
    direct_overwrite_re = re.compile(
        r"\.(authority|owner|admin|governor)\s*=\s*([^=;\n]+);"
    )
    non_default_check_re = re.compile(
        r"Pubkey::default\s*\(\)|system_program::ID|System::id\s*\(\)|default_pubkey"
    )

    for fn in ir.instructions:
        if INIT_HANDLER_RE.search(fn.name) or ACCEPT_AUTH_HANDLER_RE.search(fn.name):
            continue
        ctx_name = fn.context_struct or ""
        if ctx_name == "Self":
            ctx_name = _fn_impl_struct_name(ir, fn) or ""
        struct = ir.accounts_structs.get(ctx_name)
        if struct and any(f.is_init or f.is_init_if_needed for f in struct.fields):
            # Creating/initializing a fresh account is not an authority transfer
            if not AUTH_TRANSFER_HANDLER_RE.search(fn.name):
                continue

        body = fn.masked_body
        m_assign = direct_overwrite_re.search(body)
        if not m_assign:
            continue

        # Skip if this handler validates pending_authority (it's the second step of a two-step transfer)
        if re.search(r"\b(?:pending_authority|pending_owner|pending_admin|proposed_authority|nominated_authority)\b", body):
            continue

        # Skip if handler checks against Pubkey::default()
        if non_default_check_re.search(body):
            continue

        auth_field = m_assign.group(1)
        line = _body_line(fn, m_assign.start())
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-024",
                title=f"Single-step authority transfer overwrites `.{auth_field}` directly in `{fn.name}`",
                severity="medium",
                category="Governance / Authority Transfer",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"`{fn.name}` overwrites `.{auth_field}` directly in a single step without a two-step "
                    f"pending-authority acceptance flow or `Pubkey::default()` validation."
                ),
                root_cause=(
                    "Directly replacing an admin/authority pubkey without verifying that the recipient can sign "
                    "(or is non-default) risks irreversible loss of protocol governance."
                ),
                attack_scenario=(
                    "A typo, wrong endianness, or accidental `Pubkey::default()` permanently locks protocol upgrades, "
                    "emergency pauses, and parameter updates."
                ),
                recommendation=(
                    f"Implement a two-step transfer (`propose_{auth_field}` writing `pending_{auth_field}` + "
                    f"`accept_{auth_field}` signed by the new key) and reject `Pubkey::default()`."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Enforce two-step pending-authority nomination/acceptance and non-default pubkey checks in Rust.",
                evidence=[EvidenceRef(fn.file, line, _snippet(ir.files, fn.file, line))],
            )
        )
    return findings


def _find_pause_guard_gaps(
    ir: ProgramIR,
) -> List[Tuple[StateStruct, str, List[FunctionItem], List[FunctionItem]]]:
    """Cross-instruction analysis returning (state, pause_field, checked_ixs, unchecked_mut_ixs)."""
    gaps: List[Tuple[StateStruct, str, List[FunctionItem], List[FunctionItem]]] = []
    for state in sorted(ir.state_structs.values(), key=lambda s: (s.name, s.file)):
        pause_fields = [
            sf
            for sf in state.fields
            if sf.name.lower() in PAUSE_FIELD_NAMES and "bool" in sf.raw_type
        ]
        if not pause_fields:
            continue

        for pf in pause_fields:
            checked_ixs: List[FunctionItem] = []
            unchecked_mut_ixs: List[FunctionItem] = []

            for fn in ir.instructions:
                if not fn.context_struct:
                    continue
                struct = ir.accounts_structs.get(fn.context_struct)
                if not struct:
                    continue
                state_acc_fields = [f for f in struct.fields if f.inner_type == state.name]
                if not state_acc_fields:
                    continue

                # Skip initializers
                if INIT_HANDLER_RE.search(fn.name) or any(
                    f.is_init or f.is_init_if_needed for f in state_acc_fields
                ):
                    continue
                # Skip pause/freeze setters & emergency rescue handlers
                if PAUSE_MGMT_HANDLER_RE.search(fn.name):
                    continue
                if re.search(rf"\.{re.escape(pf.name)}\s*=\s*[^=]", fn.masked_body):
                    continue
                # Skip pure governance/authority management handlers
                if AUTH_MGMT_HANDLER_RE.search(fn.name):
                    continue

                # Check whether this instruction guards on pf.name
                checked_in_attr = any(
                    re.search(rf"\b{re.escape(pf.name)}\b", c)
                    for af in struct.fields
                    for c in af.constraints
                )
                checked_in_body = bool(
                    re.search(rf"\.{re.escape(pf.name)}\b", fn.masked_body)
                )
                if checked_in_attr or checked_in_body:
                    checked_ixs.append(fn)
                    continue

                # Is this instruction mutating state or moving funds?
                is_mutating = (
                    any(f.is_mut for f in struct.fields)
                    or bool(CPI_CALL_RE.search(fn.masked_body))
                    or bool(re.search(r"system_program::transfer", fn.masked_body))
                )
                if is_mutating:
                    unchecked_mut_ixs.append(fn)

            if checked_ixs and unchecked_mut_ixs:
                gaps.append((state, pf.name, checked_ixs, unchecked_mut_ixs))
    return gaps


def _check_cross_instruction_pause_gap(ir: ProgramIR) -> List[AuditFinding]:
    """SOL-025: StateStruct pause/freeze bool checked in some instructions but omitted in another mutator."""
    findings: List[AuditFinding] = []
    for state, pause_field, checked_ixs, unchecked_mut_ixs in _find_pause_guard_gaps(ir):
        pf_obj = next((sf for sf in state.fields if sf.name == pause_field), None)
        ref_checked = checked_ixs[0]
        checked_names = ", ".join(f"`{fn.name}`" for fn in checked_ixs[:3])
        for fn in unchecked_mut_ixs:
            ev = [
                EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line)),
            ]
            if pf_obj:
                ev.append(EvidenceRef(state.file, pf_obj.line, _snippet(ir.files, state.file, pf_obj.line)))
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-025",
                    title=f"Missing `{state.name}.{pause_field}` pause guard in `{fn.name}`",
                    severity="high",
                    category="State Machine / Missing Pause Guard",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"`{state.name}.{pause_field}` is enforced in {checked_names}, but omitted in mutating "
                        f"instruction `{fn.name}`."
                    ),
                    root_cause=(
                        "Emergency pause flags must be checked consistently across every state-mutating or "
                        "fund-moving instruction operating on the paused state."
                    ),
                    attack_scenario=(
                        f"During an active incident when `{state.name}.{pause_field} == true`, an attacker continues "
                        f"calling `{fn.name}` to drain funds or corrupt state while the protocol believes it is paused."
                    ),
                    recommendation=(
                        f"Add `require!(!{state.name.lower()}.{pause_field}, ErrorCode::Paused)` (or an Anchor "
                        f"`#[account(constraint = !...{pause_field})]` guard) to `{fn.name}`."
                    ),
                    fv_recommendation="verify_in_lean",
                    fv_rationale=(
                        "High-ROI Lean 4 target: prove the cross-instruction state-machine invariant that "
                        "`state.paused = true` prevents state transitions across all guarded instructions."
                    ),
                    evidence=ev,
                )
            )
    return findings


def run_deep_solana_detectors(ir: ProgramIR) -> List[AuditFinding]:
    """Run high-signal deep Solana/Anchor/DeFi detectors (SOL-013..SOL-025)."""
    raw: List[AuditFinding] = []
    raw.extend(_check_unsafe_account_closing(ir))
    raw.extend(_check_realloc_hazards(ir))
    raw.extend(_check_unvalidated_sysvar(ir))
    raw.extend(_check_missing_token_constraints(ir))
    raw.extend(_check_stale_account_after_cpi(ir))
    raw.extend(_check_weak_pda_seeds(ir))
    raw.extend(_check_division_before_multiplication(ir))
    raw.extend(_check_vault_share_inflation(ir))
    raw.extend(_check_oracle_validation(ir))
    raw.extend(_check_token2022_transfer_fee(ir))
    raw.extend(_check_missing_slippage_protection(ir))
    raw.extend(_check_single_step_authority_transfer(ir))
    raw.extend(_check_cross_instruction_pause_gap(ir))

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
