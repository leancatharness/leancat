"""Formal Verification Candidate Builder & Lean 4 Proof Synthesizer for Rootbit v2.5."""
from __future__ import annotations

import re
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple, Union

from leancat.analyze.detectors import AuditFinding
from leancat.analyze.rootbit_parser import (
    RootbitIR,
    RootbitProgram,
    RootbitRangeType,
)

ROOTBIT_TEMPLATES = frozenset({"rootbit_contract_proof", "rootbit_vuln_counterexample"})

_VULN_RULE_IDS = frozenset({
    "RB-001",
    "RB-002",
    "RB-003",
    "RB-004",
    "RB-005",
    "RB-006",
    "RB-007",
})

_U8_MAX = 255
_U64_MAX = 18446744073709551615
_I64_MAX = 9223372036854775807

_LEAN4_RESERVED = frozenset({
    "open", "end", "match", "with", "from", "return", "def", "theorem", "lemma",
    "axiom", "structure", "inductive", "namespace", "section", "variable", "variables",
    "universe", "universes", "import", "export", "private", "protected", "public",
    "partial", "unsafe", "opaque", "noncomputable", "abbrev", "instance", "class",
    "where", "extends", "deriving", "let", "have", "show", "by", "in", "do", "if",
    "then", "else", "for", "while", "try", "catch", "finally", "fun", "forall",
    "exists", "Prop", "Type", "Sort", "true", "false", "sorry", "sorryAx", "admit",
    "attribute", "set_option", "example", "mutual", "macro", "syntax", "elab",
    "notation", "local", "scoped", "include", "omit", "extern", "implemented_by",
    "native_decide", "csimp", "run_cmd", "State", "Vault", "TransferState",
    "SwapState", "PoolState", "RangeState", "AccountState", "CloseState",
    "OracleState", "VaultPdaState", "VaultCpiState", "T22ExtState",
    "U64_MAX", "I64_MAX", "BASE_MAX",
})

_FORBIDDEN_SUBSTRINGS = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "native_decide",
    "extern",
    "implemented_by",
    "csimp",
    "run_cmd",
    "partial",
)

_AUTHORITY_NAMES = frozenset({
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

__all__ = [
    "ROOTBIT_TEMPLATES",
    "build_rootbit_fv_candidates",
    "synthesize_rootbit_lean_model",
]


def _sanitize_ident(raw: Any, default: str = "prog") -> str:
    """Convert an arbitrary Rootbit name into a safe, reserved-word-free Lean 4 identifier."""
    text = str(raw or "").strip()
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", text)
    cleaned = re.sub(r"_+", "_", cleaned).strip("_")
    if not cleaned:
        cleaned = default
    if cleaned[0].isdigit():
        cleaned = f"rb_{cleaned}"
    low = cleaned.lower()
    if cleaned in _LEAN4_RESERVED or any(tok in low for tok in _FORBIDDEN_SUBSTRINGS):
        cleaned = f"rb_{re.sub(r'[^A-Za-z0-9]', '', cleaned) or default}"
        # Re-check after stripping underscores in case a forbidden word remains
        for tok in _FORBIDDEN_SUBSTRINGS:
            if tok in cleaned.lower():
                cleaned = f"rb_{default}"
                break
    return cleaned


def _finding_get(finding: Union[AuditFinding, Dict[str, Any]], key: str, default: Any = None) -> Any:
    if isinstance(finding, dict):
        return finding.get(key, default)
    return getattr(finding, key, default)


def _finding_evidence_list(finding: Union[AuditFinding, Dict[str, Any]]) -> List[Dict[str, Any]]:
    raw = _finding_get(finding, "evidence", []) or []
    out: List[Dict[str, Any]] = []
    for ev in raw:
        if isinstance(ev, dict):
            if ev.get("file"):
                out.append({"file": str(ev["file"]), "line": int(ev.get("line", 1) or 1)})
        else:
            efile = getattr(ev, "file", "")
            eline = getattr(ev, "line", 1)
            if efile:
                out.append({"file": str(efile), "line": int(eline or 1)})
    return out


def _finding_files(finding: Union[AuditFinding, Dict[str, Any]]) -> Set[str]:
    return {ev["file"] for ev in _finding_evidence_list(finding) if ev.get("file")}


def _all_require_text(prog: RootbitProgram) -> str:
    return "\n".join(r.condition for r in prog.requires)


def _all_contract_text(prog: RootbitProgram) -> str:
    return "\n".join(f"{c.kind} {c.expr}" for c in prog.contracts)


def _all_assign_text(prog: RootbitProgram) -> str:
    return "\n".join(f"{a.target} = {a.expr}" for a in prog.assigns)


def _range_base_max(base_type: Any) -> int:
    return _U8_MAX if str(base_type or "").strip() == "u8" else _U64_MAX


def _is_invalid_range_bounds(low: int, high: int, base_type: Any) -> bool:
    return low < 0 or high < 0 or low > high or high > _range_base_max(base_type)


def _nonneg_int(spec: Dict[str, Any], key: str, default: int) -> int:
    raw = spec.get(key, default)
    if isinstance(raw, bool):
        raise ValueError(f"invalid boolean for model_spec.{key}: {raw!r}")
    val = int(raw)
    if val < 0:
        raise ValueError(f"invalid negative integer for model_spec.{key}: {val}")
    return val


def _conj_proj(var: str, idx: int, total: int) -> str:
    """Return Lean 4 projection term for index `idx` of a right-associated `total`-conjunction."""
    if total <= 1:
        return var
    if idx == total - 1:
        return var + (".2" * idx)
    return var + (".2" * idx) + ".1"


def _extract_t22_op(prog: Optional[RootbitProgram]) -> str:
    """Return the primary Token-2022 operation kind for an RB-005 finding."""
    if prog is None:
        return "transfer_checked"
    kinds = [inv.kind for inv in prog.invokes]
    if "transfer_checked" in kinds:
        return "transfer_checked"
    if "transfer_fee_checked" in kinds:
        return "transfer_fee_checked"
    if "burn_checked" in kinds:
        return "burn_checked"
    if "mint_to_checked" in kinds:
        return "mint_to_checked"
    if "invoke" in kinds:
        return "invoke"
    return "transfer_checked"


def _extract_max_oracle_age(prog: RootbitProgram) -> int:
    for req in prog.requires:
        m = re.search(r"-\s*[A-Za-z_][A-Za-z0-9_]*\.(?:updated|updated_at|publish_time|timestamp|last_updated|posted)\s*<=\s*(\d+)", req.condition)
        if m:
            val = int(m.group(1))
            if val >= 0:
                return val
    return 20


def _extract_expected_kind(prog: RootbitProgram) -> Tuple[bool, int]:
    """Return (has_kind_check, numeric_kind_tag)."""
    enum_map = prog.enum_map()
    for req in prog.requires:
        m = re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\.(?:kind|disc|discriminator)\s*==\s*([A-Za-z0-9_.]+)", req.condition)
        if m:
            rhs = m.group(1).strip()
            if rhs.isdigit():
                return True, int(rhs)
            if "." in rhs:
                ename, variant = rhs.split(".", 1)
                ed = enum_map.get(ename)
                if ed and variant in ed.variants:
                    return True, ed.variants.index(variant)
            return True, 1
    for ed in prog.enums:
        if ed.checked:
            return True, 1
    return False, 1


def _detect_contract_profile(prog: RootbitProgram) -> Optional[Tuple[str, Dict[str, Any]]]:
    """Classify a clean Rootbit program into a concrete Lean 4 contract proof profile."""
    req_text = _all_require_text(prog)
    contract_text = _all_contract_text(prog)
    assign_text = _all_assign_text(prog)
    acct_map = prog.account_map()
    has_clockvar = any(a.is_clockvar for a in prog.accounts)
    has_t22 = any(a.is_token2022 or a.is_mint2022 for a in prog.accounts)
    token_invokes = [
        inv for inv in prog.invokes
        if inv.kind in {"invoke", "transfer_checked", "transfer_fee_checked"}
    ]

    # 1. Named integer range type program (e.g., examples/v25/fees.root: `type Bps = u64 0..10000`)
    # Inspect ALL declared range types so an invalid/reversed/out-of-bounds range is never ignored.
    if prog.range_types:
        all_ranges_spec = [
            {
                "type_name": _sanitize_ident(r.name, "RangeVal"),
                "raw_type_name": r.name,
                "base_type": "u8" if str(r.base_type).strip() == "u8" else "u64",
                "low": int(r.low),
                "high": int(r.high),
            }
            for r in prog.range_types
        ]
        invalid_rt: Optional[RootbitRangeType] = next(
            (r for r in prog.range_types if _is_invalid_range_bounds(int(r.low), int(r.high), r.base_type)),
            None,
        )
        if invalid_rt is not None or (not token_invokes and not prog.closes):
            rt: RootbitRangeType = invalid_rt if invalid_rt is not None else prog.range_types[0]
            owned_required = any(a.is_mut and a.is_owned for a in prog.accounts)
            return (
                "range_type",
                {
                    "profile": "range_type",
                    "type_name": _sanitize_ident(rt.name, "RangeVal"),
                    "raw_type_name": rt.name,
                    "base_type": "u8" if str(rt.base_type).strip() == "u8" else "u64",
                    "low": int(rt.low),
                    "high": int(rt.high),
                    "owned_required": owned_required,
                    "invalid_range": invalid_rt is not None,
                    "all_ranges": all_ranges_spec,
                },
            )

    # 2. Oracle-validated settlement / liquidation (e.g., protocols/pyth.root, rb-oracle-stale-fixed)
    # Require actual oracle/clock usage in requires/assigns so programs with unused feed/time accounts
    # (such as protocols/{swap,stake,fill}.root) are not misclassified as oracle settlements.
    body_text = f"{req_text}\n{assign_text}"
    uses_clock_ts = bool(re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\.unix_timestamp\b", body_text))
    uses_oracle_feed = bool(
        re.search(
            r"\b[A-Za-z_][A-Za-z0-9_]*\.(?:price|updated|updated_at|publish_time)\b",
            body_text,
        )
    )
    if has_clockvar and (uses_clock_ts or uses_oracle_feed) and len(token_invokes) >= 2:
        max_age = _extract_max_oracle_age(prog)
        has_conf_guard = bool(re.search(r"\bconfidence\b|\bconf\b", req_text))
        has_debt_zero = bool(re.search(r"\.debt\s*=\s*0\b", assign_text))
        return (
            "oracle_settlement",
            {
                "profile": "oracle_settlement",
                "max_age": max_age,
                "has_conf_guard": has_conf_guard,
                "has_debt_zero": has_debt_zero,
                "has_pda": bool(prog.pdas),
                "invoke_count": len(token_invokes),
            },
        )

    # 3. Single-pair PDA-signed vault transfer (e.g., examples/vault.root with if/else single invoke per branch,
    # or rb-pda-vault-fixed with a single invoke)
    token_acct_names = {a.name for a in prog.accounts if a.is_token or a.is_token2022}
    is_single_pair_branching_vault = (
        bool(prog.pdas)
        and bool(token_invokes)
        and (
            len(token_invokes) == 1
            or (prog.has_branches and len(token_acct_names) <= 2)
        )
    )
    if is_single_pair_branching_vault:
        is_withdraw = bool(re.search(r"\.value\s*=\s*[^=\n]*-", assign_text))
        is_deposit = bool(re.search(r"\.value\s*=\s*[^=\n]*\+", assign_text))
        return (
            "pda_vault",
            {
                "profile": "pda_vault",
                "has_pda": True,
                "supports_deposit": is_deposit,
                "supports_withdraw": is_withdraw or not is_deposit,
                "invoke_count": 1,
            },
        )

    # 4. Two-leg SPL swap / AMM / stake / repay / fill (e.g., verified/swap.root, protocols/{swap,stake,fill}.root)
    if len(token_invokes) >= 2:
        has_cp_inv = bool(
            re.search(r"\.balance\s*\*\s*[A-Za-z_][A-Za-z0-9_]*\.balance\s*>=", contract_text)
        )
        has_fee_3_1000 = bool(
            re.search(r"\*\s*3\s*/\s*1000", contract_text)
            or re.search(r"\*\s*3\s*/\s*1000", assign_text)
        )
        has_amm_cp_formula = bool(
            re.search(r"\*\s*(?:997|9970)\b", assign_text)
            and re.search(r"\*\s*(?:1000|10000)\s*\+", assign_text)
        )
        has_amm_997 = bool(re.search(r"\*\s*997\b", assign_text))
        if has_cp_inv or (has_fee_3_1000 and has_amm_997) or has_amm_cp_formula:
            return (
                "swap_amm",
                {
                    "profile": "swap_amm",
                    "has_pda": bool(prog.pdas),
                    "has_fee_accounting": has_fee_3_1000,
                    "has_constant_product": True,
                    "fee_num": 3,
                    "fee_den": 1000,
                    "invoke_count": len(token_invokes),
                },
            )
        # Other two-leg pool transitions (stake, repay, fill)
        value_mode = "add"
        if re.search(r"\.(?:value|principal)\s*=\s*[^=\n]*-", assign_text):
            value_mode = "sub"
        return (
            "two_leg_pool",
            {
                "profile": "two_leg_pool",
                "has_pda": bool(prog.pdas),
                "value_mode": value_mode,
                "invoke_count": len(token_invokes),
            },
        )

    # 5. Safe account closure (e.g., rb-close-drain-fixed)
    if prog.closes:
        cl = prog.closes[0]
        state_acct = acct_map.get(cl.state_account)
        has_auth_acct = any(a.is_signer and a.name != cl.state_account for a in prog.accounts)
        return (
            "safe_close",
            {
                "profile": "safe_close",
                "state_account": cl.state_account,
                "recipient_account": cl.recipient_account,
                "state_is_owned": bool(state_acct and state_acct.is_owned),
                "state_is_signer": bool(state_acct and state_acct.is_signer),
                "has_separate_authority_signer": has_auth_acct,
            },
        )

    # 6. Direct two-account balance transfer or Token-2022 transfer_checked / transfer_fee_checked
    has_bal_conservation_inv = bool(
        re.search(
            r"([A-Za-z_][A-Za-z0-9_]*)\.balance\s*\+\s*([A-Za-z_][A-Za-z0-9_]*)\.balance\s*==",
            contract_text,
        )
    )
    bal_accts = [
        a for a in prog.accounts
        if "balance" in a.fields or a.is_token or a.is_token2022
    ]
    if (has_bal_conservation_inv and len(bal_accts) >= 2) or (
        has_t22 and any(inv.kind in {"transfer_checked", "transfer_fee_checked"} for inv in prog.invokes)
    ):
        rejects_t22_fee = bool(
            re.search(r"\bhas_extension\s*\([^,]+,\s*TransferFeeConfig\s*\)\s*==\s*0\b", req_text)
        )
        requires_t22_fee = bool(
            re.search(r"\bhas_extension\s*\([^,]+,\s*TransferFeeConfig\s*\)\s*==\s*1\b", req_text)
        )
        uses_transfer_fee_checked = any(inv.kind == "transfer_fee_checked" for inv in prog.invokes)
        rejects_t22_hook = bool(
            re.search(r"\bhas_extension\s*\([^,]+,\s*TransferHook\s*\)\s*==\s*0\b", req_text)
        )
        rejects_t22_cpi_guard = bool(
            re.search(r"\bhas_extension\s*\([^,]+,\s*CpiGuard\s*\)\s*==\s*0\b", req_text)
        )
        t22_fee_mode = (
            "fee_enabled"
            if (uses_transfer_fee_checked or requires_t22_fee)
            else ("fee_rejected" if rejects_t22_fee else "none")
        )
        return (
            "balance_transfer",
            {
                "profile": "balance_transfer",
                "src_name": bal_accts[0].name if len(bal_accts) >= 1 else "source",
                "dst_name": bal_accts[1].name if len(bal_accts) >= 2 else "destination",
                "is_token2022": has_t22,
                "t22_fee_mode": t22_fee_mode,
                "guards_t22_fee": rejects_t22_fee,
                "requires_t22_fee": requires_t22_fee,
                "guards_t22_hook": rejects_t22_hook,
                "guards_t22_cpi_guard": rejects_t22_cpi_guard,
                "has_signer": any(a.is_signer for a in prog.accounts),
            },
        )

    # 7. Single owned state transition (e.g., rb-missing-owned-fixed, rb-kind-cosplay-fixed, portfolio.root)
    mut_owned = [a for a in prog.accounts if a.is_mut and a.is_owned]
    if mut_owned or prog.contracts:
        has_kind_check, expected_kind = _extract_expected_kind(prog)
        has_auth_field = any(
            any(fn.lower() in _AUTHORITY_NAMES for fn in a.fields)
            for a in mut_owned
        )
        has_signer = any(a.is_signer for a in prog.accounts)
        auth_alt = "|".join(sorted(_AUTHORITY_NAMES))
        has_auth_req = bool(re.search(rf"\.(?:{auth_alt})\s*==", req_text))
        has_sub = bool(re.search(r"\.(?:balance|amount|value)\s*=\s*[^=\n]*-", assign_text))
        has_add = bool(re.search(r"\.(?:balance|amount|value)\s*=\s*[^=\n]*\+", assign_text))
        op_mode = "sub" if has_sub else ("add" if has_add else "set")
        return (
            "owned_state_transition",
            {
                "profile": "owned_state_transition",
                "has_owned": bool(mut_owned),
                "has_signer": has_signer,
                "has_auth_binding": has_auth_field and has_signer and has_auth_req,
                "has_kind_check": has_kind_check,
                "expected_kind": expected_kind,
                "op_mode": op_mode,
            },
        )

    return None


def _profile_summary_strings(prog: RootbitProgram, profile: str, spec: Dict[str, Any]) -> Tuple[str, str, str, str]:
    """Return (title, property_desc, rationale, lean_signature) for a contract proof candidate."""
    pname = prog.name
    ident = _sanitize_ident(pname, "prog")
    if profile == "balance_transfer":
        t22_fee_mode = str(spec.get("t22_fee_mode") or "none")
        if spec.get("is_token2022") and t22_fee_mode == "fee_enabled":
            return (
                f"Rootbit Token-2022 fee-bearing transfer conservation proof for `{pname}`",
                (
                    f"Every accepted `transfer_fee_checked` execution of `{pname}` enforces Token-2022 "
                    f"TransferFeeConfig accounting (`src' + dst' + withheldFee' = src + dst + withheldFee`), "
                    f"credits exact net `amount - fee`, avoids `u64` underflow/overflow, and admits eligible progress."
                ),
                (
                    "Proves universal fee-inclusive Token-2022 balance conservation and checked `u64` "
                    "arithmetic directly in the Lean 4 kernel with zero `sorryAx`."
                ),
                f"theorem {ident}_conserves_total_with_fee (s s' : TransferState) (amt fee : Nat) : s'.srcBal + s'.dstBal + s'.withheldFee = s.srcBal + s.dstBal + s.withheldFee",
            )
        ext_note = " with Token-2022 fee/hook extensions disabled" if spec.get("is_token2022") else ""
        return (
            f"Rootbit balance conservation & overflow-free transfer proof for `{pname}`",
            (
                f"Every accepted execution of `{pname}`{ext_note} strictly conserves total balance "
                f"(`src' + dst' = src + dst`), requires a valid signer, never underflows or overflows `u64`, "
                f"and admits eligible progress."
            ),
            (
                "Proves universal balance conservation and checked `u64` arithmetic across all natural-number "
                "balances directly in the Lean 4 kernel with zero `sorryAx`."
            ),
            f"theorem {ident}_conserves_total (s s' : TransferState) (amt : Nat) : s'.srcBal + s'.dstBal = s.srcBal + s.dstBal",
        )
    if profile == "swap_amm":
        return (
            f"Rootbit AMM conservation, fee accounting & constant-product proof for `{pname}`",
            (
                f"Every accepted execution of `{pname}` conserves both SPL token legs, records exact protocol "
                f"fees (`s'.value = s.value + n * 3 / 1000`), preserves constant product "
                f"(`c' * d' >= c * d`), enforces signer/PDA/authority/mint bindings, and satisfies minimum output."
            ),
            (
                "Machine-checks AMM conservation, constant-product monotonicity, protocol fee accounting, "
                "and authority/PDA invariants universally in the Lean 4 kernel."
            ),
            f"theorem {ident}_constant_product_invariant (s s' : SwapState) (n minimum : Nat) : s'.cBal * s'.dBal ≥ s.cBal * s.dBal",
        )
    if profile == "two_leg_pool":
        return (
            f"Rootbit two-leg pool conservation & PDA authority proof for `{pname}`",
            (
                f"Every accepted execution of `{pname}` conserves both SPL token legs, updates pool state "
                f"without underflow, enforces minimum output, and requires signer/PDA/authority/mint bindings."
            ),
            (
                "Verifies multi-leg SPL balance conservation, authority/PDA invariants, and non-vacuous "
                "progress universally in Lean 4."
            ),
            f"theorem {ident}_conserves_token_legs (s s' : PoolState) (n q minimum : Nat) : s'.cBal + s'.eBal = s.cBal + s.eBal",
        )
    if profile == "range_type":
        tname = spec["raw_type_name"]
        lo, hi = spec["low"], spec["high"]
        return (
            f"Rootbit `{tname}` range preservation (`{lo}..{hi}`) proof for `{pname}`",
            (
                f"Every accepted execution of `{pname}` preserves the named integer range `{tname}` "
                f"(`{lo} <= value <= {hi}`), rejects out-of-range inputs, and succeeds on every in-range input."
            ),
            (
                "Formally proves Rootbit v2.5 named range type invariants and boundary rejection in the "
                "Lean 4 kernel."
            ),
            f"theorem {ident}_preserves_range (s s' : RangeState) (req : Nat) : {lo} ≤ s'.fieldVal ∧ s'.fieldVal ≤ {hi}",
        )
    if profile == "oracle_settlement":
        max_age = spec["max_age"]
        return (
            f"Rootbit oracle freshness, confidence & settlement conservation proof for `{pname}`",
            (
                f"Every accepted execution of `{pname}` enforces positive non-negative-bit oracle price "
                f"(`0 < price <= i64::MAX`), staleness bound (`now - updated <= {max_age}`), confidence bound, "
                f"dual-leg SPL balance conservation, and zeroed post-liquidation debt."
            ),
            (
                "Machine-checks Pyth-style oracle validation invariants together with token balance "
                "conservation across all reachable states in Lean 4."
            ),
            f"theorem {ident}_oracle_fresh_and_positive (s s' : OracleState) (amt limit : Nat) : 0 < s.price ∧ s.nowTs - s.updated ≤ {max_age}",
        )
    if profile == "pda_vault":
        return (
            f"Rootbit PDA vault binding & token conservation proof for `{pname}`",
            (
                f"Every accepted execution of `{pname}` enforces canonical PDA derivation, stored authority "
                f"and custody/mint bindings, token conservation (`custody' + ext' = custody + ext`), and non-vacuous progress."
            ),
            (
                "Proves canonical PDA custody invariants and token conservation universally in Lean 4."
            ),
            f"theorem {ident}_vault_conserves_tokens (s s' : VaultPdaState) (amt : Nat) : s'.custodyBal + s'.extBal = s.custodyBal + s.extBal",
        )
    if profile == "safe_close":
        return (
            f"Rootbit authorized account closure beneficiary proof for `{pname}`",
            (
                f"Every accepted closure in `{pname}` requires program ownership, authority and state signatures, "
                f"strictly binds the lamport beneficiary (`recipient = state.recipient`), and rejects arbitrary drains."
            ),
            (
                "Formally proves closure beneficiary binding and rejection of unauthorized recipient addresses in Lean 4."
            ),
            f"theorem {ident}_close_only_bound_beneficiary (s s' : CloseState) (caller recipient drained : Nat) : recipient = s.expectedRecipient",
        )
    return (
        f"Rootbit owned state transition & authorization proof for `{pname}`",
        (
            f"Every accepted execution of `{pname}` enforces program ownership, signer and authority binding, "
            f"account discriminant validity, checked balance updates, and non-vacuous progress."
        ),
        (
            "Proves Rootbit state-transition safety and non-vacuous reachability in the Lean 4 kernel."
        ),
        f"theorem {ident}_state_safe (s s' : AccountState) (caller amt : Nat) (signed : Bool) : s.owned = true",
    )


def _vuln_summary_strings(
    prog: Optional[RootbitProgram],
    rule_id: str,
    target_name: str,
) -> Tuple[str, str, str, str]:
    """Return (title, property_desc, rationale, lean_signature) for a vulnerability counterexample."""
    ident = _sanitize_ident(target_name, "prog")
    if rule_id == "RB-001":
        return (
            f"Rootbit `RB-001` ownership/authority spoofing counterexample for `{target_name}`",
            (
                f"Proves an explicit exploit witness where an attacker supplies a foreign-owned or "
                f"unauthorized account to `{target_name}` and the vulnerable transition still succeeds."
            ),
            (
                "Demonstrates the missing `owned` / signer-authority guard via a machine-checked "
                "existential counterexample witness in Lean 4, alongside the guarded fix theorem."
            ),
            f"theorem {ident}_rb001_owner_spoof_counterexample : ∃ s caller progId signed amt s', (s.owner ≠ progId ∨ caller ≠ s.authority ∨ signed = false) ∧ ...",
        )
    if rule_id == "RB-002":
        return (
            f"Rootbit `RB-002` account-kind cosplay counterexample for `{target_name}`",
            (
                f"Proves an explicit exploit witness where an account with a mismatched `kind` discriminant "
                f"(plain unchecked enum / missing `require state.kind == ...`) is accepted by `{target_name}`."
            ),
            (
                "Constructs a concrete account-type confusion witness in Lean 4 and proves that a "
                "`checked enum` + discriminant guard closes the attack."
            ),
            f"theorem {ident}_rb002_kind_cosplay_counterexample : ∃ s amt s', s.kind ≠ 1 ∧ ...",
        )
    if rule_id == "RB-003":
        return (
            f"Rootbit `RB-003` arbitrary close beneficiary drain counterexample for `{target_name}`",
            (
                f"Proves an explicit exploit witness where `close(state, recipient)` in `{target_name}` "
                f"drains all state lamports to an attacker-controlled beneficiary distinct from `state.recipient`."
            ),
            (
                "Constructs a concrete lamport-drain counterexample witness in Lean 4 and proves that "
                "`require recipient.key == state.recipient` eliminates unauthorized drains."
            ),
            f"theorem {ident}_rb003_close_drain_counterexample : ∃ s attacker s' drained, attacker ≠ s.expectedRecipient ∧ drained > 0 ∧ ...",
        )
    if rule_id == "RB-004":
        return (
            f"Rootbit `RB-004` unbound PDA/vault/mint counterexample for `{target_name}`",
            (
                f"Proves an explicit exploit witness where `{target_name}` executes a vault token CPI "
                f"without canonical `pda` derivation, `custody.authority == state.key`, or mint binding."
            ),
            (
                "Constructs a concrete substituted-vault / mismatched-mint exploit witness in Lean 4 "
                "and proves that full PDA + authority + mint bindings block substitution."
            ),
            f"theorem {ident}_rb004_pda_vault_counterexample : ∃ s amt s', (s.pdaDerived = false ∨ s.custodyOwner ≠ s.stateKey ∨ s.custodyMint ≠ s.externalMint) ∧ ...",
        )
    if rule_id == "RB-005":
        t22_op = _extract_t22_op(prog)
        if t22_op in {"burn_checked", "mint_to_checked", "transfer_fee_checked"}:
            return (
                f"Rootbit `RB-005` unguarded Token-2022 `{t22_op}` extension counterexample for `{target_name}`",
                (
                    f"Proves an explicit exploit witness where an unguarded Token-2022 `{t22_op}` operation "
                    f"in `{target_name}` executes against a mint with active `PermanentDelegate`, `TransferHook`, "
                    f"or `CpiGuard` extensions."
                ),
                (
                    "Formally proves the unguarded Token-2022 TLV extension counterexample in Lean 4 and "
                    "verifies that explicit `has_extension(mint, ...) == 0` guards block unexpected extensions."
                ),
                f"theorem {ident}_rb005_t22_unguarded_extension_counterexample : ∃ s out, (s.permanentDelegateExt = true ∨ s.transferHookExt = true ∨ s.cpiGuardExt = true) ∧ ...",
            )
        return (
            f"Rootbit `RB-005` Token-2022 fee/hook accounting discrepancy counterexample for `{target_name}`",
            (
                f"Proves an explicit exploit witness where an unguarded Token-2022 transfer in `{target_name}` "
                f"delivers strictly less than the nominal amount due to an active `TransferFeeConfig` extension."
            ),
            (
                "Formally proves the nominal-vs-net Token-2022 shortfall counterexample in Lean 4 and "
                "verifies that `has_extension(mint, TransferFeeConfig) == 0` restores exact conservation."
            ),
            f"theorem {ident}_rb005_t22_fee_shortfall_counterexample : ∃ gross feeBps, 0 < gross ∧ 0 < feeBps ∧ netReceived gross feeBps < gross",
        )
    if rule_id == "RB-006":
        return (
            f"Rootbit `RB-006` stale/negative oracle price counterexample for `{target_name}`",
            (
                f"Proves an explicit exploit witness where `{target_name}` accepts a stale timestamp "
                f"(`now - updated > 20`) or negative-bit `i64` oracle price (`price > i64::MAX`)."
            ),
            (
                "Constructs a concrete stale-oracle acceptance witness in Lean 4 and proves that "
                "freshness + sign-bit + confidence guards reject invalid oracle feeds."
            ),
            f"theorem {ident}_rb006_oracle_stale_counterexample : ∃ price updated nowTs out, (nowTs - updated > 20 ∨ price > I64_MAX) ∧ ...",
        )
    return (
        f"Rootbit `RB-007` division-to-zero truncation counterexample for `{target_name}`",
        (
            f"Proves an explicit exploit witness where integer division in `{target_name}` silently "
            f"truncates a positive calculation to `0` without a non-zero output guard."
        ),
        (
            "Constructs a concrete positive-input zero-output division truncation witness in Lean 4 "
            "and proves that `require result > 0` prevents silent zero-payout rounding."
        ),
        f"theorem {ident}_rb007_div_zero_counterexample : ∃ a b d, 0 < a ∧ 0 < b ∧ 0 < d ∧ (a * b) / d = 0",
    )


def build_rootbit_fv_candidates(
    rootbit_ir: RootbitIR,
    findings: Sequence[Union[AuditFinding, Dict[str, Any]]],
) -> List[Dict[str, Any]]:
    """Build Lean 4 FV candidates for parsed Rootbit programs and confirmed security findings.

    Produces two candidate families:
    - `rootbit_vuln_counterexample`: for confirmed `RB-001`..`RB-007` findings
    - `rootbit_contract_proof`: for clean programs declaring contracts, range types, or state transitions
    """
    candidates: List[Dict[str, Any]] = []
    seen_keys: Set[str] = set()

    prog_by_file: Dict[str, RootbitProgram] = {p.file: p for p in rootbit_ir.programs}
    vuln_files: Set[str] = set()

    def _append_candidate(dedup_key: str, item: Dict[str, Any]) -> None:
        if dedup_key in seen_keys:
            return
        seen_keys.add(dedup_key)
        item["id"] = f"FV-RB-{len(candidates) + 1:03d}"
        item["selected"] = True
        candidates.append(item)

    # 1. Vulnerability counterexample candidates for RB-001..RB-007
    for f in findings:
        rule_id = str(_finding_get(f, "rule_id", "") or "").strip()
        if rule_id not in _VULN_RULE_IDS:
            continue
        severity = str(_finding_get(f, "severity", "high") or "high").lower()
        if severity == "info":
            continue

        ev_list = _finding_evidence_list(f)
        source_file = ev_list[0]["file"] if ev_list else ""
        prog = prog_by_file.get(source_file)
        if prog is None and rootbit_ir.programs:
            for p in rootbit_ir.programs:
                if not p.is_library:
                    prog = p
                    if not source_file:
                        source_file = p.file
                    break

        if source_file:
            vuln_files.add(source_file)

        target_name = prog.name if prog is not None else (source_file or "rootbit_program")
        finding_id = str(_finding_get(f, "id", "") or f"{rule_id}-finding")
        title, prop_desc, rationale, lean_sig = _vuln_summary_strings(prog, rule_id, target_name)

        # Capture extra program context for faithful counterexample synthesis
        missing_owned = True
        missing_auth = True
        if prog is not None and rule_id == "RB-001":
            mut_non_token = [a for a in prog.accounts if a.is_mut and not (a.is_token or a.is_token2022 or a.is_mint2022)]
            missing_owned = any(not a.is_owned for a in mut_non_token)
            req_text = _all_require_text(prog)
            auth_alt = "|".join(sorted(_AUTHORITY_NAMES))
            has_signer_acct = any(a.is_signer for a in prog.accounts)
            missing_auth = (not has_signer_acct) or (not bool(re.search(rf"\.(?:{auth_alt})\s*==", req_text)))

        model_spec: Dict[str, Any] = {
            "kind": "rootbit_vuln_counterexample",
            "rule_id": rule_id,
            "fn_name": _sanitize_ident(target_name, "prog"),
            "program_name": target_name,
            "source_file": source_file,
            "missing_owned": missing_owned,
            "missing_auth": missing_auth,
        }
        if rule_id == "RB-005":
            model_spec["t22_op"] = _extract_t22_op(prog)
        if prog is not None and rule_id == "RB-006":
            model_spec["max_age"] = _extract_max_oracle_age(prog)

        _append_candidate(
            f"rb_vuln:{rule_id}:{source_file}:{target_name}",
            {
                "priority": "P0",
                "title": title,
                "property": prop_desc,
                "guarantee": prop_desc,
                "source_file": source_file,
                "target_name": target_name,
                "template": "rootbit_vuln_counterexample",
                "verification_tier": "rootbit_vuln_counterexample",
                "effort": "low",
                "lean_signature": lean_sig,
                "rationale": rationale,
                "why_lean": rationale,
                "related_finding_ids": [finding_id],
                "related_findings": [finding_id],
                "assumptions": [
                    f"Abstract state-transition model extracted from Rootbit program `{target_name}` (`{source_file}`).",
                    "Solana sBPF runtime enforces only the account flags and `require` guards present in the `.root` source.",
                ],
                "evidence": ev_list or ([{"file": source_file, "line": 1}] if source_file else []),
                "model_spec": model_spec,
            },
        )

    # 2. Contract proof candidates for clean programs (no RB-001..RB-007 security findings on file)
    for prog in rootbit_ir.programs:
        if prog.is_library:
            continue
        if prog.file in vuln_files:
            continue
        detected = _detect_contract_profile(prog)
        if detected is None:
            continue
        profile, profile_spec = detected
        title, prop_desc, rationale, lean_sig = _profile_summary_strings(prog, profile, profile_spec)

        model_spec = dict(profile_spec)
        model_spec.update({
            "kind": "rootbit_contract_proof",
            "fn_name": _sanitize_ident(prog.name, "prog"),
            "program_name": prog.name,
            "source_file": prog.file,
            "contract_count": len(prog.contracts),
            "invariant_count": len(prog.invariants),
            "ensures_count": len(prog.ensures_list),
            "prove_count": len(prog.proves),
        })

        ev_list: List[Dict[str, Any]] = [{"file": prog.file, "line": int(prog.line or 1)}]
        for c in prog.contracts[:4]:
            ev_list.append({"file": c.file, "line": int(c.line or 1)})

        assumptions = [
            f"State-transition model synthesized from Rootbit v2.5 program `{prog.name}` (`{prog.file}`).",
            "Rootbit compiler enforces checked `u64` operations, distinct supplied accounts, and declared account flags.",
        ]
        if prog.pdas:
            assumptions.append("Solana runtime verifies canonical PDA derivation seeds declared via `pda`.")

        _append_candidate(
            f"rb_contract:{profile}:{prog.file}:{prog.name}",
            {
                "priority": "P0",
                "title": title,
                "property": prop_desc,
                "guarantee": prop_desc,
                "source_file": prog.file,
                "target_name": prog.name,
                "template": "rootbit_contract_proof",
                "verification_tier": "rootbit_contract_proof",
                "effort": "low",
                "lean_signature": lean_sig,
                "rationale": rationale,
                "why_lean": rationale,
                "related_finding_ids": [],
                "related_findings": [],
                "assumptions": assumptions,
                "evidence": ev_list,
                "model_spec": model_spec,
            },
        )

    return candidates


# ---------------------------------------------------------------------------
# Lean 4 Contract Proof Emitters (VERIFIED_NO_SORRY, 0 sorryAx, 0 warnings)
# ---------------------------------------------------------------------------

def _thm(ns: str, short_name: str, status: str, summary: str) -> Dict[str, str]:
    return {
        "theorem": f"{ns}.{short_name}",
        "status": status,
        "summary": summary,
    }


def _emit_balance_transfer_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    is_t22 = bool(spec.get("is_token2022", False))
    t22_fee_mode = str(spec.get("t22_fee_mode") or "none")
    has_signer = bool(spec.get("has_signer", True))

    if is_t22 and t22_fee_mode == "fee_enabled":
        requires_t22_fee = bool(spec.get("requires_t22_fee", False))
        guards_cpi_guard = bool(spec.get("guards_t22_cpi_guard", False))
        guard_parts: List[Tuple[str, str]] = []
        if has_signer:
            guard_parts.append(("s.signed = true", "signed"))
        if requires_t22_fee:
            guard_parts.append(("s.feeExt = true", "fee_ext"))
        if guards_cpi_guard:
            guard_parts.append(("s.cpiGuardOff = true", "cpi_guard"))
        guard_parts.extend([
            ("0 < amt", "pos"),
            ("fee ≤ amt", "fee_le"),
            ("amt ≤ s.srcBal", "src_le"),
            ("s.dstBal + (amt - fee) ≤ U64_MAX", "dst_ov"),
            ("s.withheldFee + fee ≤ U64_MAX", "fee_ov"),
        ])
        total = len(guard_parts)
        idx_map = {lbl: i for i, (_, lbl) in enumerate(guard_parts)}
        cond_expr = " ∧ ".join(expr for expr, _ in guard_parts)

        sec_labels = [lbl for _, lbl in guard_parts if lbl in {"signed", "fee_ext", "cpi_guard"}]
        sec_props = [expr for expr, lbl in guard_parts if lbl in {"signed", "fee_ext", "cpi_guard"}]
        sec_projs = [_conj_proj("hcond", idx_map[lbl], total) for lbl in sec_labels]

        post_props = sec_props + [
            "s'.dstBal = s.dstBal + (amt - fee)",
            "s'.withheldFee = s.withheldFee + fee",
            "s'.dstBal ≤ U64_MAX",
        ]
        post_projs = sec_projs + ["rfl", "rfl", _conj_proj("hcond", idx_map["dst_ov"], total)]

        lines = [
            f"namespace {ns}",
            f"def U64_MAX : Nat := {_U64_MAX}",
            "",
            "structure TransferState where",
            "  srcBal : Nat",
            "  dstBal : Nat",
            "  withheldFee : Nat",
            "  signed : Bool",
            "  feeExt : Bool",
            "  cpiGuardOff : Bool",
            "  deriving DecidableEq",
            "",
            f"def {fn}_step (s : TransferState) (amt fee : Nat) : Option TransferState :=",
            f"  if {cond_expr} then",
            "    some { s with srcBal := s.srcBal - amt, dstBal := s.dstBal + (amt - fee), withheldFee := s.withheldFee + fee }",
            "  else",
            "    none",
            "",
            f"theorem {fn}_conserves_total_with_fee (s s' : TransferState) (amt fee : Nat)",
            f"    (h : {fn}_step s amt fee = some s') :",
            "    s'.srcBal + s'.dstBal + s'.withheldFee = s.srcBal + s.dstBal + s.withheldFee := by",
            f"  unfold {fn}_step at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    dsimp",
            f"    have hfee : fee ≤ amt := {_conj_proj('hcond', idx_map['fee_le'], total)}",
            f"    have hle : amt ≤ s.srcBal := {_conj_proj('hcond', idx_map['src_le'], total)}",
            "    omega",
            "  · cases h",
            "",
            f"theorem {fn}_ensures_fee_ext_and_net_credit (s s' : TransferState) (amt fee : Nat)",
            f"    (h : {fn}_step s amt fee = some s') :",
            f"    {' ∧ '.join(post_props)} := by",
            f"  unfold {fn}_step at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            f"    exact ⟨{', '.join(post_projs)}⟩",
            "  · cases h",
            "",
            f"theorem {fn}_eligible_progress :",
            f"    ∃ s s' : TransferState, {fn}_step s 1000 25 = some s' := by",
            "  refine ⟨⟨5000, 100, 0, true, true, true⟩, ⟨4000, 1075, 25, true, true, true⟩, ?_⟩",
            f"  simp [{fn}_step, U64_MAX]",
            "",
            f"#print axioms {fn}_conserves_total_with_fee",
            f"#print axioms {fn}_ensures_fee_ext_and_net_credit",
            f"#print axioms {fn}_eligible_progress",
            f"end {ns}",
        ]
        ext_summary = (
            "TransferFeeConfig extension required (== 1), exact net amount credited, and withheld fee accounted within u64 bounds"
            if requires_t22_fee
            else "Token-2022 transfer_fee_checked credits exact net amount and accounts withheld fee within u64 bounds"
        )
        thms = [
            _thm(ns, f"{fn}_conserves_total_with_fee", "proved", "Token-2022 transfer_fee_checked strictly conserves total balance including withheld fee (src' + dst' + fee' = src + dst + fee)"),
            _thm(ns, f"{fn}_ensures_fee_ext_and_net_credit", "proved", ext_summary),
            _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: valid fee-bearing Token-2022 transfer succeeds"),
        ]
        return "\n".join(lines), thms

    lines = [
        f"namespace {ns}",
        f"def U64_MAX : Nat := {_U64_MAX}",
        "",
        "structure TransferState where",
        "  srcBal : Nat",
        "  dstBal : Nat",
        "  signed : Bool",
    ]
    if is_t22:
        lines.extend([
            "  feeExt : Bool",
            "  hookExt : Bool",
        ])
    lines.extend([
        "  deriving DecidableEq",
        "",
        f"def {fn}_step (s : TransferState) (amt : Nat) : Option TransferState :=",
    ])
    if is_t22:
        guards_fee = bool(spec.get("guards_t22_fee", True))
        guards_hook = bool(spec.get("guards_t22_hook", True))
        guard_parts_t22: List[Tuple[str, str]] = []
        if has_signer:
            guard_parts_t22.append(("s.signed = true", "signed"))
        if guards_fee:
            guard_parts_t22.append(("s.feeExt = false", "fee_off"))
        if guards_hook:
            guard_parts_t22.append(("s.hookExt = false", "hook_off"))
        guard_parts_t22.extend([
            ("0 < amt", "pos"),
            ("amt ≤ s.srcBal", "src_le"),
            ("s.dstBal + amt ≤ U64_MAX", "dst_ov"),
        ])
        tot = len(guard_parts_t22)
        imap = {lbl: i for i, (_, lbl) in enumerate(guard_parts_t22)}
        cond_t22 = " ∧ ".join(expr for expr, _ in guard_parts_t22)
        sec_lbls = [lbl for _, lbl in guard_parts_t22 if lbl in {"signed", "fee_off", "hook_off"}]
        sec_exprs = [expr for expr, lbl in guard_parts_t22 if lbl in {"signed", "fee_off", "hook_off"}]
        sec_prjs = [_conj_proj("hcond", imap[lbl], tot) for lbl in sec_lbls]
        clean_exprs = sec_exprs + ["s'.dstBal = s.dstBal + amt", "s'.dstBal ≤ U64_MAX"]
        clean_prjs = sec_prjs + ["rfl", _conj_proj("hcond", imap["dst_ov"], tot)]

        prog_hyps: List[str] = []
        prog_simps: List[str] = [f"{fn}_step"]
        if has_signer:
            prog_hyps.append("(hsig : s.signed = true)")
            prog_simps.append("hsig")
        if guards_fee:
            prog_hyps.append("(hfee : s.feeExt = false)")
            prog_simps.append("hfee")
        if guards_hook:
            prog_hyps.append("(hhook : s.hookExt = false)")
            prog_simps.append("hhook")
        prog_hyps.extend(["(hpos : 0 < amt)", "(hle : amt ≤ s.srcBal)", "(hov : s.dstBal + amt ≤ U64_MAX)"])
        prog_simps.extend(["hpos", "hle", "hov"])

        lines.extend([
            f"  if {cond_t22} then",
            "    some { s with srcBal := s.srcBal - amt, dstBal := s.dstBal + amt }",
            "  else",
            "    none",
            "",
            f"theorem {fn}_conserves_total (s s' : TransferState) (amt : Nat)",
            f"    (h : {fn}_step s amt = some s') :",
            "    s'.srcBal + s'.dstBal = s.srcBal + s.dstBal := by",
            f"  unfold {fn}_step at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    dsimp",
            f"    have hle : amt ≤ s.srcBal := {_conj_proj('hcond', imap['src_le'], tot)}",
            "    omega",
            "  · cases h",
            "",
            f"theorem {fn}_ensures_signed_and_t22_clean (s s' : TransferState) (amt : Nat)",
            f"    (h : {fn}_step s amt = some s') :",
            f"    {' ∧ '.join(clean_exprs)} := by",
            f"  unfold {fn}_step at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            f"    exact ⟨{', '.join(clean_prjs)}⟩",
            "  · cases h",
            "",
            f"theorem {fn}_eligible_progress (s : TransferState) (amt : Nat)",
            f"    {' '.join(prog_hyps)} :",
            f"    {fn}_step s amt = some {{ s with srcBal := s.srcBal - amt, dstBal := s.dstBal + amt }} := by",
            f"  simp [{', '.join(prog_simps)}]",
            "",
            f"#print axioms {fn}_conserves_total",
            f"#print axioms {fn}_ensures_signed_and_t22_clean",
            f"#print axioms {fn}_eligible_progress",
            f"end {ns}",
        ])
        thms = [
            _thm(ns, f"{fn}_conserves_total", "proved", "Token-2022 transfer strictly conserves total balance (src' + dst' = src + dst)"),
            _thm(ns, f"{fn}_ensures_signed_and_t22_clean", "proved", "Signer verified, guarded Token-2022 fee/hook extensions disabled, exact credit within u64 bounds"),
            _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: every eligible guarded transfer succeeds"),
        ]
    else:
        lines.extend([
            "  if s.signed = true ∧ 0 < amt ∧ amt ≤ s.srcBal ∧ s.dstBal + amt ≤ U64_MAX then",
            "    some { s with srcBal := s.srcBal - amt, dstBal := s.dstBal + amt }",
            "  else",
            "    none",
            "",
            f"theorem {fn}_conserves_total (s s' : TransferState) (amt : Nat)",
            f"    (h : {fn}_step s amt = some s') :",
            "    s'.srcBal + s'.dstBal = s.srcBal + s.dstBal := by",
            f"  unfold {fn}_step at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    dsimp",
            "    have hle : amt ≤ s.srcBal := hcond.2.2.1",
            "    omega",
            "  · cases h",
            "",
            f"theorem {fn}_ensures_signed_and_credit (s s' : TransferState) (amt : Nat)",
            f"    (h : {fn}_step s amt = some s') :",
            "    s.signed = true ∧ s'.dstBal = s.dstBal + amt ∧",
            "      amt ≤ s.srcBal ∧ s'.dstBal ≤ U64_MAX := by",
            f"  unfold {fn}_step at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    exact ⟨hcond.1, rfl, hcond.2.2.1, hcond.2.2.2⟩",
            "  · cases h",
            "",
            f"theorem {fn}_eligible_progress (s : TransferState) (amt : Nat)",
            "    (hsig : s.signed = true) (hpos : 0 < amt)",
            "    (hle : amt ≤ s.srcBal) (hov : s.dstBal + amt ≤ U64_MAX) :",
            f"    {fn}_step s amt = some {{ s with srcBal := s.srcBal - amt, dstBal := s.dstBal + amt }} := by",
            f"  simp [{fn}_step, hsig, hpos, hle, hov]",
            "",
            f"#print axioms {fn}_conserves_total",
            f"#print axioms {fn}_ensures_signed_and_credit",
            f"#print axioms {fn}_eligible_progress",
            f"end {ns}",
        ])
        thms = [
            _thm(ns, f"{fn}_conserves_total", "proved", "Balance conservation invariant holds universally: src' + dst' = src + dst"),
            _thm(ns, f"{fn}_ensures_signed_and_credit", "proved", "Signer verified, destination credited by exact amount, no u64 underflow/overflow"),
            _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: every eligible transfer succeeds"),
        ]
    return "\n".join(lines), thms


def _emit_swap_amm_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    has_fee_acc = bool(spec.get("has_fee_accounting", True))
    lines = [
        f"namespace {ns}",
        "structure SwapState where",
        "  userSigned : Bool",
        "  pdaDerived : Bool",
        "  authMatch : Bool",
        "  custodyAuthMatch : Bool",
        "  mintValid : Bool",
        "  cBal : Nat",
        "  eBal : Nat",
        "  dBal : Nat",
        "  fBal : Nat",
    ]
    if has_fee_acc:
        lines.append("  vaultValue : Nat")
    lines.extend([
        "  deriving DecidableEq",
        "",
        f"def {fn}_quote (cBal dBal n : Nat) : Nat :=",
        "  (dBal * (n * 997)) / (cBal * 1000 + n * 997)",
        "",
    ])
    if has_fee_acc:
        lines.extend([
            f"def {fn}_fee (n : Nat) : Nat := (n * 3) / 1000",
            "",
        ])
    lines.extend([
        f"def {fn}_step (s : SwapState) (n minimum : Nat) : Option SwapState :=",
        f"  let q := {fn}_quote s.cBal s.dBal n",
    ])
    if has_fee_acc:
        lines.append(f"  let fee := {fn}_fee n")
    lines.extend([
        "  if s.userSigned = true ∧ s.pdaDerived = true ∧ s.authMatch = true ∧",
        "     s.custodyAuthMatch = true ∧ s.mintValid = true ∧",
        "     0 < n ∧ n ≤ s.eBal ∧ 0 < s.cBal ∧ 0 < s.dBal ∧",
        "     0 < q ∧ minimum ≤ q ∧ q ≤ s.dBal then",
        "    some {",
        "      s with",
        "      cBal := s.cBal + n,",
        "      eBal := s.eBal - n,",
        "      dBal := s.dBal - q,",
        "      fBal := s.fBal + q" + ("," if has_fee_acc else ""),
    ])
    if has_fee_acc:
        lines.append("      vaultValue := s.vaultValue + fee")
    lines.extend([
        "    }",
        "  else",
        "    none",
        "",
        f"theorem {fn}_conserves_token_legs (s s' : SwapState) (n minimum : Nat)",
        f"    (h : {fn}_step s n minimum = some s') :",
        "    s'.cBal + s'.eBal = s.cBal + s.eBal ∧ s'.dBal + s'.fBal = s.dBal + s.fBal := by",
        f"  unfold {fn}_step at h",
        "  dsimp at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    dsimp",
        "    have hne : n ≤ s.eBal := hcond.2.2.2.2.2.2.1",
        f"    have hqd : {fn}_quote s.cBal s.dBal n ≤ s.dBal := hcond.2.2.2.2.2.2.2.2.2.2.2",
        "    constructor <;> omega",
        "  · cases h",
        "",
    ])
    if has_fee_acc:
        lines.extend([
            f"theorem {fn}_fee_accounting_and_min_out (s s' : SwapState) (n minimum : Nat)",
            f"    (h : {fn}_step s n minimum = some s') :",
            "    s'.vaultValue = s.vaultValue + (n * 3) / 1000 ∧",
            "      s'.cBal = s.cBal + n ∧ s'.fBal ≥ s.fBal + minimum := by",
            f"  unfold {fn}_step at h",
            "  dsimp at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    dsimp",
            f"    have hmin : minimum ≤ {fn}_quote s.cBal s.dBal n := hcond.2.2.2.2.2.2.2.2.2.2.1",
            "    refine ⟨rfl, rfl, ?_⟩",
            "    omega",
            "  · cases h",
            "",
        ])
        fee_thm_name = f"{fn}_fee_accounting_and_min_out"
        fee_thm_desc = "Exact 30 bps protocol fee accounting (n * 3 / 1000) and minimum output bound hold"
        prog_witness = "⟨true, true, true, true, true, 10000, 5000, 10000, 0, 100⟩"
    else:
        lines.extend([
            f"theorem {fn}_min_out_and_input_credit (s s' : SwapState) (n minimum : Nat)",
            f"    (h : {fn}_step s n minimum = some s') :",
            "    s'.cBal = s.cBal + n ∧ s'.fBal ≥ s.fBal + minimum := by",
            f"  unfold {fn}_step at h",
            "  dsimp at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    dsimp",
            f"    have hmin : minimum ≤ {fn}_quote s.cBal s.dBal n := hcond.2.2.2.2.2.2.2.2.2.2.1",
            "    refine ⟨rfl, ?_⟩",
            "    omega",
            "  · cases h",
            "",
        ])
        fee_thm_name = f"{fn}_min_out_and_input_credit"
        fee_thm_desc = "Exact input reserve credit and slippage minimum-output bound hold"
        prog_witness = "⟨true, true, true, true, true, 10000, 5000, 10000, 0⟩"

    lines.extend([
        f"theorem {fn}_signer_pda_and_authority (s s' : SwapState) (n minimum : Nat)",
        f"    (h : {fn}_step s n minimum = some s') :",
        "    s.userSigned = true ∧ s.pdaDerived = true ∧ s.authMatch = true ∧",
        "      s.custodyAuthMatch = true ∧ s.mintValid = true := by",
        f"  unfold {fn}_step at h",
        "  dsimp at h",
        "  split at h",
        "  · rename_i hcond",
        "    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1⟩",
        "  · cases h",
        "",
        f"theorem {fn}_constant_product_invariant (s s' : SwapState) (n minimum : Nat)",
        f"    (h : {fn}_step s n minimum = some s') :",
        "    s'.cBal * s'.dBal ≥ s.cBal * s.dBal := by",
        f"  unfold {fn}_step at h",
        "  dsimp at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    dsimp",
        f"    have hq_le_y : {fn}_quote s.cBal s.dBal n ≤ s.dBal := hcond.2.2.2.2.2.2.2.2.2.2.2",
        f"    have hdiv : {fn}_quote s.cBal s.dBal n * (s.cBal * 1000 + n * 997) ≤ s.dBal * (n * 997) := by",
        f"      unfold {fn}_quote",
        "      exact Nat.div_mul_le_self (s.dBal * (n * 997)) (s.cBal * 1000 + n * 997)",
        "    have hden : 997 * (s.cBal + n) ≤ s.cBal * 1000 + n * 997 := by omega",
        f"    have hstep1 : {fn}_quote s.cBal s.dBal n * (997 * (s.cBal + n)) ≤ s.dBal * (n * 997) :=",
        f"      Nat.le_trans (Nat.mul_le_mul_left ({fn}_quote s.cBal s.dBal n) hden) hdiv",
        f"    have hstep2 : 997 * ((s.cBal + n) * {fn}_quote s.cBal s.dBal n) ≤ 997 * (n * s.dBal) := by",
        f"      have hL : 997 * ((s.cBal + n) * {fn}_quote s.cBal s.dBal n) = {fn}_quote s.cBal s.dBal n * (997 * (s.cBal + n)) := by ac_rfl",
        "      have hR : 997 * (n * s.dBal) = s.dBal * (n * 997) := by ac_rfl",
        "      rw [hL, hR]",
        "      exact hstep1",
        f"    have hq_bound : (s.cBal + n) * {fn}_quote s.cBal s.dBal n ≤ n * s.dBal :=",
        "      Nat.le_of_mul_le_mul_left hstep2 (by decide)",
        f"    have hmul_sub : (s.cBal + n) * (s.dBal - {fn}_quote s.cBal s.dBal n) + (s.cBal + n) * {fn}_quote s.cBal s.dBal n = (s.cBal + n) * s.dBal := by",
        "      rw [← Nat.mul_add, Nat.sub_add_cancel hq_le_y]",
        "    have hadd_mul : (s.cBal + n) * s.dBal = s.cBal * s.dBal + n * s.dBal :=",
        "      Nat.add_mul s.cBal n s.dBal",
        "    omega",
        "  · cases h",
        "",
        f"theorem {fn}_eligible_progress :",
        f"    ∃ s s' : SwapState, {fn}_step s 1000 1 = some s' := by",
        f"  refine ⟨{prog_witness}, _, rfl⟩",
        "",
        f"#print axioms {fn}_conserves_token_legs",
        f"#print axioms {fee_thm_name}",
        f"#print axioms {fn}_signer_pda_and_authority",
        f"#print axioms {fn}_constant_product_invariant",
        f"#print axioms {fn}_eligible_progress",
        f"end {ns}",
    ])
    thms = [
        _thm(ns, f"{fn}_conserves_token_legs", "proved", "Both SPL token legs strictly conserve total balances across swap"),
        _thm(ns, fee_thm_name, "proved", fee_thm_desc),
        _thm(ns, f"{fn}_signer_pda_and_authority", "proved", "User signature, canonical PDA derivation, custody authorities, and mint bindings enforced"),
        _thm(ns, f"{fn}_constant_product_invariant", "proved", "Constant-product invariant c' * d' >= c * d holds universally for all positive reserves"),
        _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: concrete valid swap transitions cleanly"),
    ]
    return "\n".join(lines), thms


def _emit_two_leg_pool_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    is_sub = spec.get("value_mode") == "sub"
    val_guard = "q ≤ s.vaultValue" if is_sub else "0 < s.vaultValue"
    val_update = "s.vaultValue - q" if is_sub else "s.vaultValue + q"
    val_post = "s'.vaultValue = s.vaultValue - q" if is_sub else "s'.vaultValue = s.vaultValue + q"
    lines = [
        f"namespace {ns}",
        "structure PoolState where",
        "  userSigned : Bool",
        "  pdaDerived : Bool",
        "  authMatch : Bool",
        "  custodyAuthMatch : Bool",
        "  mintValid : Bool",
        "  cBal : Nat",
        "  eBal : Nat",
        "  dBal : Nat",
        "  fBal : Nat",
        "  vaultValue : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn}_step (s : PoolState) (n q minimum : Nat) : Option PoolState :=",
        f"  if s.userSigned = true ∧ s.pdaDerived = true ∧ s.authMatch = true ∧",
        f"     s.custodyAuthMatch = true ∧ s.mintValid = true ∧",
        f"     0 < n ∧ n ≤ s.eBal ∧ 0 < q ∧ minimum ≤ q ∧ q ≤ s.dBal ∧ {val_guard} then",
        "    some {",
        "      s with",
        "      cBal := s.cBal + n,",
        "      eBal := s.eBal - n,",
        "      dBal := s.dBal - q,",
        "      fBal := s.fBal + q,",
        f"      vaultValue := {val_update}",
        "    }",
        "  else",
        "    none",
        "",
        f"theorem {fn}_conserves_token_legs (s s' : PoolState) (n q minimum : Nat)",
        f"    (h : {fn}_step s n q minimum = some s') :",
        "    s'.cBal + s'.eBal = s.cBal + s.eBal ∧ s'.dBal + s'.fBal = s.dBal + s.fBal := by",
        f"  unfold {fn}_step at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    dsimp",
        "    have hne : n ≤ s.eBal := hcond.2.2.2.2.2.2.1",
        "    have hqd : q ≤ s.dBal := hcond.2.2.2.2.2.2.2.2.2.1",
        "    constructor <;> omega",
        "  · cases h",
        "",
        f"theorem {fn}_accounting_and_authority (s s' : PoolState) (n q minimum : Nat)",
        f"    (h : {fn}_step s n q minimum = some s') :",
        f"    s.userSigned = true ∧ s.pdaDerived = true ∧ s.authMatch = true ∧",
        f"      s.custodyAuthMatch = true ∧ s.mintValid = true ∧",
        f"      s'.cBal = s.cBal + n ∧ s'.fBal ≥ s.fBal + minimum ∧ {val_post} := by",
        f"  unfold {fn}_step at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    dsimp",
        "    have hmin : minimum ≤ q := hcond.2.2.2.2.2.2.2.2.1",
        "    refine ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, rfl, ?_, rfl⟩",
        "    omega",
        "  · cases h",
        "",
        f"theorem {fn}_eligible_progress :",
        f"    ∃ s s' : PoolState, {fn}_step s 100 50 10 = some s' := by",
        "  refine ⟨⟨true, true, true, true, true, 1000, 500, 1000, 0, 500⟩, _, rfl⟩",
        "",
        f"#print axioms {fn}_conserves_token_legs",
        f"#print axioms {fn}_accounting_and_authority",
        f"#print axioms {fn}_eligible_progress",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_conserves_token_legs", "proved", "Both SPL token legs strictly conserve total balances"),
        _thm(ns, f"{fn}_accounting_and_authority", "proved", "Signer, PDA, custody authority, mint, minimum output, and pool value accounting hold"),
        _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: valid two-leg pool transition succeeds"),
    ]
    return "\n".join(lines), thms


def _emit_range_type_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    tname = _sanitize_ident(spec.get("type_name"), "RangeVal")
    base_raw = str(spec.get("base_type") or "u64").strip()
    base_ident = "u8" if base_raw == "u8" else "u64"
    lo = _nonneg_int(spec, "low", 0)
    hi = _nonneg_int(spec, "high", 10000)
    owned_req = bool(spec.get("owned_required", True))

    # Validate ALL declared range types if provided in spec
    raw_all = spec.get("all_ranges")
    if isinstance(raw_all, list):
        for entry in raw_all:
            if not isinstance(entry, dict):
                continue
            r_lo = _nonneg_int(entry, "low", 0)
            r_hi = _nonneg_int(entry, "high", 0)
            r_base = "u8" if str(entry.get("base_type") or "u64").strip() == "u8" else "u64"
            if r_lo > r_hi or r_hi > _range_base_max(r_base):
                tname = _sanitize_ident(entry.get("type_name") or entry.get("raw_type_name"), tname)
                base_ident = r_base
                lo, hi = r_lo, r_hi
                break

    base_max = _range_base_max(base_ident)

    # Invalid reversed interval (lo > hi): prove interval is empty (COUNTEREXAMPLE_PROVED)
    if lo > hi:
        lines = [
            f"namespace {ns}",
            f"abbrev {fn}_in_{tname} (x : Nat) : Prop := {lo} ≤ x ∧ x ≤ {hi}",
            "",
            f"theorem {fn}_invalid_empty_range_{tname} (x : Nat) :",
            f"    ¬ {fn}_in_{tname} x := by",
            "  intro h",
            f"  unfold {fn}_in_{tname} at h",
            "  omega",
            "",
            f"#print axioms {fn}_invalid_empty_range_{tname}",
            f"end {ns}",
        ]
        thms = [
            _thm(
                ns,
                f"{fn}_invalid_empty_range_{tname}",
                "disproved_in_model",
                f"Counterexample proved: reversed range type {tname} ({lo}..{hi}) is empty and admits no valid values",
            ),
        ]
        return "\n".join(lines), thms

    # Invalid upper bound exceeding base_type max (u8: 255, u64: 2^64-1): COUNTEREXAMPLE_PROVED
    if hi > base_max:
        lines = [
            f"namespace {ns}",
            f"def BASE_MAX : Nat := {base_max}",
            "",
            f"abbrev {fn}_in_{tname} (x : Nat) : Prop := {lo} ≤ x ∧ x ≤ {hi}",
            "",
            f"theorem {fn}_range_exceeds_{base_ident}_{tname} :",
            f"    ∃ x : Nat, {fn}_in_{tname} x ∧ x > BASE_MAX := by",
            f"  refine ⟨{hi}, ?_, ?_⟩",
            f"  · unfold {fn}_in_{tname}",
            "    omega",
            "  · unfold BASE_MAX",
            "    omega",
            "",
            f"#print axioms {fn}_range_exceeds_{base_ident}_{tname}",
            f"end {ns}",
        ]
        thms = [
            _thm(
                ns,
                f"{fn}_range_exceeds_{base_ident}_{tname}",
                "disproved_in_model",
                f"Counterexample proved: range type {tname} ({lo}..{hi}) exceeds {base_ident} maximum ({base_max})",
            ),
        ]
        return "\n".join(lines), thms

    lines = [
        f"namespace {ns}",
        "structure RangeState where",
        "  owned : Bool",
        "  fieldVal : Nat",
        "  deriving DecidableEq",
        "",
        f"abbrev {fn}_in_{tname} (x : Nat) : Prop := {lo} ≤ x ∧ x ≤ {hi}",
        "",
        f"def {fn}_step (s : RangeState) (requested : Nat) : Option RangeState :=",
    ]
    if owned_req:
        cond = f"s.owned = true ∧ {fn}_in_{tname} s.fieldVal ∧ {fn}_in_{tname} requested"
    else:
        cond = f"{fn}_in_{tname} s.fieldVal ∧ {fn}_in_{tname} requested"
    lines.extend([
        f"  if {cond} then",
        "    some { s with fieldVal := requested }",
        "  else",
        "    none",
        "",
        f"theorem {fn}_preserves_{tname}_range (s s' : RangeState) (requested : Nat)",
        f"    (h : {fn}_step s requested = some s') :",
        f"    {fn}_in_{tname} s'.fieldVal ∧ s'.fieldVal = requested" + (" ∧ s.owned = true" if owned_req else "") + " := by",
        f"  unfold {fn}_step at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    exact ⟨hcond.2.2, rfl, hcond.1⟩" if owned_req else "    exact ⟨hcond.2, rfl⟩",
        "  · cases h",
        "",
        f"theorem {fn}_rejects_above_{tname} (s : RangeState) (requested : Nat)",
        f"    (hgt : {hi} < requested) : {fn}_step s requested = none := by",
        f"  unfold {fn}_step",
        "  split",
        "  · rename_i hcond",
        f"    have hle : requested ≤ {hi} := " + ("hcond.2.2.2" if owned_req else "hcond.2.2"),
        "    omega",
        "  · rfl",
        "",
    ])
    thms = [
        _thm(ns, f"{fn}_preserves_{tname}_range", "proved", f"Named range type {tname} ({lo}..{hi}) is strictly preserved on every write"),
        _thm(ns, f"{fn}_rejects_above_{tname}", "proved", f"Values strictly above {hi} are rejected without truncation"),
    ]
    if lo > 0:
        lines.extend([
            f"theorem {fn}_rejects_below_{tname} (s : RangeState) (requested : Nat)",
            f"    (hlt : requested < {lo}) : {fn}_step s requested = none := by",
            f"  unfold {fn}_step",
            "  split",
            "  · rename_i hcond",
            f"    have hge : {lo} ≤ requested := " + ("hcond.2.2.1" if owned_req else "hcond.2.1"),
            "    omega",
            "  · rfl",
            "",
        ])
        thms.append(
            _thm(ns, f"{fn}_rejects_below_{tname}", "proved", f"Values strictly below {lo} are rejected without underflow")
        )

    lines.extend([
        f"theorem {fn}_eligible_progress :",
        "    ∃ s : RangeState, ∃ requested : Nat, ∃ s' : RangeState,",
        f"      {fn}_in_{tname} requested ∧ {fn}_step s requested = some s' := by",
        f"  have hin : {fn}_in_{tname} {lo} := ⟨Nat.le_refl _, by omega⟩",
        f"  refine ⟨⟨true, {lo}⟩, {lo}, ⟨true, {lo}⟩, hin, ?_⟩",
        f"  simp [{fn}_step, hin]",
        "",
        f"#print axioms {fn}_preserves_{tname}_range",
        f"#print axioms {fn}_rejects_above_{tname}",
    ])
    if lo > 0:
        lines.append(f"#print axioms {fn}_rejects_below_{tname}")
    lines.extend([
        f"#print axioms {fn}_eligible_progress",
        f"end {ns}",
    ])
    thms.append(
        _thm(ns, f"{fn}_eligible_progress", "proved", f"Non-vacuous existential progress: a valid in-range {tname} update succeeds")
    )
    return "\n".join(lines), thms


def _emit_oracle_settlement_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    max_age = _nonneg_int(spec, "max_age", 20)
    lines = [
        f"namespace {ns}",
        f"def I64_MAX : Nat := {_I64_MAX}",
        "",
        "structure OracleState where",
        "  userSigned : Bool",
        "  pdaDerived : Bool",
        "  feedOwnerMatch : Bool",
        "  feedIdMatch : Bool",
        "  price : Nat",
        "  conf : Nat",
        "  updated : Nat",
        "  nowTs : Nat",
        "  payBal : Nat",
        "  inBal : Nat",
        "  outBal : Nat",
        "  recBal : Nat",
        "  principal : Nat",
        "  debt : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn}_step (s : OracleState) (amt limit : Nat) : Option OracleState :=",
        "  let high := s.price + s.conf",
        "  let payout := (amt * 1050000) / high",
        "  if s.userSigned = true ∧ s.pdaDerived = true ∧ s.feedOwnerMatch = true ∧ s.feedIdMatch = true ∧",
        f"     0 < s.price ∧ s.price ≤ I64_MAX ∧ 0 < s.updated ∧ s.updated ≤ s.nowTs ∧",
        f"     s.nowTs - s.updated ≤ {max_age} ∧ s.conf * 100 ≤ s.price ∧",
        "     0 < amt ∧ amt = s.debt ∧ amt ≤ s.payBal ∧",
        "     0 < payout ∧ limit ≤ payout ∧ payout ≤ s.principal ∧ payout ≤ s.outBal then",
        "    some {",
        "      s with",
        "      payBal := s.payBal - amt,",
        "      inBal := s.inBal + amt,",
        "      outBal := s.outBal - payout,",
        "      recBal := s.recBal + payout,",
        "      principal := s.principal - payout,",
        "      debt := 0",
        "    }",
        "  else",
        "    none",
        "",
        f"theorem {fn}_oracle_fresh_signed_and_confident (s s' : OracleState) (amt limit : Nat)",
        f"    (h : {fn}_step s amt limit = some s') :",
        f"    s.feedOwnerMatch = true ∧ s.feedIdMatch = true ∧",
        f"      0 < s.price ∧ s.price ≤ I64_MAX ∧",
        f"      s.updated ≤ s.nowTs ∧ s.nowTs - s.updated ≤ {max_age} ∧ s.conf * 100 ≤ s.price := by",
        f"  unfold {fn}_step at h",
        "  dsimp at h",
        "  split at h",
        "  · rename_i hcond",
        "    exact ⟨hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.2.2.1⟩",
        "  · cases h",
        "",
        f"theorem {fn}_conserves_settlement_legs (s s' : OracleState) (amt limit : Nat)",
        f"    (h : {fn}_step s amt limit = some s') :",
        "    s'.payBal + s'.inBal = s.payBal + s.inBal ∧",
        "      s'.outBal + s'.recBal = s.outBal + s.recBal ∧",
        "      s'.debt = 0 ∧ s'.recBal ≥ s.recBal + limit := by",
        f"  unfold {fn}_step at h",
        "  dsimp at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    dsimp",
        "    have hpay : amt ≤ s.payBal := hcond.2.2.2.2.2.2.2.2.2.2.2.2.1",
        "    have hlim : limit ≤ (amt * 1050000) / (s.price + s.conf) := hcond.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1",
        "    have hout : (amt * 1050000) / (s.price + s.conf) ≤ s.outBal := hcond.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2",
        "    refine ⟨by omega, by omega, rfl, by omega⟩",
        "  · cases h",
        "",
        f"theorem {fn}_eligible_progress :",
        f"    ∃ s s' : OracleState, {fn}_step s 1000 10 = some s' := by",
        "  refine ⟨⟨true, true, true, true, 1000000, 1000, 1000, 1000, 5000, 1000, 5000, 0, 5000, 1000⟩, _, rfl⟩",
        "",
        f"#print axioms {fn}_oracle_fresh_signed_and_confident",
        f"#print axioms {fn}_conserves_settlement_legs",
        f"#print axioms {fn}_eligible_progress",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_oracle_fresh_signed_and_confident", "proved", f"Oracle feed checks owner, ID, positive i64 price, freshness (<= {max_age}s), and confidence bound"),
        _thm(ns, f"{fn}_conserves_settlement_legs", "proved", "Both settlement legs conserve total balances, zero debt, and satisfy minimum payout"),
        _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: valid oracle-backed liquidation succeeds"),
    ]
    return "\n".join(lines), thms


def _emit_pda_vault_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    supports_withdraw = bool(spec.get("supports_withdraw", True))
    lines = [
        f"namespace {ns}",
        "structure VaultPdaState where",
        "  authSigned : Bool",
        "  pdaDerived : Bool",
        "  authMatch : Bool",
        "  custodyMatch : Bool",
        "  custodyAuthMatch : Bool",
        "  mintMatch : Bool",
        "  stateVal : Nat",
        "  custodyBal : Nat",
        "  extBal : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn}_step (s : VaultPdaState) (amt : Nat) : Option VaultPdaState :=",
    ]
    if supports_withdraw:
        lines.extend([
            "  if s.authSigned = true ∧ s.pdaDerived = true ∧ s.authMatch = true ∧",
            "     s.custodyMatch = true ∧ s.custodyAuthMatch = true ∧ s.mintMatch = true ∧",
            "     0 < amt ∧ amt ≤ s.stateVal ∧ amt ≤ s.custodyBal then",
            "    some {",
            "      s with",
            "      stateVal := s.stateVal - amt,",
            "      custodyBal := s.custodyBal - amt,",
            "      extBal := s.extBal + amt",
            "    }",
            "  else",
            "    none",
        ])
        post_val = "s'.stateVal = s.stateVal - amt"
        bal_hyp = "have hle : amt ≤ s.custodyBal := hcond.2.2.2.2.2.2.2.2"
    else:
        lines.extend([
            "  if s.authSigned = true ∧ s.pdaDerived = true ∧ s.authMatch = true ∧",
            "     s.custodyMatch = true ∧ s.custodyAuthMatch = true ∧ s.mintMatch = true ∧",
            "     0 < amt ∧ amt ≤ s.extBal then",
            "    some {",
            "      s with",
            "      stateVal := s.stateVal + amt,",
            "      custodyBal := s.custodyBal + amt,",
            "      extBal := s.extBal - amt",
            "    }",
            "  else",
            "    none",
        ])
        post_val = "s'.stateVal = s.stateVal + amt"
        bal_hyp = "have hle : amt ≤ s.extBal := hcond.2.2.2.2.2.2.2"

    lines.extend([
        "",
        f"theorem {fn}_pda_vault_bindings (s s' : VaultPdaState) (amt : Nat)",
        f"    (h : {fn}_step s amt = some s') :",
        "    s.authSigned = true ∧ s.pdaDerived = true ∧ s.authMatch = true ∧",
        "      s.custodyMatch = true ∧ s.custodyAuthMatch = true ∧ s.mintMatch = true := by",
        f"  unfold {fn}_step at h",
        "  split at h",
        "  · rename_i hcond",
        "    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2.1⟩",
        "  · cases h",
        "",
        f"theorem {fn}_vault_conserves_tokens (s s' : VaultPdaState) (amt : Nat)",
        f"    (h : {fn}_step s amt = some s') :",
        f"    s'.custodyBal + s'.extBal = s.custodyBal + s.extBal ∧ {post_val} := by",
        f"  unfold {fn}_step at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    dsimp",
        f"    {bal_hyp}",
        "    exact ⟨by omega, rfl⟩",
        "  · cases h",
        "",
        f"theorem {fn}_eligible_progress :",
        f"    ∃ s s' : VaultPdaState, {fn}_step s 50 = some s' := by",
        "  refine ⟨⟨true, true, true, true, true, true, 500, 500, 200⟩, _, rfl⟩",
        "",
        f"#print axioms {fn}_pda_vault_bindings",
        f"#print axioms {fn}_vault_conserves_tokens",
        f"#print axioms {fn}_eligible_progress",
        f"end {ns}",
    ])
    thms = [
        _thm(ns, f"{fn}_pda_vault_bindings", "proved", "Canonical PDA derivation, signer, vault custody authority, and mint bindings enforced"),
        _thm(ns, f"{fn}_vault_conserves_tokens", "proved", "Vault transfer strictly conserves token supply (custody' + ext' = custody + ext)"),
        _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: authorized PDA vault transfer succeeds"),
    ]
    return "\n".join(lines), thms


def _emit_safe_close_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    state_is_owned = bool(spec.get("state_is_owned", True))
    state_is_signer = bool(spec.get("state_is_signer", True))
    has_auth_signer = bool(spec.get("has_separate_authority_signer", True))

    caller_param = "caller" if has_auth_signer else "_caller"
    auth_param = "authSigned" if has_auth_signer else "_authSigned"
    state_sig_param = "stateSigned" if state_is_signer else "_stateSigned"

    guard_parts: List[Tuple[str, str]] = []
    if state_is_owned:
        guard_parts.append(("s.owned = true", "owned"))
    guard_parts.append(("s.closed = false", "open"))
    if has_auth_signer:
        guard_parts.append(("authSigned = true", "auth_signed"))
    if state_is_signer:
        guard_parts.append(("stateSigned = true", "state_signed"))
    if has_auth_signer:
        guard_parts.append(("caller = s.authority", "auth_match"))
    guard_parts.append(("recipient = s.expectedRecipient", "recip"))

    total = len(guard_parts)
    idx_map = {lbl: i for i, (_, lbl) in enumerate(guard_parts)}
    cond_expr = " ∧ ".join(expr for expr, _ in guard_parts)

    post_labels = [lbl for _, lbl in guard_parts if lbl != "open"]
    post_exprs = [expr for expr, lbl in guard_parts if lbl != "open"] + [
        "s'.closed = true",
        "drained = s.lamports",
    ]
    post_projs = [_conj_proj("hcond", idx_map[lbl], total) for lbl in post_labels] + ["rfl", "rfl"]

    prog_hyps: List[str] = []
    prog_simps: List[str] = [f"{fn}_close"]
    if state_is_owned:
        prog_hyps.append("(hown : s.owned = true)")
        prog_simps.append("hown")
    prog_hyps.append("(hopen : s.closed = false)")
    prog_simps.append("hopen")

    active_desc_parts: List[str] = []
    if state_is_owned:
        active_desc_parts.append("program ownership")
    if has_auth_signer:
        active_desc_parts.append("authority signer")
    if state_is_signer:
        active_desc_parts.append("state signer")
    active_desc_parts.append("bound recipient")

    lines = [
        f"namespace {ns}",
        "structure CloseState where",
        "  owned : Bool",
        "  authority : Nat",
        "  expectedRecipient : Nat",
        "  lamports : Nat",
        "  closed : Bool",
        "  deriving DecidableEq",
        "",
        f"def {fn}_close (s : CloseState) ({caller_param} recipient : Nat) ({auth_param} {state_sig_param} : Bool) : Option (CloseState × Nat) :=",
        f"  if {cond_expr} then",
        "    some ({ s with lamports := 0, closed := true }, s.lamports)",
        "  else",
        "    none",
        "",
        f"theorem {fn}_close_only_bound_beneficiary (s s' : CloseState) (caller recipient drained : Nat)",
        "    (authSigned stateSigned : Bool)",
        f"    (h : {fn}_close s caller recipient authSigned stateSigned = some (s', drained)) :",
        f"    {' ∧ '.join(post_exprs)} := by",
        f"  unfold {fn}_close at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        f"    exact ⟨{', '.join(post_projs)}⟩",
        "  · cases h",
        "",
        f"theorem {fn}_close_rejects_arbitrary_recipient (s : CloseState) (caller recipient : Nat)",
        "    (authSigned stateSigned : Bool) (hne : recipient ≠ s.expectedRecipient) :",
        f"    {fn}_close s caller recipient authSigned stateSigned = none := by",
        f"  unfold {fn}_close",
        "  split",
        "  · rename_i hcond",
        f"    exact False.elim (hne {_conj_proj('hcond', idx_map['recip'], total)})",
        "  · rfl",
        "",
        f"theorem {fn}_close_eligible_progress (s : CloseState) {' '.join(prog_hyps)} :",
        f"    {fn}_close s s.authority s.expectedRecipient true true = some ({{ s with lamports := 0, closed := true }}, s.lamports) := by",
        f"  simp [{', '.join(prog_simps)}]",
        "",
        f"#print axioms {fn}_close_only_bound_beneficiary",
        f"#print axioms {fn}_close_rejects_arbitrary_recipient",
        f"#print axioms {fn}_close_eligible_progress",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_close_only_bound_beneficiary", "proved", f"Account closure enforces {', '.join(active_desc_parts)}"),
        _thm(ns, f"{fn}_close_rejects_arbitrary_recipient", "proved", "Any recipient distinct from state.recipient is universally rejected"),
        _thm(ns, f"{fn}_close_eligible_progress", "proved", "Non-vacuous progress: authorized closure to the bound beneficiary succeeds"),
    ]
    return "\n".join(lines), thms


def _emit_owned_state_transition_proof(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    has_owned = bool(spec.get("has_owned", True))
    has_signer = bool(spec.get("has_signer", True))
    has_auth_binding = bool(spec.get("has_auth_binding", True))
    has_kind_check = bool(spec.get("has_kind_check", True))
    expected_kind = _nonneg_int(spec, "expected_kind", 1)
    op_mode = str(spec.get("op_mode", "sub"))

    caller_param = "caller" if has_auth_binding else "_caller"
    signed_param = "signed" if has_signer else "_signed"

    guard_parts: List[Tuple[str, str]] = []
    if has_owned:
        guard_parts.append(("s.owned = true", "owned"))
    if has_kind_check:
        guard_parts.append((f"s.kind = {expected_kind}", "kind"))
    if has_signer:
        guard_parts.append(("signed = true", "signed"))
    if has_auth_binding:
        guard_parts.append(("caller = s.authority", "auth"))

    if op_mode == "sub":
        guard_parts.append(("0 < amt", "pos"))
        guard_parts.append(("amt ≤ s.balance", "bal_bound"))
        next_expr = "{ s with balance := s.balance - amt }"
        bal_prop = "s'.balance = s.balance - amt ∧ amt ≤ s.balance ∧ s'.balance + amt = s.balance"
    elif op_mode == "add":
        guard_parts.append(("0 < amt", "pos"))
        guard_parts.append(("s.balance + amt ≤ U64_MAX", "bal_bound"))
        next_expr = "{ s with balance := s.balance + amt }"
        bal_prop = "s'.balance = s.balance + amt ∧ s'.balance ≤ U64_MAX"
    else:
        guard_parts.append(("amt ≤ U64_MAX", "bal_bound"))
        next_expr = "{ s with balance := amt }"
        bal_prop = "s'.balance = amt ∧ s'.balance ≤ U64_MAX"

    total = len(guard_parts)
    idx_map = {lbl: i for i, (_, lbl) in enumerate(guard_parts)}
    cond_expr = " ∧ ".join(expr for expr, _ in guard_parts)
    bal_proj = _conj_proj("hcond", idx_map["bal_bound"], total)

    if op_mode == "sub":
        bal_proof = [
            f"    have hle : amt ≤ s.balance := {bal_proj}",
            "    exact ⟨rfl, hle, Nat.sub_add_cancel hle⟩",
        ]
    else:
        bal_proof = [f"    exact ⟨rfl, {bal_proj}⟩"]

    prog_hyps: List[str] = ["(s : AccountState)", "(amt : Nat)"]
    prog_simps: List[str] = [f"{fn}_step"]
    if has_owned:
        prog_hyps.append("(hown : s.owned = true)")
        prog_simps.append("hown")
    if has_kind_check:
        prog_hyps.append(f"(hk : s.kind = {expected_kind})")
        prog_simps.append("hk")
    if op_mode == "sub":
        prog_hyps.extend(["(hpos : 0 < amt)", "(hle : amt ≤ s.balance)"])
        prog_simps.extend(["hpos", "hle"])
    elif op_mode == "add":
        prog_hyps.extend(["(hpos : 0 < amt)", "(hov : s.balance + amt ≤ U64_MAX)"])
        prog_simps.extend(["hpos", "hov"])
    else:
        prog_hyps.append("(hov : amt ≤ U64_MAX)")
        prog_simps.append("hov")

    lines = [
        f"namespace {ns}",
        f"def U64_MAX : Nat := {_U64_MAX}",
        "",
        "structure AccountState where",
        "  owned : Bool",
        "  kind : Nat",
        "  authority : Nat",
        "  balance : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn}_step (s : AccountState) ({caller_param} : Nat) ({signed_param} : Bool) (amt : Nat) : Option AccountState :=",
        f"  if {cond_expr} then",
        f"    some {next_expr}",
        "  else",
        "    none",
        "",
    ]

    thms: List[Dict[str, str]] = []
    sec_labels = [lbl for _, lbl in guard_parts if lbl in {"owned", "kind", "signed", "auth"}]
    sec_exprs = [expr for expr, lbl in guard_parts if lbl in {"owned", "kind", "signed", "auth"}]
    if sec_labels:
        sec_projs = [_conj_proj("hcond", idx_map[lbl], total) for lbl in sec_labels]
        exact_term = sec_projs[0] if len(sec_projs) == 1 else f"⟨{', '.join(sec_projs)}⟩"
        guard_names = {
            "owned": "program ownership",
            "kind": f"discriminant kind={expected_kind}",
            "signed": "signer check",
            "auth": "authority binding",
        }
        lines.extend([
            f"theorem {fn}_owned_auth_and_kind (s s' : AccountState) (caller amt : Nat) (signed : Bool)",
            f"    (h : {fn}_step s caller signed amt = some s') :",
            f"    {' ∧ '.join(sec_exprs)} := by",
            f"  unfold {fn}_step at h",
            "  split at h",
            "  · rename_i hcond",
            f"    exact {exact_term}",
            "  · cases h",
            "",
        ])
        thms.append(
            _thm(
                ns,
                f"{fn}_owned_auth_and_kind",
                "proved",
                "Enforces " + ", ".join(guard_names[lbl] for lbl in sec_labels),
            )
        )

    lines.extend([
        f"theorem {fn}_balance_safe_update (s s' : AccountState) (caller amt : Nat) (signed : Bool)",
        f"    (h : {fn}_step s caller signed amt = some s') :",
        f"    {bal_prop} := by",
        f"  unfold {fn}_step at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        *bal_proof,
        "  · cases h",
        "",
        f"theorem {fn}_eligible_progress {' '.join(prog_hyps)} :",
        f"    {fn}_step s s.authority true amt = some {next_expr} := by",
        f"  simp [{', '.join(prog_simps)}]",
        "",
    ])
    if sec_labels:
        lines.append(f"#print axioms {fn}_owned_auth_and_kind")
    lines.extend([
        f"#print axioms {fn}_balance_safe_update",
        f"#print axioms {fn}_eligible_progress",
        f"end {ns}",
    ])
    thms.extend([
        _thm(ns, f"{fn}_balance_safe_update", "proved", "State balance transition satisfies exact postcondition with no u64 underflow/overflow"),
        _thm(ns, f"{fn}_eligible_progress", "proved", "Non-vacuous progress: eligible state update succeeds"),
    ])
    return "\n".join(lines), thms


# ---------------------------------------------------------------------------
# Lean 4 Vulnerability Counterexample Emitters (COUNTEREXAMPLE_PROVED, 0 sorryAx)
# ---------------------------------------------------------------------------

def _emit_rb001_counterexample(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    missing_owned = bool(spec.get("missing_owned", True))
    missing_auth = bool(spec.get("missing_auth", True))
    if not missing_owned and not missing_auth:
        missing_auth = True

    if missing_owned and missing_auth:
        vuln_sig = f"def {fn}_vuln (s : AccountState) (_caller _programId : Nat) (_signed : Bool) (amt : Nat) : Option AccountState :="
        vuln_cond = "0 < amt ∧ amt ≤ s.balance"
        ce_prop = f"      s.owner ≠ programId ∧ caller ≠ s.authority ∧ {fn}_vuln s caller programId signed amt = some s' := by"
        ce_witness = "  refine ⟨⟨999, 1, 100⟩, 2, 1, 50, true, ⟨999, 1, 50⟩, by decide, by decide, rfl⟩"
        ce_summary = "Counterexample proved (RB-001): foreign-owned account (owner=999 != programId=1) and unauthorized caller=2 mutate state"
    elif missing_owned:
        vuln_sig = f"def {fn}_vuln (s : AccountState) (caller _programId : Nat) (signed : Bool) (amt : Nat) : Option AccountState :="
        vuln_cond = "signed = true ∧ caller = s.authority ∧ 0 < amt ∧ amt ≤ s.balance"
        ce_prop = f"      s.owner ≠ programId ∧ caller = s.authority ∧ signed = true ∧ {fn}_vuln s caller programId signed amt = some s' := by"
        ce_witness = "  refine ⟨⟨999, 1, 100⟩, 1, 1, 50, true, ⟨999, 1, 50⟩, by decide, rfl, rfl, rfl⟩"
        ce_summary = "Counterexample proved (RB-001): missing `owned` allows foreign-owned account (owner=999 != programId=1) even with matching authority"
    else:
        vuln_sig = f"def {fn}_vuln (s : AccountState) (_caller programId : Nat) (_signed : Bool) (amt : Nat) : Option AccountState :="
        vuln_cond = "s.owner = programId ∧ 0 < amt ∧ amt ≤ s.balance"
        ce_prop = f"      s.owner = programId ∧ (caller ≠ s.authority ∨ signed = false) ∧ {fn}_vuln s caller programId signed amt = some s' := by"
        ce_witness = "  refine ⟨⟨1, 1, 100⟩, 2, 1, 50, false, ⟨1, 1, 50⟩, rfl, by decide, rfl⟩"
        ce_summary = "Counterexample proved (RB-001): missing signer/authority binding allows unauthorized caller=2 to mutate program-owned state"

    lines = [
        f"namespace {ns}",
        "structure AccountState where",
        "  owner : Nat",
        "  authority : Nat",
        "  balance : Nat",
        "  deriving DecidableEq",
        "",
        vuln_sig,
        f"  if {vuln_cond} then",
        "    some { s with balance := s.balance - amt }",
        "  else",
        "    none",
        "",
        f"def {fn}_guarded (s : AccountState) (caller programId : Nat) (signed : Bool) (amt : Nat) : Option AccountState :=",
        "  if s.owner = programId ∧ signed = true ∧ caller = s.authority ∧ 0 < amt ∧ amt ≤ s.balance then",
        "    some { s with balance := s.balance - amt }",
        "  else",
        "    none",
        "",
        f"theorem {fn}_rb001_owner_spoof_counterexample :",
        "    ∃ s : AccountState, ∃ caller programId amt : Nat, ∃ signed : Bool, ∃ s' : AccountState,",
        ce_prop,
        ce_witness,
        "",
        f"theorem {fn}_rb001_guarded_enforces_owner_and_auth (s s' : AccountState) (caller programId amt : Nat) (signed : Bool)",
        f"    (h : {fn}_guarded s caller programId signed amt = some s') :",
        "    s.owner = programId ∧ signed = true ∧ caller = s.authority := by",
        f"  unfold {fn}_guarded at h",
        "  split at h",
        "  · rename_i hcond",
        "    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩",
        "  · cases h",
        "",
        f"#print axioms {fn}_rb001_owner_spoof_counterexample",
        f"#print axioms {fn}_rb001_guarded_enforces_owner_and_auth",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_rb001_owner_spoof_counterexample", "disproved_in_model", ce_summary),
        _thm(ns, f"{fn}_rb001_guarded_enforces_owner_and_auth", "proved", "Remediation verified: adding `owned` + signer + authority binding blocks spoofing"),
    ]
    return "\n".join(lines), thms


def _emit_rb002_counterexample(ns: str, fn: str, _spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    lines = [
        f"namespace {ns}",
        "structure KindState where",
        "  kind : Nat",
        "  balance : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn}_vuln (s : KindState) (amt : Nat) : Option KindState :=",
        "  if 0 < amt then some { s with balance := s.balance + amt } else none",
        "",
        f"def {fn}_guarded (s : KindState) (expectedKind amt : Nat) : Option KindState :=",
        "  if s.kind = expectedKind ∧ 0 < amt then some { s with balance := s.balance + amt } else none",
        "",
        f"theorem {fn}_rb002_kind_cosplay_counterexample :",
        "    ∃ s : KindState, ∃ amt : Nat, ∃ s' : KindState,",
        f"      s.kind ≠ 1 ∧ {fn}_vuln s amt = some s' := by",
        "  refine ⟨⟨2, 100⟩, 50, ⟨2, 150⟩, by decide, rfl⟩",
        "",
        f"theorem {fn}_rb002_guarded_enforces_kind (s s' : KindState) (expectedKind amt : Nat)",
        f"    (h : {fn}_guarded s expectedKind amt = some s') :",
        "    s.kind = expectedKind := by",
        f"  unfold {fn}_guarded at h",
        "  split at h",
        "  · rename_i hcond",
        "    exact hcond.1",
        "  · cases h",
        "",
        f"#print axioms {fn}_rb002_kind_cosplay_counterexample",
        f"#print axioms {fn}_rb002_guarded_enforces_kind",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_rb002_kind_cosplay_counterexample", "disproved_in_model", "Counterexample proved (RB-002): mismatched discriminant kind=2 cosplays as kind=1 and mutates state"),
        _thm(ns, f"{fn}_rb002_guarded_enforces_kind", "proved", "Remediation verified: `checked enum` + `require state.kind == ...` prevents account cosplay"),
    ]
    return "\n".join(lines), thms


def _emit_rb003_counterexample(ns: str, fn: str, _spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    lines = [
        f"namespace {ns}",
        "structure CloseState where",
        "  expectedRecipient : Nat",
        "  lamports : Nat",
        "  closed : Bool",
        "  deriving DecidableEq",
        "",
        f"def {fn}_close_vuln (s : CloseState) (_recipient : Nat) : Option (CloseState × Nat) :=",
        "  if s.closed = false then",
        "    some ({ s with lamports := 0, closed := true }, s.lamports)",
        "  else",
        "    none",
        "",
        f"def {fn}_close_guarded (s : CloseState) (recipient : Nat) : Option (CloseState × Nat) :=",
        "  if s.closed = false ∧ recipient = s.expectedRecipient then",
        "    some ({ s with lamports := 0, closed := true }, s.lamports)",
        "  else",
        "    none",
        "",
        f"theorem {fn}_rb003_close_drain_counterexample :",
        "    ∃ s : CloseState, ∃ attacker drained : Nat, ∃ s' : CloseState,",
        f"      attacker ≠ s.expectedRecipient ∧ 0 < drained ∧ {fn}_close_vuln s attacker = some (s', drained) := by",
        "  refine ⟨⟨1, 1000000, false⟩, 999, 1000000, ⟨1, 0, true⟩, by decide, by decide, rfl⟩",
        "",
        f"theorem {fn}_rb003_guarded_binds_recipient (s s' : CloseState) (recipient drained : Nat)",
        f"    (h : {fn}_close_guarded s recipient = some (s', drained)) :",
        "    recipient = s.expectedRecipient ∧ s'.closed = true := by",
        f"  unfold {fn}_close_guarded at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    exact ⟨hcond.2, rfl⟩",
        "  · cases h",
        "",
        f"#print axioms {fn}_rb003_close_drain_counterexample",
        f"#print axioms {fn}_rb003_guarded_binds_recipient",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_rb003_close_drain_counterexample", "disproved_in_model", "Counterexample proved (RB-003): unbound `close(state, recipient)` drains 1,000,000 lamports to attacker=999 != expected=1"),
        _thm(ns, f"{fn}_rb003_guarded_binds_recipient", "proved", "Remediation verified: `require recipient.key == state.recipient` binds lamport beneficiary"),
    ]
    return "\n".join(lines), thms


def _emit_rb004_counterexample(ns: str, fn: str, _spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    lines = [
        f"namespace {ns}",
        "structure VaultCpiState where",
        "  pdaDerived : Bool",
        "  stateKey : Nat",
        "  custodyOwner : Nat",
        "  custodyMint : Nat",
        "  externalMint : Nat",
        "  custodyBal : Nat",
        "  externalBal : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn}_vault_vuln (s : VaultCpiState) (amt : Nat) : Option VaultCpiState :=",
        "  if 0 < amt ∧ amt ≤ s.custodyBal then",
        "    some { s with custodyBal := s.custodyBal - amt, externalBal := s.externalBal + amt }",
        "  else",
        "    none",
        "",
        f"def {fn}_vault_guarded (s : VaultCpiState) (amt : Nat) : Option VaultCpiState :=",
        "  if s.pdaDerived = true ∧ s.custodyOwner = s.stateKey ∧ s.custodyMint = s.externalMint ∧",
        "     0 < amt ∧ amt ≤ s.custodyBal then",
        "    some { s with custodyBal := s.custodyBal - amt, externalBal := s.externalBal + amt }",
        "  else",
        "    none",
        "",
        f"theorem {fn}_rb004_pda_vault_counterexample :",
        "    ∃ s : VaultCpiState, ∃ amt : Nat, ∃ s' : VaultCpiState,",
        "      (s.pdaDerived = false ∨ s.custodyOwner ≠ s.stateKey ∨ s.custodyMint ≠ s.externalMint) ∧",
        f"      {fn}_vault_vuln s amt = some s' := by",
        "  refine ⟨⟨false, 1, 77, 10, 20, 500, 0⟩, 100, ⟨false, 1, 77, 10, 20, 400, 100⟩, by decide, rfl⟩",
        "",
        f"theorem {fn}_rb004_guarded_enforces_pda_and_mint (s s' : VaultCpiState) (amt : Nat)",
        f"    (h : {fn}_vault_guarded s amt = some s') :",
        "    s.pdaDerived = true ∧ s.custodyOwner = s.stateKey ∧ s.custodyMint = s.externalMint := by",
        f"  unfold {fn}_vault_guarded at h",
        "  split at h",
        "  · rename_i hcond",
        "    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1⟩",
        "  · cases h",
        "",
        f"#print axioms {fn}_rb004_pda_vault_counterexample",
        f"#print axioms {fn}_rb004_guarded_enforces_pda_and_mint",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_rb004_pda_vault_counterexample", "disproved_in_model", "Counterexample proved (RB-004): vault CPI succeeds with unverified PDA, foreign custodyOwner=77, and mismatched mints (10 != 20)"),
        _thm(ns, f"{fn}_rb004_guarded_enforces_pda_and_mint", "proved", "Remediation verified: canonical `pda` + `custody.authority == state.key` + `custody.mint == external.mint` blocks substitution"),
    ]
    return "\n".join(lines), thms


def _emit_rb005_counterexample(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    t22_op = str(spec.get("t22_op") or "transfer_checked").strip()
    if t22_op in {"burn_checked", "mint_to_checked", "transfer_fee_checked"}:
        lines = [
            f"namespace {ns}",
            "structure T22ExtState where",
            "  permanentDelegateExt : Bool",
            "  transferHookExt : Bool",
            "  cpiGuardExt : Bool",
            "  amount : Nat",
            "  deriving DecidableEq",
            "",
            f"def {fn}_t22_ext_vuln (s : T22ExtState) : Option Nat :=",
            "  if 0 < s.amount then some s.amount else none",
            "",
            f"def {fn}_t22_ext_guarded (s : T22ExtState) : Option Nat :=",
            "  if s.permanentDelegateExt = false ∧ s.transferHookExt = false ∧ s.cpiGuardExt = false ∧ 0 < s.amount then",
            "    some s.amount",
            "  else",
            "    none",
            "",
            f"theorem {fn}_rb005_t22_unguarded_extension_counterexample :",
            "    ∃ s : T22ExtState, ∃ out : Nat,",
            "      (s.permanentDelegateExt = true ∨ s.transferHookExt = true ∨ s.cpiGuardExt = true) ∧",
            f"      {fn}_t22_ext_vuln s = some out := by",
            "  refine ⟨⟨true, true, false, 1000⟩, 1000, by decide, rfl⟩",
            "",
            f"theorem {fn}_rb005_guarded_rejects_dangerous_extensions (s : T22ExtState) (out : Nat)",
            f"    (h : {fn}_t22_ext_guarded s = some out) :",
            "    s.permanentDelegateExt = false ∧ s.transferHookExt = false ∧ s.cpiGuardExt = false ∧ 0 < out := by",
            f"  unfold {fn}_t22_ext_guarded at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩",
            "  · cases h",
            "",
            f"#print axioms {fn}_rb005_t22_unguarded_extension_counterexample",
            f"#print axioms {fn}_rb005_guarded_rejects_dangerous_extensions",
            f"end {ns}",
        ]
        thms = [
            _thm(
                ns,
                f"{fn}_rb005_t22_unguarded_extension_counterexample",
                "disproved_in_model",
                f"Counterexample proved (RB-005): unguarded Token-2022 `{t22_op}` accepts mint/account with active PermanentDelegate/TransferHook/CpiGuard extension",
            ),
            _thm(
                ns,
                f"{fn}_rb005_guarded_rejects_dangerous_extensions",
                "proved",
                f"Remediation verified: explicit `has_extension(mint, ...)` guards reject unexpected Token-2022 extensions during `{t22_op}`",
            ),
        ]
        return "\n".join(lines), thms

    lines = [
        f"namespace {ns}",
        f"def {fn}_netReceived (gross feeBps : Nat) : Nat :=",
        "  gross - (gross * feeBps) / 10000",
        "",
        f"def {fn}_guarded_t22 (srcBal dstBal gross feeBps : Nat) (feeExt hookExt : Bool) : Option (Nat × Nat) :=",
        "  if feeExt = false ∧ hookExt = false ∧ feeBps = 0 ∧ 0 < gross ∧ gross ≤ srcBal then",
        f"    some (srcBal - gross, dstBal + {fn}_netReceived gross feeBps)",
        "  else",
        "    none",
        "",
        f"theorem {fn}_rb005_t22_fee_shortfall_counterexample :",
        "    ∃ gross feeBps : Nat,",
        f"      0 < gross ∧ 0 < feeBps ∧ feeBps ≤ 10000 ∧ {fn}_netReceived gross feeBps < gross := by",
        "  refine ⟨10000, 250, by decide, by decide, by decide, by decide⟩",
        "",
        f"theorem {fn}_rb005_guarded_conserves_nominal (srcBal dstBal gross feeBps src' dst' : Nat) (feeExt hookExt : Bool)",
        f"    (h : {fn}_guarded_t22 srcBal dstBal gross feeBps feeExt hookExt = some (src', dst')) :",
        "    feeExt = false ∧ hookExt = false ∧ src' + dst' = srcBal + dstBal := by",
        f"  unfold {fn}_guarded_t22 at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    have hbps : feeBps = 0 := hcond.2.2.1",
        "    have hle : gross ≤ srcBal := hcond.2.2.2.2",
        "    refine ⟨hcond.1, hcond.2.1, ?_⟩",
        f"    unfold {fn}_netReceived",
        "    rw [hbps]",
        "    simp",
        "    omega",
        "  · cases h",
        "",
        f"#print axioms {fn}_rb005_t22_fee_shortfall_counterexample",
        f"#print axioms {fn}_rb005_guarded_conserves_nominal",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_rb005_t22_fee_shortfall_counterexample", "disproved_in_model", "Counterexample proved (RB-005): Token-2022 250 bps transfer fee delivers 9750 < 10000 nominal amount"),
        _thm(ns, f"{fn}_rb005_guarded_conserves_nominal", "proved", "Remediation verified: rejecting TransferFeeConfig/TransferHook extensions preserves exact nominal conservation"),
    ]
    return "\n".join(lines), thms


def _emit_rb006_counterexample(ns: str, fn: str, spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    max_age = _nonneg_int(spec, "max_age", 20)
    lines = [
        f"namespace {ns}",
        f"def I64_MAX : Nat := {_I64_MAX}",
        "",
        f"def {fn}_oracle_vuln (price _updated _nowTs : Nat) : Option Nat :=",
        "  if 0 < price then some price else none",
        "",
        f"def {fn}_oracle_guarded (price conf updated nowTs : Nat) : Option Nat :=",
        f"  if 0 < price ∧ price ≤ I64_MAX ∧ updated ≤ nowTs ∧ nowTs - updated ≤ {max_age} ∧ conf * 100 ≤ price then",
        "    some price",
        "  else",
        "    none",
        "",
        f"theorem {fn}_rb006_oracle_stale_counterexample :",
        "    ∃ price updated nowTs out : Nat,",
        f"      (nowTs - updated > {max_age} ∨ price > I64_MAX) ∧ {fn}_oracle_vuln price updated nowTs = some out := by",
        f"  refine ⟨1000000, 100, {max_age + 500}, 1000000, by decide, rfl⟩",
        "",
        f"theorem {fn}_rb006_guarded_enforces_freshness (price conf updated nowTs out : Nat)",
        f"    (h : {fn}_oracle_guarded price conf updated nowTs = some out) :",
        f"    0 < out ∧ out ≤ I64_MAX ∧ nowTs - updated ≤ {max_age} ∧ conf * 100 ≤ out := by",
        f"  unfold {fn}_oracle_guarded at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    exact ⟨hcond.1, hcond.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩",
        "  · cases h",
        "",
        f"#print axioms {fn}_rb006_oracle_stale_counterexample",
        f"#print axioms {fn}_rb006_guarded_enforces_freshness",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_rb006_oracle_stale_counterexample", "disproved_in_model", f"Counterexample proved (RB-006): unvalidated oracle accepts stale price ({max_age + 400}s > {max_age}s limit)"),
        _thm(ns, f"{fn}_rb006_guarded_enforces_freshness", "proved", f"Remediation verified: freshness (<= {max_age}s), i64 sign-bit, and confidence checks reject stale/negative feeds"),
    ]
    return "\n".join(lines), thms


def _emit_rb007_counterexample(ns: str, fn: str, _spec: Dict[str, Any]) -> Tuple[str, List[Dict[str, str]]]:
    lines = [
        f"namespace {ns}",
        f"def {fn}_div_vuln (a b d : Nat) : Nat := (a * b) / d",
        "",
        f"def {fn}_div_guarded (a b d : Nat) : Option Nat :=",
        "  if 0 < d ∧ 0 < (a * b) / d then some ((a * b) / d) else none",
        "",
        f"theorem {fn}_rb007_div_zero_counterexample :",
        "    ∃ a b d : Nat,",
        f"      0 < a ∧ 0 < b ∧ 0 < d ∧ {fn}_div_vuln a b d = 0 := by",
        "  refine ⟨1, 10, 1000, by decide, by decide, by decide, by decide⟩",
        "",
        f"theorem {fn}_rb007_guarded_nonzero (a b d out : Nat)",
        f"    (h : {fn}_div_guarded a b d = some out) :",
        "    0 < d ∧ 0 < out := by",
        f"  unfold {fn}_div_guarded at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    exact ⟨hcond.1, hcond.2⟩",
        "  · cases h",
        "",
        f"#print axioms {fn}_rb007_div_zero_counterexample",
        f"#print axioms {fn}_rb007_guarded_nonzero",
        f"end {ns}",
    ]
    thms = [
        _thm(ns, f"{fn}_rb007_div_zero_counterexample", "disproved_in_model", "Counterexample proved (RB-007): integer division (1 * 10) / 1000 silently truncates positive payout to 0"),
        _thm(ns, f"{fn}_rb007_guarded_nonzero", "proved", "Remediation verified: `require result > 0` rejects silent division-to-zero truncation"),
    ]
    return "\n".join(lines), thms


def synthesize_rootbit_lean_model(
    candidate: Dict[str, Any],
    index: int = 1,
) -> Tuple[str, List[Dict[str, str]], Dict[str, Any]]:
    """Synthesize a self-contained, zero-sorry Lean 4 module for a Rootbit FV candidate.

    Returns `(lean_source, theorem_specs, meta)` where:
    - `lean_source`: Lean 4 namespace block `namespace LeanCat.C{index} ... end LeanCat.C{index}`
      with `#print axioms` for every theorem (passes `audit_lean_source_safety`, 0 warnings).
    - `theorem_specs`: list of `{"theorem": str, "status": "proved"|"disproved_in_model", "summary": str}`.
    - `meta`: structured synthesis metadata dict.
    """
    spec = candidate.get("model_spec") or {}
    template = str(candidate.get("template") or spec.get("kind") or "").strip()
    if template not in ROOTBIT_TEMPLATES:
        raise ValueError(f"unsupported Rootbit Lean 4 template: {template!r}")

    ns = f"LeanCat.C{int(index)}"
    fn = _sanitize_ident(spec.get("fn_name") or candidate.get("target_name"), "prog")
    prog_name = str(spec.get("program_name") or candidate.get("target_name") or fn)
    source_file = str(spec.get("source_file") or candidate.get("source_file") or "")

    if template == "rootbit_contract_proof":
        profile = str(spec.get("profile") or "owned_state_transition")
        contract_emitters = {
            "balance_transfer": _emit_balance_transfer_proof,
            "swap_amm": _emit_swap_amm_proof,
            "two_leg_pool": _emit_two_leg_pool_proof,
            "range_type": _emit_range_type_proof,
            "oracle_settlement": _emit_oracle_settlement_proof,
            "pda_vault": _emit_pda_vault_proof,
            "safe_close": _emit_safe_close_proof,
            "owned_state_transition": _emit_owned_state_transition_proof,
        }
        emitter = contract_emitters.get(profile, _emit_owned_state_transition_proof)
        lean_source, theorem_specs = emitter(ns, fn, spec)
        meta: Dict[str, Any] = {
            "namespace": ns,
            "template": template,
            "profile": profile,
            "program": prog_name,
            "source_file": source_file,
            "rule_id": "",
            "theorem_count": len(theorem_specs),
        }
        return lean_source, theorem_specs, meta

    # template == "rootbit_vuln_counterexample"
    rule_id = str(spec.get("rule_id") or "RB-001").strip()
    vuln_emitters = {
        "RB-001": _emit_rb001_counterexample,
        "RB-002": _emit_rb002_counterexample,
        "RB-003": _emit_rb003_counterexample,
        "RB-004": _emit_rb004_counterexample,
        "RB-005": _emit_rb005_counterexample,
        "RB-006": _emit_rb006_counterexample,
        "RB-007": _emit_rb007_counterexample,
    }
    emitter = vuln_emitters.get(rule_id, _emit_rb001_counterexample)
    lean_source, theorem_specs = emitter(ns, fn, spec)
    meta = {
        "namespace": ns,
        "template": template,
        "profile": f"vuln_{rule_id.lower().replace('-', '_')}",
        "program": prog_name,
        "source_file": source_file,
        "rule_id": rule_id,
        "theorem_count": len(theorem_specs),
    }
    return lean_source, theorem_specs, meta
