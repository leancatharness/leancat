"""Deterministic Solana exploit-playbook retrieval and LLM prompt formatting.

All source matching runs exclusively on comment/string-masked Rust source and
structured `ProgramIR` metadata so comments or string literals never cause
false-positive playbook retrieval.
"""
from __future__ import annotations

import copy
import re
from typing import Any, Dict, List, Optional, Pattern, Sequence, Tuple

from leancat.analyze.rust_parser import (
    CargoSummary,
    ProgramIR,
    mask_rust_code,
    parse_cargo_toml,
)
from leancat.ingest import AuditWorkspace
from leancat.knowledge.rattle_exploits import (
    RATTLE_EXPLOIT_PATTERNS,
    search_rattle_exploits,
)
from leancat.knowledge.rootbit_exploits import (
    ROOTBIT_EXPLOIT_PATTERNS,
    search_rootbit_exploits,
)
from leancat.knowledge.solana_exploits import EXPLOIT_PLAYBOOKS

_MIN_RETRIEVAL_SCORE = 3

# Specific regexes carry higher weight; broad supporting tokens require either
# additional regex hits or structural IR signals to cross `_MIN_RETRIEVAL_SCORE`.
_BROAD_PATTERN_SNIPPETS: Tuple[str, ...] = (
    r"\bTokenAccount\b",
    r"\bCpiContext::new",
    r"\b(?:token|token_interface)::(?:transfer",
    r"\bVec\s*<",
    r"\.push\s*\(",
    r"\brealloc\s*=",
    r"\.load_init\s*\(\s*\)|\.load_mut\s*\(\s*\)",
    r"\bfind_program_address\s*\(",
    r"\bmint_to\s*\(",
    r"\b(?:token|token_interface)::mint_to\b",
    r"\bset_return_data\s*\(",
)

_HIGH_SIGNAL_PATTERN_SNIPPETS: Tuple[str, ...] = (
    r"\bload_instruction_at\s*\(",
    r"\bget_return_data\s*\(",
    r"\b(?:tick_account|tick_array|tick_state|tick_lower|tick_upper)\b",
    r"#\[\s*account\s*\(\s*zero_copy\b",
    r"\bAccountLoader\s*<",
    r"\bbytemuck::",
    r"\.as_bytes\s*\(\s*\)\s*,\s*[^,\]]+\.(?:as_bytes|as_ref)\s*\(\s*\)",
    r"\.as_ref\s*\(\s*\)\s*,\s*[^,\]]+\.as_bytes\s*\(\s*\)",
    r"\b(?:PermanentDelegate|TransferHook|TransferFeeConfig|MintCloseAuthority)\b",
)


def _pattern_weight(pattern: str) -> int:
    for snippet in _HIGH_SIGNAL_PATTERN_SNIPPETS:
        if snippet in pattern:
            return 4
    for snippet in _BROAD_PATTERN_SNIPPETS:
        if snippet in pattern:
            return 1
    return 3


_COMPILED_TRIGGERS: Dict[str, Tuple[Tuple[str, Pattern[str], int], ...]] = {
    pb["id"]: tuple(
        (pat, re.compile(pat), _pattern_weight(pat))
        for pat in pb.get("trigger_patterns", ())
    )
    for pb in EXPLOIT_PLAYBOOKS
}

_CPI_CALL_RE = re.compile(
    r"\b(?:CpiContext::new(?:_with_signer)?|invoke_signed|invoke|"
    r"(?:token|token_interface)::(?:transfer|transfer_checked|mint_to|burn))\b"
)
_POST_CPI_READ_RE = re.compile(r"\.\s*(?:amount|supply|balance|delegated_amount)\b")
_RELOAD_RE = re.compile(r"\.\s*reload\s*\(\s*\)")
_MATH_OP_RE = re.compile(r"\bchecked_(?:div|mul)\s*\(|[*/]")
_ORACLE_HINT_RE = re.compile(
    r"\b(?:oracle|price_feed|pyth|switchboard|get_price|twap|perp|margin|health|unrealized_pnl|collateral_weight)\b"
)
_SPOT_HANDLER_NAME_RE = re.compile(
    r"(?:borrow|mint|liquidat|price|value|quote|collateral|swap|buy|sell|curve|redeem)",
    re.IGNORECASE,
)
_ORACLE_HANDLER_NAME_RE = re.compile(
    r"(?:borrow|liquidat|perp|margin|withdraw|open_position|close_position|health|settle)",
    re.IGNORECASE,
)
_MINT_REDEEM_NAME_RE = re.compile(
    r"(?:mint|burn|withdraw|redeem|borrow|issue|collateral)",
    re.IGNORECASE,
)
_SEEDS_BLOCK_RE = re.compile(r"\bseeds\s*=\s*\[([^\]]+)\]", re.DOTALL)
_VARLEN_SEED_RE = re.compile(
    r"^[A-Za-z_][A-Za-z0-9_.]*\.(?:as_bytes|as_ref)\s*\(\s*\)$"
)
_FIXED_SEED_HINT_RE = re.compile(
    r"(?:\.key\s*\(\s*\)|\.to_(?:le|be)_bytes\s*\(\s*\)|_key\b|\bpubkey\b|\bauthority\b|\bmint\b|\bpool\b|\bvault\b|\buser\b|\bowner\b|\bpayer\b)",
    re.IGNORECASE,
)
_RETURN_DATA_IGNORE_PID_RE = re.compile(
    r"get_return_data\s*\(\s*\).*?(?:\(\s*_\s*,|\.1\b)", re.DOTALL
)
_FLASH_HINT_RE = re.compile(
    r"\b(?:flash|repay|borrow|introspect|load_current_index_checked|get_stack_height|TRANSACTION_LEVEL_STACK_HEIGHT)\b",
    re.IGNORECASE,
)
_STACK_HEIGHT_RE = re.compile(r"\b(?:get_stack_height|TRANSACTION_LEVEL_STACK_HEIGHT)\b")
_FOR_LOOP_RE = re.compile(r"\bfor\s+[A-Za-z_][A-Za-z0-9_]*\s+in\b")


def _clone_playbook(playbook: Dict[str, Any]) -> Dict[str, Any]:
    return copy.deepcopy(playbook)


def _masked_corpus(ir: ProgramIR) -> Dict[str, str]:
    masked_map: Dict[str, str] = {}
    for relpath, source in sorted(ir.files.items()):
        if relpath in ir.masked_files:
            masked_map[relpath] = ir.masked_files[relpath]
        else:
            masked_map[relpath] = mask_rust_code(source)
    return masked_map


def _cargo_summaries(ir: ProgramIR, workspace: Optional[AuditWorkspace]) -> List[CargoSummary]:
    if ir.cargo_summaries:
        return list(ir.cargo_summaries)
    if workspace is not None and workspace.cargo_manifests:
        return [
            parse_cargo_toml(rel, text)
            for rel, text in sorted(workspace.cargo_manifests.items())
        ]
    return []


def _has_adjacent_varlen_seeds(masked_code: str) -> bool:
    for match in _SEEDS_BLOCK_RE.finditer(masked_code):
        raw_items = [item.strip() for item in match.group(1).split(",")]
        prev_varlen = False
        for item in raw_items:
            if not item:
                continue
            compact = " ".join(item.split())
            # Masked byte-string literal (b"...") collapses to "b", acting as a static separator.
            if compact == "b" or compact.startswith("."):
                prev_varlen = False
                continue
            is_varlen = bool(_VARLEN_SEED_RE.match(compact)) and not bool(
                _FIXED_SEED_HINT_RE.search(compact)
            )
            if is_varlen and prev_varlen:
                return True
            prev_varlen = is_varlen
    return False


def _collect_ir_signals(
    ir: ProgramIR,
    masked_blob: str,
    cargo_list: Sequence[CargoSummary],
) -> Dict[str, List[Tuple[str, int]]]:
    """Extract structured ProgramIR attack-surface signals per exploit playbook ID."""
    signals: Dict[str, List[Tuple[str, int]]] = {}

    def add(playbook_id: str, label: str, weight: int) -> None:
        bucket = signals.setdefault(playbook_id, [])
        if not any(existing == label for existing, _ in bucket):
            bucket.append((label, weight))

    # 1. AccountsStruct signals
    for acct_struct in ir.accounts_structs.values():
        field_names_lower = [f.name.lower() for f in acct_struct.fields]
        has_pool_like = any(
            any(tok in name for tok in ("pool", "market", "clmm", "whirlpool", "amm"))
            for name in field_names_lower
        )
        has_collateral_like = any(
            any(tok in name for tok in ("collateral", "saber", "backing", "lp_"))
            for name in field_names_lower
        )
        has_mint_like = any("mint" in name for name in field_names_lower)

        for fld in acct_struct.fields:
            lname = fld.name.lower()
            inner = fld.inner_type or ""

            # EXP-WORMHOLE: untyped instructions sysvar account
            if (
                any(tok in lname for tok in ("sysvar", "instruction"))
                and fld.wrapper_type in {"AccountInfo", "UncheckedAccount"}
                and not fld.has_address
            ):
                add("EXP-WORMHOLE", f"accounts:untyped_sysvar_field({acct_struct.name}.{fld.name})", 4)

            # EXP-CASHIO: collateral / swap / vault / bank chain
            if has_collateral_like and (
                inner == "TokenAccount"
                or any(tok in lname for tok in ("collateral", "saber", "pool", "bank", "vault", "mint"))
            ):
                add("EXP-CASHIO", f"accounts:collateral_token_chain({acct_struct.name})", 4)
            if (
                any(tok in lname for tok in ("collateral", "saber", "backing", "lp_token", "bank"))
                and not fld.has_one
                and not fld.has_seeds
                and not fld.constraints
            ):
                add("EXP-CASHIO", f"accounts:unconstrained_collateral({acct_struct.name}.{fld.name})", 3)
            if (
                has_mint_like
                and inner == "TokenAccount"
                and any(tok in lname for tok in ("collateral", "vault", "pool", "bank"))
                and not fld.has_one
                and not fld.constraints
            ):
                add("EXP-CASHIO", f"accounts:unconstrained_mint_vault({acct_struct.name}.{fld.name})", 2)

            # EXP-CREMA: tick / fee / reward / position account alongside pool
            if any(
                tok in lname
                for tok in ("tick_account", "tick_array", "tick_state", "tick_lower", "tick_upper", "fee_account", "reward_vault", "position")
            ):
                if has_pool_like:
                    add("EXP-CREMA", f"accounts:pool_tick_or_fee({acct_struct.name}.{fld.name})", 4)
                if (
                    fld.wrapper_type in {"AccountInfo", "UncheckedAccount"}
                    or (not fld.has_one and not fld.has_seeds and not fld.constraints)
                ):
                    add("EXP-CREMA", f"accounts:unvalidated_tick_or_fee({acct_struct.name}.{fld.name})", 3)

            # EXP-PDA-COLLISION: PDA seeds without bump
            if fld.has_seeds and not fld.has_bump:
                add("EXP-PDA-COLLISION", f"accounts:pda_seeds_without_bump({acct_struct.name}.{fld.name})", 3)

            # EXP-TOKEN2022: InterfaceAccount<Mint|TokenAccount> or Interface<TokenInterface>
            if fld.wrapper_type in {"InterfaceAccount", "Interface"} and inner in {
                "Mint",
                "TokenAccount",
                "TokenInterface",
            }:
                add("EXP-TOKEN2022", f"accounts:token_interface({acct_struct.name}.{fld.name})", 4)

            # EXP-ZEROCOPY: AccountLoader field
            if fld.wrapper_type == "AccountLoader":
                add("EXP-ZEROCOPY", f"accounts:account_loader({acct_struct.name}.{fld.name})", 4)

    # Adjacent variable-length PDA seeds in masked Rust code
    if _has_adjacent_varlen_seeds(masked_blob):
        add("EXP-PDA-COLLISION", "accounts:adjacent_varlen_pda_seeds", 5)

    # 2. StateStruct signals
    vec_state_fields: List[str] = []
    for st in ir.state_structs.values():
        if st.is_zero_copy:
            add("EXP-ZEROCOPY", f"state:zero_copy_struct({st.name})", 4)
        for fld in st.fields:
            lname = fld.name.lower()
            if re.search(r"\bVec\s*<", fld.raw_type):
                vec_state_fields.append(f"{st.name}.{fld.name}")
                add("EXP-VEC-CU-DOS", f"state:onchain_vec_field({st.name}.{fld.name})", 4)
            if any(tok in lname for tok in ("virtual_price", "floor_price", "bonding", "reserve_a", "reserve_b")):
                add("EXP-NIRVANA", f"state:amm_or_curve_field({st.name}.{fld.name})", 3)
            if any(tok in lname for tok in ("perp", "margin", "oracle", "borrow_limit", "max_borrow", "health")):
                add("EXP-MANGO", f"state:lending_or_perp_field({st.name}.{fld.name})", 3)

    # 3. Instruction and helper function signals
    all_fns = ir.instructions if ir.instructions else ir.functions
    init_loader_contexts = {
        sname: [
            f.name
            for f in s.fields
            if f.wrapper_type == "AccountLoader" and (f.is_init or f.is_init_if_needed)
        ]
        for sname, s in ir.accounts_structs.items()
    }

    for fn in all_fns:
        body = fn.masked_body

        # EXP-WORMHOLE: deprecated load_instruction_at
        if re.search(r"\bload_instruction_at\s*\(", body):
            add("EXP-WORMHOLE", f"instruction:deprecated_load_instruction_at({fn.name})", 5)

        # EXP-CASHIO: mint/burn/redeem instruction with collateral context
        if _MINT_REDEEM_NAME_RE.search(fn.name) and re.search(
            r"\b(?:mint_to|collateral|saber_swap|lp_mint|backing)\b", body
        ):
            add("EXP-CASHIO", f"instruction:mint_or_collateral_flow({fn.name})", 3)

        # EXP-NIRVANA: spot token balance pricing in borrow/mint/price/collateral handler
        if (
            _SPOT_HANDLER_NAME_RE.search(fn.name)
            and re.search(r"(?:\.amount\b|\breserve_[ab]\b|\bvault_[ab]\b)", body)
            and _MATH_OP_RE.search(body)
        ):
            add("EXP-NIRVANA", f"instruction:spot_reserve_pricing({fn.name})", 5)

        # EXP-MANGO: oracle + lending/perp/borrow/liquidation handler
        if _ORACLE_HANDLER_NAME_RE.search(fn.name) and _ORACLE_HINT_RE.search(body):
            add("EXP-MANGO", f"instruction:oracle_margin_or_borrow({fn.name})", 4)

        # EXP-JET-RELOAD: post-CPI account field read without .reload()
        cpi_match = _CPI_CALL_RE.search(body)
        if cpi_match:
            after_cpi = body[cpi_match.end() :]
            if _POST_CPI_READ_RE.search(after_cpi):
                if not _RELOAD_RE.search(after_cpi):
                    add("EXP-JET-RELOAD", f"instruction:post_cpi_read_without_reload({fn.name})", 5)
                else:
                    add("EXP-JET-RELOAD", f"instruction:post_cpi_reload_checked({fn.name})", 3)

        # EXP-CPI-RETURNDATA: get_return_data() usage
        if re.search(r"\bget_return_data\s*\(", body):
            add("EXP-CPI-RETURNDATA", f"instruction:cpi_get_return_data({fn.name})", 4)
            if _RETURN_DATA_IGNORE_PID_RE.search(body):
                add("EXP-CPI-RETURNDATA", f"instruction:unchecked_return_data_pid({fn.name})", 3)

        # EXP-PDA-COLLISION: create_program_address without find_program_address
        if re.search(r"\bcreate_program_address\s*\(", body) and not re.search(
            r"\bfind_program_address\s*\(", body
        ):
            add("EXP-PDA-COLLISION", f"instruction:non_canonical_create_pda({fn.name})", 4)

        # EXP-INTROSPECTION: instructions sysvar introspection in flash-loan / CPI flow
        has_ix_load = bool(
            re.search(r"\b(?:load_instruction_at_checked|load_current_index_checked)\s*\(", body)
        )
        if has_ix_load and (_FLASH_HINT_RE.search(body) or _FLASH_HINT_RE.search(fn.name)):
            add("EXP-INTROSPECTION", f"instruction:sysvar_introspection_flow({fn.name})", 4)
            if not _STACK_HEIGHT_RE.search(body):
                add("EXP-INTROSPECTION", f"instruction:introspection_no_stack_height({fn.name})", 3)

        # EXP-ZEROCOPY: AccountLoader init paired with load_mut()
        if fn.context_struct and init_loader_contexts.get(fn.context_struct):
            if re.search(r"\.load_mut\s*\(\s*\)", body):
                add("EXP-ZEROCOPY", f"instruction:loader_load_mut_on_init({fn.name})", 5)

        # EXP-VEC-CU-DOS: pushing or looping over state Vec
        if vec_state_fields and (re.search(r"\.push\s*\(", body) or _FOR_LOOP_RE.search(body)):
            add("EXP-VEC-CU-DOS", f"instruction:state_vec_growth_or_loop({fn.name})", 4)

    # 4. Cargo manifest signals
    for cargo in cargo_list:
        if cargo.uses_token_2022:
            add("EXP-TOKEN2022", f"cargo:uses_token_2022({cargo.file})", 4)

    return signals


_ROOTBIT_PATTERN_TRIGGERS: Dict[str, Tuple[Tuple[str, Pattern[str], int], ...]] = {
    "EXP-RB-001": (
        (r"\baccount\s+\w+.*\bmut\b", re.compile(r"\baccount\s+\w+[^\n]*\bmut\b"), 3),
        (r"\b(?:owned|signer|authority)\b", re.compile(r"\b(?:owned|signer|authority)\b"), 2),
    ),
    "EXP-RB-002": (
        (r"\b(?:checked\s+)?enum\b", re.compile(r"\b(?:checked\s+)?enum\b"), 4),
        (r"\.(?:kind|disc)\b", re.compile(r"\.(?:kind|disc)\b"), 4),
    ),
    "EXP-RB-003": (
        (r"\bclose\s*\(", re.compile(r"\bclose\s*\("), 5),
    ),
    "EXP-RB-004": (
        (r"\bpda\b", re.compile(r"\bpda\b"), 4),
        (r"\b(?:invoke|transfer_checked|mint_to_checked|burn_checked)\s*\(", re.compile(r"\b(?:invoke|transfer_checked|mint_to_checked|burn_checked)\s*\("), 3),
    ),
    "EXP-RB-005": (
        (r"\b(?:token2022|mint2022|has_extension)\b", re.compile(r"\b(?:token2022|mint2022|has_extension)\b"), 5),
    ),
    "EXP-RB-006": (
        (r"\b(?:clockvar|unix_timestamp)\b", re.compile(r"\b(?:clockvar|unix_timestamp)\b"), 5),
        (r"\b(?:oracle|price|confidence|feed)\b", re.compile(r"\b(?:oracle|price|confidence|feed)\b"), 3),
    ),
    "EXP-RB-007": (
        (r"\bmuldiv\s*\(|/", re.compile(r"\bmuldiv\s*\(|(?<![/])/(?![/])"), 3),
        (r"\belse\s+\d+\b", re.compile(r"\belse\s+\d+\b"), 2),
    ),
    "EXP-RB-008": (
        (r"^\s*use\s+", re.compile(r"(?m)^\s*use\s+[A-Za-z0-9_./-]+"), 4),
    ),
}


def _strip_rootbit_comments(source: str) -> str:
    """Strip `# ...` and `// ...` line comments from Rootbit source for deterministic signal matching."""
    cleaned_lines: List[str] = []
    for line in source.splitlines():
        out = line.split("#", 1)[0]
        out = out.split("//", 1)[0]
        cleaned_lines.append(out)
    return "\n".join(cleaned_lines)


def _score_rootbit_exploits(workspace: AuditWorkspace) -> List[Dict[str, Any]]:
    rootbit_files = getattr(workspace, "rootbit_files", None) or {}
    if not rootbit_files:
        return []
    rootbit_manifests = getattr(workspace, "rootbit_manifests", None) or {}
    stripped_blob = "\n".join(
        _strip_rootbit_comments(src) for _, src in sorted(rootbit_files.items())
    )
    has_lockfile = any(
        k == "Rootbit.lock" or k.endswith("/Rootbit.lock")
        for k in rootbit_manifests
    )

    scored: List[Dict[str, Any]] = []
    for pat in ROOTBIT_EXPLOIT_PATTERNS:
        pid = str(pat["id"])
        total_score = 0
        matched_signals: List[str] = []
        for raw_pat, compiled_pat, weight in _ROOTBIT_PATTERN_TRIGGERS.get(pid, ()):
            if compiled_pat.search(stripped_blob):
                total_score += weight
                matched_signals.append(f"rootbit:{raw_pat}")
        if pid == "EXP-RB-008" and has_lockfile:
            total_score += 5
            matched_signals.append("rootbit:manifest(Rootbit.lock)")
        if total_score >= _MIN_RETRIEVAL_SCORE:
            enriched = _clone_playbook(pat)
            enriched["match_score"] = int(total_score)
            enriched["matched_signals"] = matched_signals
            scored.append(enriched)

    if not scored and ROOTBIT_EXPLOIT_PATTERNS:
        fallback = _clone_playbook(ROOTBIT_EXPLOIT_PATTERNS[0])
        fallback["match_score"] = _MIN_RETRIEVAL_SCORE
        fallback["matched_signals"] = ["rootbit:workspace_baseline"]
        scored.append(fallback)
    return scored


_RATTLE_PATTERN_TRIGGERS: Dict[str, Tuple[Tuple[str, Pattern[str], int], ...]] = {
    "EXP-RAT-001": (
        (r"\b(?:requires|ensures)\s*[\{\[]", re.compile(r"\b(?:requires|ensures)\s*[\{\[]"), 4),
        (r"#\[\s*total\s*\]", re.compile(r"#\[\s*total\s*\]"), 3),
    ),
    "EXP-RAT-002": (
        (r"\bextern\b", re.compile(r"\bextern\b"), 4),
        (r"\buse\s+sol::|#\[\s*entrypoint\s*\]|\bsol_\w+\s*\(", re.compile(r"\buse\s+sol::|#\[\s*entrypoint\s*\]|\bsol_\w+\s*\("), 4),
    ),
    "EXP-RAT-003": (
        (r"\[\s*0\s*;\s*\d+\s*\]", re.compile(r"\[\s*0\s*;\s*\d+\s*\]"), 5),
        (r"\bstate\s*:\s*\[\s*u64\s*;", re.compile(r"\bstate\s*:\s*\[\s*u64\s*;"), 3),
    ),
    "EXP-RAT-004": (
        (r"\([^)]*/[^)]*\)\s*\*", re.compile(r"\([^)]*/[^)]*\)\s*\*"), 5),
        (r"[-*/]", re.compile(r"(?<![/-])-(?![->])|\*|(?<![/])/(?![/*])"), 3),
    ),
    "EXP-RAT-005": (
        (r"\b(?:admit|sorry|postulate)\b", re.compile(r"\b(?:admit|sorry|postulate)\b"), 5),
        (r"--allow-(?:holes|axioms)|:with-axioms", re.compile(r"--allow-(?:holes|axioms)|:with-axioms"), 5),
    ),
    "EXP-RAT-006": (
        (r"\bunsafe\b", re.compile(r"\bunsafe\b"), 5),
        (r"\b(?:loop|while)\b|\[\s*(?:u64|u8)\s*;\s*(?:[5-9]\d{2}|\d{4,})\s*\]", re.compile(r"\b(?:loop|while)\b|\[\s*(?:u64|u8)\s*;\s*(?:[5-9]\d{2}|\d{4,})\s*\]"), 4),
    ),
    "EXP-RAT-007": (
        (r"\b(?:oracle|price|feed|twap|slippage|min_out|swap|token_?2022)\b", re.compile(r"\b(?:oracle|price|feed|twap|slippage|min_out|swap|token_?2022)\b", re.IGNORECASE), 4),
    ),
    "EXP-RAT-008": (
        (r"#\[\s*total\s*\]", re.compile(r"#\[\s*total\s*\]"), 3),
        (r"\brequires\s*\{", re.compile(r"\brequires\s*\{"), 3),
    ),
}


def _strip_rattle_comments(source: str) -> str:
    """Strip `// ...` and `/* ... */` comments from Rattle source for deterministic signal matching."""
    no_block = re.sub(r"/\*.*?\*/", " ", source, flags=re.DOTALL)
    return "\n".join(line.split("//", 1)[0] for line in no_block.splitlines())


def _score_rattle_exploits(workspace: AuditWorkspace) -> List[Dict[str, Any]]:
    rattle_files = getattr(workspace, "rattle_files", None) or {}
    if not rattle_files:
        return []
    rattle_manifests = getattr(workspace, "rattle_manifests", None) or {}
    stripped_blob = "\n".join(
        _strip_rattle_comments(src) for _, src in sorted(rattle_files.items())
    )
    manifest_blob = "\n".join(src for _, src in sorted(rattle_manifests.items()))
    combined_blob = stripped_blob + "\n" + manifest_blob

    scored: List[Dict[str, Any]] = []
    for pat in RATTLE_EXPLOIT_PATTERNS:
        pid = str(pat["id"])
        total_score = 0
        matched_signals: List[str] = []
        hay = combined_blob if pid == "EXP-RAT-005" else stripped_blob
        for raw_pat, compiled_pat, weight in _RATTLE_PATTERN_TRIGGERS.get(pid, ()):
            if compiled_pat.search(hay):
                total_score += weight
                matched_signals.append(f"rattle:{raw_pat}")
        if total_score >= _MIN_RETRIEVAL_SCORE:
            enriched = _clone_playbook(pat)
            enriched["match_score"] = int(total_score)
            enriched["matched_signals"] = matched_signals
            scored.append(enriched)

    if not scored and RATTLE_EXPLOIT_PATTERNS:
        fallback = _clone_playbook(RATTLE_EXPLOIT_PATTERNS[0])
        fallback["match_score"] = _MIN_RETRIEVAL_SCORE
        fallback["matched_signals"] = ["rattle:workspace_baseline"]
        scored.append(fallback)
    return scored


def retrieve_relevant_exploits(
    ir: ProgramIR,
    workspace: Optional[AuditWorkspace] = None,
    *,
    max_items: int = 6,
) -> List[Dict[str, Any]]:
    """Score and return the top historic Solana, Rootbit, and Rattle exploit playbooks matching a workspace.

    Returns `[]` when neither Rust (`ir.files`), Rootbit (`workspace.rootbit_files`), nor
    Rattle (`workspace.rattle_files`) sources are present (e.g. pure Lean 4 workspaces)
    or when `max_items <= 0`.
    """
    has_rootbit = bool(workspace is not None and getattr(workspace, "rootbit_files", None))
    has_rattle = bool(workspace is not None and getattr(workspace, "rattle_files", None))
    if (not ir.files and not has_rootbit and not has_rattle) or max_items <= 0:
        return []

    scored: List[Dict[str, Any]] = []
    if ir.files:
        masked_map = _masked_corpus(ir)
        masked_blob = "\n".join(masked_map.values())
        cargo_list = _cargo_summaries(ir, workspace)
        ir_signals = _collect_ir_signals(ir, masked_blob, cargo_list)

        for playbook in EXPLOIT_PLAYBOOKS:
            pid = playbook["id"]
            total_score = 0
            matched_signals: List[str] = []

            for raw_pat, compiled_pat, weight in _COMPILED_TRIGGERS.get(pid, ()):
                if compiled_pat.search(masked_blob):
                    total_score += weight
                    matched_signals.append(f"pattern:{raw_pat}")

            for sig_label, weight in ir_signals.get(pid, ()):
                total_score += weight
                matched_signals.append(sig_label)

            if total_score >= _MIN_RETRIEVAL_SCORE:
                enriched = _clone_playbook(playbook)
                enriched["match_score"] = int(total_score)
                enriched["matched_signals"] = matched_signals
                scored.append(enriched)

    if has_rootbit and workspace is not None:
        scored.extend(_score_rootbit_exploits(workspace))
    if has_rattle and workspace is not None:
        scored.extend(_score_rattle_exploits(workspace))

    scored.sort(key=lambda item: (-item["match_score"], item["id"]))
    return scored[:max_items]


def search_exploits(query: Optional[str] = None) -> List[Dict[str, Any]]:
    """List all historic Solana exploit playbooks or filter across Solana + Rootbit playbooks by query."""
    if query is None or not str(query).strip():
        return [_clone_playbook(pb) for pb in EXPLOIT_PLAYBOOKS]

    needle = str(query).strip().lower()
    tokens = [tok for tok in needle.split() if tok]
    matches: List[Dict[str, Any]] = []
    seen_ids = set()
    for pb in EXPLOIT_PLAYBOOKS:
        fields: List[str] = [
            str(pb.get("id", "")),
            str(pb.get("name", "")),
            str(pb.get("incident", "")),
            str(pb.get("root_cause", "")),
            *(str(r) for r in pb.get("rule_ids", ())),
            *(str(t) for t in pb.get("tags", ())),
        ]
        lowered_fields = [f.lower() for f in fields]
        combined = " ".join(lowered_fields)
        if any(needle in f for f in lowered_fields) or (
            len(tokens) > 1 and all(tok in combined for tok in tokens)
        ):
            matches.append(_clone_playbook(pb))
            seen_ids.add(str(pb.get("id", "")))

    for rb in search_rootbit_exploits(query):
        rb_id = str(rb.get("id", ""))
        if rb_id not in seen_ids:
            matches.append(rb)
            seen_ids.add(rb_id)
    for rat in search_rattle_exploits(query):
        rat_id = str(rat.get("id", ""))
        if rat_id not in seen_ids:
            matches.append(rat)
            seen_ids.add(rat_id)
    return matches


def format_exploit_brief_for_llm(
    playbooks: Sequence[Dict[str, Any]],
) -> List[Dict[str, Any]]:
    """Return a compact, token-efficient exploit brief for Specialist & Skeptic LLM prompts."""
    brief: List[Dict[str, Any]] = []
    for pb in playbooks:
        brief.append(
            {
                "id": str(pb.get("id", "")),
                "name": str(pb.get("name", "")),
                "incident": str(pb.get("incident", "")),
                "rule_ids": [str(r) for r in pb.get("rule_ids", ())],
                "root_cause": str(pb.get("root_cause", "")),
                "audit_checklist": [str(c) for c in pb.get("audit_checklist", ())],
                "false_positive_guardrails": [
                    str(g) for g in pb.get("false_positive_guardrails", ())
                ],
            }
        )
    return brief
