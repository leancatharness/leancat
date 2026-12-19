"""Cross-file workspace call graph, account-flow indexer, helper-guard propagation, and SOL-042..SOL-045 detectors."""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import PurePosixPath
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from leancat.analyze.detectors import (
    AUTHORITY_FIELD_NAMES,
    AuditFinding,
    EvidenceRef,
    PROGRAM_FIELD_HINTS,
    SEVERITY_ORDER,
    _body_line,
    _extract_macro_calls,
    _extract_seeds_block,
    _find_matching_paren,
    _snippet,
    is_authority_strictly_bound,
)
from leancat.analyze.rust_parser import (
    AccountField,
    AccountsStruct,
    FunctionItem,
    ProgramIR,
    StateStruct,
    _find_matching,
    _leading_attributes,
    _split_top_level,
    mask_rust_code,
)

# ---------------------------------------------------------------------------
# Constants & Patterns
# ---------------------------------------------------------------------------

WORKSPACE_GRAPH_FORMAT = "leancat.workspace-graph.v1"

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

CLOSED_FIELD_NAMES = frozenset({
    "closed",
    "is_closed",
    "revoked",
    "is_revoked",
    "terminated",
    "is_terminated",
})

AUTH_FIELD_SET = frozenset({
    "authority",
    "owner",
    "admin",
    "governor",
    "operator",
    "minter",
    "updater",
    "pauser",
    "pending_authority",
    "pending_owner",
    "pending_admin",
})

SHARED_POOL_NAME_HINTS = (
    "pool",
    "market",
    "protocol",
    "registry",
    "global",
    "factory",
    "exchange",
    "amm",
)
SHARED_POOL_FIELD_HINTS = frozenset({
    "total_liquidity",
    "total_assets",
    "total_deposited",
    "paused",
    "is_paused",
})

INIT_HANDLER_RE = re.compile(r"^(?:init|initialize|create|new)(?:$|_)", re.IGNORECASE)
PAUSE_SETTER_RE = re.compile(
    r"(?:^|_)(?:pause|unpause|set_pause|set_paused|toggle_pause|freeze|unfreeze|"
    r"set_frozen|halt|unhalt|resume|set_emergency_stop)(?:$|_)",
    re.IGNORECASE,
)

CPI_INVOKE_RE = re.compile(
    r"\b(invoke_signed|invoke|CpiContext::new_with_signer|CpiContext::new|"
    r"(?:anchor_spl::)?(?:token|token_2022|token_interface|spl_token|spl_token_2022)::"
    r"(?:transfer_checked|transfer|mint_to|burn|close_account|approve|revoke|set_authority|sync_native)|"
    r"system_program::(?:transfer|create_account|allocate|assign))\s*\("
)

RAW_CPI_RE = re.compile(
    r"\b(invoke_signed|invoke|CpiContext::new_with_signer|CpiContext::new)\s*\("
)

LAMPORT_ZERO_PATS: Tuple[re.Pattern[str], ...] = (
    re.compile(
        r"(?:try_borrow_mut_lamports\s*\(\)\s*\??|lamports\s*\(\)\.borrow_mut\s*\(\)|"
        r"lamports\.borrow_mut\s*\(\))\s*=\s*0\b"
    ),
    re.compile(r"\*\*[^;\n]*lamports[^;\n]*=\s*0\b"),
    re.compile(r"\.sub_lamports\s*\(\s*[^)]*\.lamports\s*\(\)"),
)

RUST_CALL_KEYWORDS = frozenset({
    "if",
    "else",
    "while",
    "for",
    "loop",
    "match",
    "return",
    "Some",
    "None",
    "Ok",
    "Err",
    "Box",
    "Vec",
    "String",
    "Pubkey",
    "AccountMeta",
    "Instruction",
    "Account",
    "Signer",
    "Program",
    "CpiContext",
    "require",
    "require_eq",
    "require_neq",
    "require_keys_eq",
    "require_keys_neq",
    "require_gt",
    "require_gte",
    "require_lt",
    "require_lte",
    "msg",
    "err",
    "assert",
    "assert_eq",
    "assert_ne",
    "panic",
    "format",
    "vec",
    "println",
})

GENERIC_PDA_NAMES = frozenset({
    "pda",
    "expected_pda",
    "derived_pda",
    "derived",
    "key",
    "pubkey",
    "expected_key",
    "addr",
    "address",
    "expected_address",
    "account",
    "account_pda",
    "bump",
    "expected",
})

ARITH_BINOP_RE = re.compile(
    r"(?<!\.)([A-Za-z_][A-Za-z0-9_.]*|\))\s*(\+=|-=|\*=|/=|\+|-|\*|/)\s*([A-Za-z0-9_][A-Za-z0-9_.]*|\()"
)

# ---------------------------------------------------------------------------
# Internal Data Structures
# ---------------------------------------------------------------------------


@dataclass
class _ParamSpec:
    index: int
    name: str
    raw_type: str
    is_self: bool = False
    is_context: bool = False
    context_struct: Optional[str] = None
    is_signer_type: bool = False
    is_program_type: bool = False
    is_account_info: bool = False
    is_token_account: bool = False
    inner_type: Optional[str] = None


@dataclass
class _HelperProfile:
    fn: FunctionItem
    impl_type: Optional[str]
    params: List[_ParamSpec]
    signer_params: Set[int] = field(default_factory=set)
    owner_params: Set[int] = field(default_factory=set)
    authority_bindings: List[Tuple[int, str, int]] = field(default_factory=list)  # (state_idx, auth_field, signer_idx)
    pause_checks: List[Tuple[int, str]] = field(default_factory=list)  # (state_idx, pause_field)
    token_mint_params: Set[int] = field(default_factory=set)
    token_authority_params: Set[int] = field(default_factory=set)
    program_id_checked_params: Set[int] = field(default_factory=set)
    unverified_cpi_program_params: List[Tuple[int, str]] = field(default_factory=list)  # (param_idx, param_name)
    ctx_signer_fields: Set[str] = field(default_factory=set)
    ctx_owner_fields: Set[str] = field(default_factory=set)
    ctx_authority_bindings: List[Tuple[str, str, str]] = field(default_factory=list)  # (acc, auth_field, signer)
    ctx_pause_checks: List[Tuple[str, str]] = field(default_factory=list)  # (acc, pause_field)
    ctx_token_mint_fields: Set[str] = field(default_factory=set)
    ctx_token_auth_fields: Set[str] = field(default_factory=set)
    ctx_program_checked_fields: Set[str] = field(default_factory=set)
    checks_pda: bool = False
    invokes_cpi: bool = False
    cpi_kind: str = ""
    cpi_line: int = 0
    verifies_cpi_program_id: bool = False
    checked_math: bool = False
    closes_account: bool = False
    safe_close: bool = False

    def guard_tags(self) -> List[str]:
        tags: Set[str] = set()
        if self.signer_params or self.ctx_signer_fields:
            tags.add("signer_check")
        if self.owner_params or self.ctx_owner_fields:
            tags.add("owner_check")
        if self.authority_bindings or self.ctx_authority_bindings:
            tags.add("authority_check")
        if self.pause_checks or self.ctx_pause_checks:
            tags.add("pause_check")
        if self.token_mint_params or self.ctx_token_mint_fields:
            tags.add("token_mint_check")
        if self.token_authority_params or self.ctx_token_auth_fields:
            tags.add("token_authority_check")
        if self.program_id_checked_params or self.ctx_program_checked_fields or self.verifies_cpi_program_id:
            tags.add("program_id_check")
        if self.checks_pda:
            tags.add("pda_check")
        if self.checked_math:
            tags.add("checked_math")
        return sorted(tags)


@dataclass
class _CallSite:
    caller: FunctionItem
    callee: FunctionItem
    line: int
    args: List[str]
    is_method_call: bool = False
    receiver: str = ""
    forwards_ctx: bool = False


@dataclass
class _PropagatedGuards:
    signers: Set[str] = field(default_factory=set)
    owners: Set[str] = field(default_factory=set)
    authority_bindings: Set[Tuple[str, str, str]] = field(default_factory=set)  # (state_acc, auth_field, signer_acc)
    pause_guards: Set[Tuple[str, str]] = field(default_factory=set)  # (state_acc, pause_field)
    token_mints: Set[str] = field(default_factory=set)
    token_authorities: Set[str] = field(default_factory=set)
    program_ids: Set[str] = field(default_factory=set)
    checked_math: bool = False
    pda_checked: bool = False
    guard_tags: Set[str] = field(default_factory=set)
    helper_calls: List[str] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Module Path & Import Parsing
# ---------------------------------------------------------------------------


def _file_to_module_path(relpath: str) -> str:
    """Convert a workspace-relative Rust file path into a normalized crate module path."""
    parts = list(PurePosixPath(relpath).parts)
    if "src" in parts:
        idx = len(parts) - 1 - parts[::-1].index("src")
        parts = parts[idx + 1 :]
    if not parts:
        return "crate"
    filename = parts[-1]
    if filename.endswith(".rs"):
        stem = filename[:-3]
    else:
        stem = filename
    prefix = parts[:-1]
    if stem in {"lib", "main"} and not prefix:
        return "crate"
    if stem == "mod":
        return "::".join(prefix) if prefix else "crate"
    return "::".join(prefix + [stem]) if prefix else stem


def _expand_use_tree(prefix: str, body: str) -> List[str]:
    """Expand a Rust `use` path (including `{a, b::c}`) into flat import paths."""
    body = " ".join(body.split()).strip()
    if not body:
        return []
    brace_open = body.find("{")
    if brace_open == -1:
        full = f"{prefix}::{body}" if prefix else body
        return [full.strip(":")]
    brace_close = _find_matching(body, brace_open, "{", "}")
    if brace_close == -1:
        full = f"{prefix}::{body}" if prefix else body
        return [full.strip(":")]
    head = body[:brace_open].rstrip(":").strip()
    new_prefix = f"{prefix}::{head}" if (prefix and head) else (head or prefix)
    inner = body[brace_open + 1 : brace_close]
    out: List[str] = []
    for part in _split_top_level(inner, ",", include_angles=False):
        part = part.strip()
        if not part:
            continue
        if part == "self":
            if new_prefix:
                out.append(new_prefix)
        else:
            out.extend(_expand_use_tree(new_prefix, part))
    return out


def _parse_file_modules_and_imports(
    relpath: str,
    masked: str,
    module_to_file: Dict[str, str],
) -> Tuple[Dict[str, Any], Dict[str, str]]:
    """Parse `mod` declarations and `use` imports for one file; return (module_entry, local_alias_map)."""
    mod_path = _file_to_module_path(relpath)
    declared_mods: Set[str] = set()
    for m in re.finditer(
        r"\b(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*[;{]",
        masked,
    ):
        declared_mods.add(m.group(1))

    imports: List[str] = []
    alias_map: Dict[str, str] = {}
    for m in re.finditer(r"\b(?:pub(?:\s*\([^)]*\))?\s+)?use\s+([^;]+);", masked):
        raw_use = m.group(1).strip()
        for item in _expand_use_tree("", raw_use):
            item = item.strip()
            if not item:
                continue
            imports.append(item)
            alias_match = re.match(r"^(.+?)\s+as\s+([A-Za-z_][A-Za-z0-9_]*)$", item)
            if alias_match:
                target_path = alias_match.group(1).strip()
                local_name = alias_match.group(2).strip()
                alias_map[local_name] = target_path
            elif not item.endswith("::*"):
                local_name = item.rsplit("::", 1)[-1].strip()
                if local_name and local_name != "*":
                    alias_map[local_name] = item

    resolved_targets: Set[str] = set()
    # Resolve `mod foo;`
    for dm in declared_mods:
        candidates = (
            [dm] if mod_path == "crate" else [f"{mod_path}::{dm}", dm]
        )
        for cand in candidates:
            if cand in module_to_file and module_to_file[cand] != relpath:
                resolved_targets.add(module_to_file[cand])

    # Resolve `use crate::...` / `use super::...` / local mod imports
    for imp in imports:
        clean = imp.split(" as ", 1)[0].strip()
        if clean.startswith("crate::"):
            tail = clean[len("crate::") :]
        elif clean.startswith("super::"):
            parent_parts = mod_path.split("::")[:-1] if mod_path != "crate" else []
            tail = clean[len("super::") :]
            if parent_parts:
                tail = "::".join(parent_parts) + "::" + tail
        elif clean.startswith("self::"):
            tail = clean[len("self::") :]
            if mod_path != "crate":
                tail = f"{mod_path}::{tail}"
        else:
            tail = clean
        parts = [p for p in tail.split("::") if p and p != "*"]
        for k in range(len(parts), 0, -1):
            probe = "::".join(parts[:k])
            if probe in module_to_file and module_to_file[probe] != relpath:
                resolved_targets.add(module_to_file[probe])
                break

    entry = {
        "file": relpath,
        "module_path": mod_path,
        "declared_mods": sorted(declared_mods),
        "imports": sorted(set(imports)),
        "resolved_targets": sorted(resolved_targets),
    }
    return entry, alias_map


# ---------------------------------------------------------------------------
# Test-Range, Impl-Block, and Constant Helpers
# ---------------------------------------------------------------------------


def _test_line_ranges(masked_files: Dict[str, str]) -> Dict[str, List[Tuple[int, int]]]:
    ranges: Dict[str, List[Tuple[int, int]]] = {}
    for relpath, masked in masked_files.items():
        file_ranges: List[Tuple[int, int]] = []
        for m in re.finditer(r"\bmod\s+[A-Za-z_][A-Za-z0-9_]*\s*\{", masked):
            attrs, _ = _leading_attributes(masked, m.start())
            if any(re.search(r"#\[\s*cfg\s*\(\s*test\s*\)\s*\]", a) for a in attrs):
                open_idx = masked.find("{", m.start())
                close_idx = _find_matching(masked, open_idx, "{", "}")
                if close_idx != -1:
                    start_ln = masked.count("\n", 0, m.start()) + 1
                    end_ln = masked.count("\n", 0, close_idx) + 1
                    file_ranges.append((start_ln, end_ln))
        for m in re.finditer(
            r"\b(?:pub(?:\s*\([^)]*\))?\s+)?(?:async\s+)?fn\s+[A-Za-z_][A-Za-z0-9_]*\s*(?:<[^>]*>)?\s*\(",
            masked,
        ):
            attrs, _ = _leading_attributes(masked, m.start())
            if any(re.search(r"#\[\s*(?:[A-Za-z0-9_:]+::)?test\b", a) for a in attrs):
                start_ln = masked.count("\n", 0, m.start()) + 1
                file_ranges.append((start_ln, start_ln))
        if file_ranges:
            ranges[relpath] = file_ranges
    return ranges


def _is_test_fn(fn: FunctionItem, test_ranges: Dict[str, List[Tuple[int, int]]]) -> bool:
    for lo, hi in test_ranges.get(fn.file, ()):
        if lo <= fn.start_line <= hi:
            return True
    return False


def _index_impl_blocks(masked_files: Dict[str, str]) -> Dict[str, List[Tuple[int, int, str]]]:
    """Map relpath -> list of (start_line, end_line, type_name) for `impl Type { ... }` blocks."""
    out: Dict[str, List[Tuple[int, int, str]]] = {}
    impl_re = re.compile(
        r"\bimpl\b\s*(?:<[^>]*>\s*)?"
        r"(?:(?:[A-Za-z0-9_:]+(?:<[^>]*>)?)\s+for\s+)?"
        r"(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>]*>)?\s*"
        r"(?:where\b[^{]*)?\{"
    )
    for relpath, masked in masked_files.items():
        blocks: List[Tuple[int, int, str]] = []
        for m in impl_re.finditer(masked):
            open_idx = m.end() - 1
            close_idx = _find_matching(masked, open_idx, "{", "}")
            if close_idx == -1:
                continue
            lo = masked.count("\n", 0, m.start()) + 1
            hi = masked.count("\n", 0, close_idx) + 1
            blocks.append((lo, hi, m.group(1)))
        if blocks:
            out[relpath] = blocks
    return out


def _fn_impl_type(fn: FunctionItem, impl_blocks: Dict[str, List[Tuple[int, int, str]]]) -> Optional[str]:
    for lo, hi, tname in impl_blocks.get(fn.file, ()):
        if lo < fn.start_line <= hi:
            return tname
    return None


def _index_byte_constants(sources: Dict[str, str]) -> Dict[str, str]:
    """Extract simple string/byte-string constants across all files for PDA seed normalization."""
    consts: Dict[str, str] = {}
    pat = re.compile(
        r'\b(?:pub(?:\s*\([^)]*\))?\s+)?const\s+([A-Z][A-Z0-9_]*)\s*:[^=]+=\s*(?:b?"([^"]*)")'
    )
    for _relpath, src in sorted(sources.items()):
        for m in pat.finditer(src):
            consts[m.group(1)] = m.group(2)
    return consts


# ---------------------------------------------------------------------------
# Parameter & Helper Guard Analysis
# ---------------------------------------------------------------------------


def _parse_params(params_raw: str, impl_type: Optional[str]) -> List[_ParamSpec]:
    specs: List[_ParamSpec] = []
    if not params_raw.strip():
        return specs
    parts = _split_top_level(params_raw, ",", include_angles=True)
    for idx, part in enumerate(parts):
        part = part.strip()
        if not part:
            continue
        if re.match(r"^&(?:'[A-Za-z_][A-Za-z0-9_]*\s+)?(?:mut\s+)?self$|^mut\s+self$|^self$", part):
            specs.append(
                _ParamSpec(
                    index=idx,
                    name="self",
                    raw_type=impl_type or "Self",
                    is_self=True,
                    inner_type=impl_type,
                )
            )
            continue
        if ":" not in part:
            continue
        lhs, rhs = part.split(":", 1)
        pname = lhs.strip().split()[-1].lstrip("&").strip()
        ptype = " ".join(rhs.split())
        ctx_m = re.search(
            r"Context\s*<\s*(?:'[A-Za-z_][A-Za-z0-9_]*\s*,\s*)*(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)",
            ptype,
        )
        is_signer_t = bool(re.search(r"\bSigner\s*<", ptype))
        is_prog_t = bool(re.search(r"\b(?:Program|Interface)\s*<", ptype))
        is_acc_info = bool(re.search(r"\b(?:AccountInfo|UncheckedAccount|AccountView)\b", ptype))
        is_tok = bool(re.search(r"\bTokenAccount\b", ptype))
        inner_type: Optional[str] = None
        acc_m = re.search(
            r"\b(?:Account|InterfaceAccount|AccountLoader)\s*<\s*(?:'[A-Za-z_][A-Za-z0-9_]*\s*,\s*)*"
            r"(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)",
            ptype,
        )
        if acc_m:
            inner_type = acc_m.group(1)
        else:
            simple_m = re.match(
                r"^&?\s*(?:'[A-Za-z_][A-Za-z0-9_]*\s+)?(?:mut\s+)?(?:[A-Za-z0-9_]+::)*([A-Z][A-Za-z0-9_]*)(?:<.*>)?$",
                ptype,
            )
            if simple_m and simple_m.group(1) not in {"AccountInfo", "UncheckedAccount", "AccountView", "Signer", "Pubkey", "Program", "Interface", "Context"}:
                inner_type = simple_m.group(1)
        specs.append(
            _ParamSpec(
                index=idx,
                name=pname,
                raw_type=ptype,
                is_context=ctx_m is not None,
                context_struct=ctx_m.group(1) if ctx_m else None,
                is_signer_type=is_signer_t,
                is_program_type=is_prog_t,
                is_account_info=is_acc_info,
                is_token_account=is_tok,
                inner_type=inner_type,
            )
        )
    return specs


def _has_unchecked_raw_arith(masked_body: str) -> bool:
    for mline in masked_body.splitlines():
        cleaned = re.sub(r"->", "  ", mline)
        cleaned = re.sub(r"\.\.=?", "  ", cleaned)
        cleaned = re.sub(r"#\[[^\]]*\]", "", cleaned)
        cleaned = re.sub(r"\*\s*(?:mut|const)\b", "  ", cleaned)
        cleaned = re.sub(r"&\s*(?:mut\s+)?\*+", "  ", cleaned)
        if "checked_" in cleaned or "saturating_" in cleaned:
            continue
        m = ARITH_BINOP_RE.search(cleaned)
        if not m:
            continue
        lhs, op, rhs = m.group(1), m.group(2), m.group(3)
        if lhs in {
            "return", "let", "const", "type", "pub", "fn", "use", "mod", "if", "else", "match",
            "as", "mut", "ref", "in", "unsafe", "move", "where", "while", "for",
        }:
            continue
        if op == "-" and rhs.isdigit() and lhs in {"", "return"}:
            continue
        return True
    return False


def _body_closes_safely(body: str) -> Tuple[bool, bool]:
    """Return (closes_account, safe_close) for a function body."""
    has_zero = any(p.search(body) for p in LAMPORT_ZERO_PATS)
    has_sub_add = bool(re.search(r"\.sub_lamports\s*\(", body) and re.search(r"\.add_lamports\s*\(", body))
    has_anchor_close = bool(re.search(r"\.close\s*\(", body))
    if not (has_zero or has_sub_add or has_anchor_close):
        return False, False
    has_closed_disc = bool(re.search(r"\bCLOSED_ACCOUNT_DISCRIMINATOR\b", body))
    has_data_mut = bool(
        re.search(r"(?:try_borrow_mut_data|data\.borrow_mut)\s*\(\)|\.realloc\s*\(\s*0\b", body)
    )
    has_data_wipe = bool(
        re.search(r"\.fill\s*\(\s*0\s*\)|\.assign\s*\(|copy_from_slice|0xff|255", body)
    )
    safe = has_anchor_close or has_closed_disc or (has_data_mut and has_data_wipe)
    return True, safe


def _analyze_helper_profile(
    fn: FunctionItem,
    impl_type: Optional[str],
    ir: ProgramIR,
) -> _HelperProfile:
    """Inspect a function's parameters and masked body to extract concrete security guards and CPI behavior."""
    params = _parse_params(fn.params, impl_type)
    body = fn.masked_body
    prof = _HelperProfile(fn=fn, impl_type=impl_type, params=params)

    req_eq_calls = _extract_macro_calls(body, "require_keys_eq") + _extract_macro_calls(body, "require_eq")

    # 1. Per-parameter checks
    for p in params:
        pn = re.escape(p.name)
        # Include local variables unwrapped directly from this parameter (e.g. `let x = param?;`)
        p_aliases = [p.name]
        for am in re.finditer(
            rf"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*(?:&?\s*(?:mut\s+)?)?{pn}(?:\?|\.(?:unwrap|ok_or_else|ok_or)\s*\([^)]*\)\??)\s*;",
            body,
        ):
            if am.group(1) != p.name:
                p_aliases.append(am.group(1))
        p_alt = "|".join(re.escape(a) for a in dict.fromkeys(p_aliases))

        # Signer check
        if p.is_signer_type:
            prof.signer_params.add(p.index)
        elif re.search(rf"\b(?:{p_alt})\.is_signer(?:\s*\(\s*\))?\b", body):
            prof.signer_params.add(p.index)

        # Owner check (for AccountInfo / AccountView / Account::to_account_info — skip TokenAccount.owner handled below)
        if not p.is_token_account:
            owner_expr_pat = rf"\b(?:{p_alt})(?:\.to_account_info\s*\(\s*\))?\.owner\b"
            if (
                re.search(
                    rf"{owner_expr_pat}\s*(?:==|!=)|(?:==|!=)\s*&?\*?\s*{owner_expr_pat}|"
                    rf"\b(?:{p_alt})\.is_owned_by\s*\(",
                    body,
                )
                or any(
                    any(re.search(owner_expr_pat, a) for a in args[:2])
                    for args in req_eq_calls
                )
            ):
                prof.owner_params.add(p.index)

        # Token mint & authority check
        if p.is_token_account or "token" in p.name.lower() or "ata" in p.name.lower() or "vault_token" in p.name.lower():
            if (
                re.search(rf"\b{pn}\.mint\s*(?:==|!=)|(?:==|!=)\s*\*?\s*{pn}\.mint\b", body)
                or any(
                    any(re.search(rf"\b{pn}\.mint\b", a) for a in args[:2])
                    for args in req_eq_calls
                )
            ):
                prof.token_mint_params.add(p.index)
            if (
                re.search(rf"\b{pn}\.(?:owner|authority)\s*(?:==|!=)|(?:==|!=)\s*\*?\s*{pn}\.(?:owner|authority)\b", body)
                or any(
                    any(re.search(rf"\b{pn}\.(?:owner|authority)\b", a) for a in args[:2])
                    for args in req_eq_calls
                )
            ):
                prof.token_authority_params.add(p.index)

        # Program ID check (must compare `p`'s key/id, never `p.owner` or `p.authority`)
        if p.is_program_type:
            prof.program_id_checked_params.add(p.index)
        else:
            p_key_only_re = rf"(?:^|[\s&*(]){pn}(?:\.key(?:\s*\(\s*\))?)?(?:\s*$|\s*\))"
            checked_prog = bool(
                re.search(
                    rf"\b{pn}\.key(?:\s*\(\s*\))?\s*(?:==|!=)|"
                    rf"(?:==|!=)\s*&?\*?\s*{pn}\.key(?:\s*\(\s*\))?\b|"
                    rf"check_id\s*\(\s*&?\*?\s*{pn}(?:\.key(?:\s*\(\s*\))?)?\s*\)",
                    body,
                )
                or any(
                    len(args) >= 2
                    and (
                        (
                            re.search(p_key_only_re, args[0].strip())
                            and re.search(r"::(?:ID|id\s*\(\))|expected.*program|program_id", args[1])
                            and not re.search(r"\.(?:owner|authority|mint)\b", args[0])
                        )
                        or (
                            re.search(p_key_only_re, args[1].strip())
                            and re.search(r"::(?:ID|id\s*\(\))|expected.*program|program_id", args[0])
                            and not re.search(r"\.(?:owner|authority|mint)\b", args[1])
                        )
                    )
                    for args in req_eq_calls
                )
            )
            if checked_prog:
                prof.program_id_checked_params.add(p.index)

        # Pause check on state param
        for pf in PAUSE_FIELD_NAMES:
            if re.search(
                rf"!\s*{pn}\.{pf}\b|\b{pn}\.{pf}\s*==\s*false\b|\bif\s+{pn}\.{pf}\b|"
                rf"\b{pn}\.{pf}\s*!=\s*true\b",
                body,
            ):
                prof.pause_checks.append((p.index, pf))

    # 2. Pairwise authority binding between state_param.<auth> and signer_param[.key()]
    for sp in params:
        if sp.is_signer_type or sp.is_program_type or sp.is_context:
            continue
        spn = re.escape(sp.name)
        for auth_name in AUTH_FIELD_SET:
            state_auth_pat = rf"\b{spn}\.{auth_name}(?:\.key\s*\(\))?\b"
            if not re.search(state_auth_pat, body):
                continue
            for kp in params:
                if kp.index == sp.index or kp.is_context or kp.is_program_type:
                    continue
                kpn = re.escape(kp.name)
                key_pat = rf"(?:&|\*)*\b{kpn}(?:\.key(?:\s*\(\s*\))?)?\b"
                matched_eq = bool(
                    re.search(
                        rf"{state_auth_pat}\s*(?:==|!=)\s*{key_pat}|"
                        rf"{key_pat}\s*(?:==|!=)\s*{state_auth_pat}",
                        body,
                    )
                    or any(
                        len(args) >= 2
                        and (
                            (re.search(state_auth_pat, args[0]) and re.search(rf"\b{kpn}\b", args[1]))
                            or (re.search(rf"\b{kpn}\b", args[0]) and re.search(state_auth_pat, args[1]))
                        )
                        for args in req_eq_calls
                    )
                )
                if matched_eq:
                    prof.authority_bindings.append((sp.index, auth_name, kp.index))

    # 3. Context<Struct> parameter checks (e.g. `fn assert_access(ctx: &Context<Withdraw>)`)
    for p in params:
        if not p.is_context:
            continue
        ctx_n = re.escape(p.name)
        for m in re.finditer(rf"\b{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\.is_signer\b", body):
            prof.ctx_signer_fields.add(m.group(1))
        for m in re.finditer(rf"\b{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\.owner\s*(?:==|!=)", body):
            prof.ctx_owner_fields.add(m.group(1))
        for pf in PAUSE_FIELD_NAMES:
            for m in re.finditer(
                rf"(?:!\s*|\bif\s+){ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\.{pf}\b",
                body,
            ):
                prof.ctx_pause_checks.append((m.group(1), pf))
        for m in re.finditer(
            rf"\b{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\.(authority|owner|admin|governor|operator)"
            rf"\s*(?:==|!=)\s*\*?{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)(?:\.key(?:\s*\(\s*\))?)?",
            body,
        ):
            prof.ctx_authority_bindings.append((m.group(1), m.group(2), m.group(3)))
        for args in req_eq_calls:
            if len(args) >= 2:
                m0 = re.search(
                    rf"\b{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\.(authority|owner|admin|governor|operator)\b",
                    args[0],
                )
                m1 = re.search(rf"\b{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\b", args[1])
                if m0 and m1:
                    prof.ctx_authority_bindings.append((m0.group(1), m0.group(2), m1.group(1)))
                else:
                    m0b = re.search(
                        rf"\b{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\.(authority|owner|admin|governor|operator)\b",
                        args[1],
                    )
                    m1b = re.search(rf"\b{ctx_n}\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\b", args[0])
                    if m0b and m1b:
                        prof.ctx_authority_bindings.append((m0b.group(1), m0b.group(2), m1b.group(1)))

    # 4. PDA check
    if re.search(r"\bfind_program_address\s*\(", body) and re.search(
        r"==|!=|require_keys_eq!|require_eq!", body
    ):
        prof.checks_pda = True

    # 5. Checked math
    if re.search(r"\bchecked_(?:add|sub|mul|div)\s*\(", body) and not _has_unchecked_raw_arith(body):
        prof.checked_math = True

    # 6. CPI invocation & unverified CPI program parameters
    raw_cpi_m = RAW_CPI_RE.search(body)
    any_cpi_m = raw_cpi_m or CPI_INVOKE_RE.search(body)
    if any_cpi_m:
        prof.invokes_cpi = True
        prof.cpi_kind = any_cpi_m.group(1)
        prof.cpi_line = _body_line(fn, any_cpi_m.start())
        if prof.program_id_checked_params or prof.ctx_program_checked_fields:
            prof.verifies_cpi_program_id = True
        if raw_cpi_m:
            # Find any raw AccountInfo/UncheckedAccount/AccountView param used as CPI target without ID check
            cpi_ctx_args: List[str] = []
            for cm in re.finditer(r"\bCpiContext::(?:new_with_signer|new)\s*\(", body):
                open_p = cm.end() - 1
                close_p = _find_matching_paren(body, open_p)
                if close_p != -1:
                    cargs = _split_top_level(body[open_p + 1 : close_p], ",", include_angles=False)
                    if cargs:
                        cpi_ctx_args.append(cargs[0])
            for p in params:
                if not p.is_account_info or p.is_program_type:
                    continue
                if p.index in prof.program_id_checked_params:
                    continue
                lname = p.name.lower()
                is_prog_named = "program" in lname or lname in PROGRAM_FIELD_HINTS or any(
                    tok in lname for tok in ("callee", "target_prog", "cpi_prog")
                )
                is_cpi_ctx_prog = any(re.search(rf"\b{re.escape(p.name)}\b", ca) for ca in cpi_ctx_args)
                is_ix_prog_id = bool(
                    re.search(
                        rf"program_id\s*:\s*\*?\s*{re.escape(p.name)}(?:\.key(?:\s*\(\s*\))?)?\b|"
                        rf"instruction::[A-Za-z0-9_]+\s*\(\s*&?\*?\s*{re.escape(p.name)}(?:\.key(?:\s*\(\s*\))?)?",
                        body,
                    )
                )
                if is_prog_named or is_cpi_ctx_prog or is_ix_prog_id:
                    prof.unverified_cpi_program_params.append((p.index, p.name))

    # 7. Account closure
    closes, safe_close = _body_closes_safely(body)
    prof.closes_account = closes
    prof.safe_close = safe_close

    return prof


# ---------------------------------------------------------------------------
# Call Graph Extraction & Resolution
# ---------------------------------------------------------------------------


def _extended_account_aliases(masked_body: str) -> Dict[str, List[str]]:
    """Map context account field names to local aliases (including `.to_account_info()` / `.key()`)."""
    aliases: Dict[str, List[str]] = {}
    pat = re.compile(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*"
        r"&?(?:mut\s+)?ctx\.accounts\.([A-Za-z_][A-Za-z0-9_]*)"
        r"(?:\.(?:as_mut|as_ref|deref|deref_mut|to_account_info|clone)\s*\(\s*\))*\s*;"
    )
    for m in pat.finditer(masked_body):
        var_name, field_name = m.group(1), m.group(2)
        if var_name != field_name:
            aliases.setdefault(field_name, []).append(var_name)
    return aliases


def _reverse_alias_map(masked_body: str) -> Dict[str, str]:
    rev: Dict[str, str] = {}
    for field_name, vars_list in _extended_account_aliases(masked_body).items():
        for v in vars_list:
            rev[v] = field_name
    return rev


def _unpacked_native_accounts(masked_body: str) -> Set[str]:
    names: Set[str] = set()
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*next_account_info\s*\(",
        masked_body,
    ):
        names.add(m.group(1))
    for m in re.finditer(
        r"\blet\s+\[\s*([^\]]+)\]\s*=\s*[A-Za-z_][A-Za-z0-9_]*\b",
        masked_body,
    ):
        for tok in m.group(1).split(","):
            t = tok.strip().lstrip("&").replace("mut ", "").strip()
            if re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", t):
                names.add(t)
    return names


def _resolve_callee(
    qualifier: Optional[str],
    fn_name: str,
    caller: FunctionItem,
    alias_map: Dict[str, str],
    fn_by_name: Dict[str, List[FunctionItem]],
    file_to_mod: Dict[str, str],
) -> Optional[FunctionItem]:
    """Resolve a direct or path-qualified call to a workspace FunctionItem."""
    if fn_name in RUST_CALL_KEYWORDS:
        return None

    # Expand import alias on single-name call or first path segment
    resolved_qual = qualifier
    resolved_name = fn_name
    if not qualifier and fn_name in alias_map:
        full_imp = alias_map[fn_name]
        if "::" in full_imp:
            resolved_qual, resolved_name = full_imp.rsplit("::", 1)
    elif qualifier:
        first_seg = qualifier.split("::", 1)[0]
        if first_seg in alias_map:
            rest = qualifier[len(first_seg) :]
            resolved_qual = alias_map[first_seg] + rest

    candidates = [c for c in fn_by_name.get(resolved_name, []) if not (c.file == caller.file and c.start_line == caller.start_line)]
    if not candidates:
        return None

    if resolved_qual:
        q_clean = resolved_qual
        for prefix in ("crate::", "super::", "self::"):
            if q_clean.startswith(prefix):
                q_clean = q_clean[len(prefix) :]
        q_segs = [s for s in q_clean.split("::") if s]
        best: Optional[FunctionItem] = None
        best_score = -1
        for cand in candidates:
            c_mod = file_to_mod.get(cand.file, "")
            c_segs = [s for s in c_mod.split("::") if s and s != "crate"]
            # Match suffix of candidate module path against qualifier segments
            score = 0
            if c_mod == q_clean:
                score = 100
            elif q_segs and c_segs[-len(q_segs) :] == q_segs:
                score = 80 + len(q_segs)
            elif q_segs and c_segs and c_segs[-1] == q_segs[-1]:
                score = 50
            elif q_segs and cand.file.endswith(f"/{q_segs[-1]}.rs"):
                score = 45
            if cand.file != caller.file:
                score += 5
            if score > best_score and score >= 45:
                best_score = score
                best = cand
        if best is not None:
            return best
        # If qualifier was an explicit struct/type name (e.g. `Vault::assert_authority`), check impl blocks via caller later
        return None

    # Unqualified call: prefer cross-file explicitly imported or unique cross-file match, else same-file
    cross = [c for c in candidates if c.file != caller.file]
    if len(cross) == 1:
        return cross[0]
    if len(candidates) == 1:
        return candidates[0]
    same = [c for c in candidates if c.file == caller.file]
    if len(same) == 1:
        return same[0]
    return None


def _extract_call_sites(
    ir: ProgramIR,
    active_fns: List[FunctionItem],
    profiles: Dict[Tuple[str, str, int], _HelperProfile],
    file_aliases: Dict[str, Dict[str, str]],
    file_to_mod: Dict[str, str],
) -> List[_CallSite]:
    fn_by_name: Dict[str, List[FunctionItem]] = {}
    method_by_type: Dict[Tuple[str, str], List[FunctionItem]] = {}
    for fn in active_fns:
        fn_by_name.setdefault(fn.name, []).append(fn)
        prof = profiles[(fn.file, fn.name, fn.start_line)]
        if prof.impl_type:
            method_by_type.setdefault((prof.impl_type, fn.name), []).append(fn)

    direct_call_re = re.compile(
        r"(?<![A-Za-z0-9_.])(?:([A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*)::)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:::<[^>]*>)?\s*\("
    )
    method_call_re = re.compile(
        r"([A-Za-z_][A-Za-z0-9_.]*)\.([A-Za-z_][A-Za-z0-9_]*)\s*(?:::<[^>]*>)?\s*\("
    )

    sites: List[_CallSite] = []
    for caller in active_fns:
        body = caller.masked_body
        alias_map = file_aliases.get(caller.file, {})
        rev_aliases = _reverse_alias_map(body)
        caller_struct = ir.accounts_structs.get(caller.context_struct or "")
        field_types: Dict[str, str] = {}
        if caller_struct:
            for af in caller_struct.fields:
                if af.inner_type:
                    field_types[af.name] = af.inner_type
        caller_prof = profiles[(caller.file, caller.name, caller.start_line)]
        for p in caller_prof.params:
            if p.inner_type:
                field_types[p.name] = p.inner_type
        # Infer local deserialized variable types (e.g. `let mut pool = try_from_slice_unchecked::<StakePool>(...)?;`)
        for lm in re.finditer(
            r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::\s*(?:&?\s*(?:mut\s+)?)?(?:[A-Za-z0-9_]+::)*([A-Z][A-Za-z0-9_]*))?\s*=\s*"
            r"(?:[A-Za-z0-9_:]+::<\s*(?:[A-Za-z0-9_]+::)*([A-Z][A-Za-z0-9_]*)\s*>|([A-Z][A-Za-z0-9_]*)::(?:try_from_slice|unpack|deserialize|load|from_bytes))",
            body,
        ):
            vname = lm.group(1)
            inferred_t = lm.group(2) or lm.group(3) or lm.group(4)
            if vname and inferred_t and vname not in field_types:
                field_types[vname] = inferred_t

        # 1. Direct & path-qualified calls
        for m in direct_call_re.finditer(body):
            qual = m.group(1)
            cname = m.group(2)
            # Skip macro invocations (`foo!(`) — regex won't match `!` before `(`
            open_p = m.end() - 1
            close_p = _find_matching_paren(body, open_p)
            if close_p == -1:
                continue
            callee = _resolve_callee(qual, cname, caller, alias_map, fn_by_name, file_to_mod)
            if callee is None and qual and "::" not in qual:
                # Associated function `StateStruct::helper(...)`
                cands = method_by_type.get((qual, cname), [])
                if cands:
                    callee = cands[0]
            if callee is None:
                continue
            args = _split_top_level(body[open_p + 1 : close_p], ",", include_angles=False)
            line = _body_line(caller, m.start())
            forwards_ctx = bool(
                caller.context_struct
                and callee.context_struct == caller.context_struct
                and any(re.match(r"^&?\s*(?:mut\s+)?ctx\b", a.strip()) for a in args)
            )
            sites.append(
                _CallSite(
                    caller=caller,
                    callee=callee,
                    line=line,
                    args=args,
                    is_method_call=False,
                    forwards_ctx=forwards_ctx,
                )
            )

        # 2. Method calls (`vault.assert_authority(&ctx.accounts.authority)`)
        for m in method_call_re.finditer(body):
            recv = m.group(1).strip()
            mname = m.group(2)
            if mname in RUST_CALL_KEYWORDS:
                continue
            open_p = m.end() - 1
            close_p = _find_matching_paren(body, open_p)
            if close_p == -1:
                continue
            # Resolve receiver's state struct type
            recv_type: Optional[str] = None
            if recv.startswith("ctx.accounts."):
                fname = recv[len("ctx.accounts.") :].split(".", 1)[0]
                recv_type = field_types.get(fname)
            else:
                base = recv.split(".", 1)[0]
                mapped = rev_aliases.get(base, base)
                recv_type = field_types.get(mapped)
            if not recv_type:
                continue
            cands = method_by_type.get((recv_type, mname), [])
            if not cands:
                continue
            callee = cands[0]
            if callee.file == caller.file and callee.start_line == caller.start_line:
                continue
            raw_args = _split_top_level(body[open_p + 1 : close_p], ",", include_angles=False)
            args = [recv] + raw_args
            line = _body_line(caller, m.start())
            sites.append(
                _CallSite(
                    caller=caller,
                    callee=callee,
                    line=line,
                    args=args,
                    is_method_call=True,
                    receiver=recv,
                )
            )

    return sites


def _extract_caller_account_ref(
    arg_expr: str,
    known_accounts: Set[str],
    rev_aliases: Dict[str, str],
) -> Tuple[Optional[str], bool]:
    """Extract `(account_name, is_key_only)` from a call argument expression."""
    expr = " ".join(arg_expr.split()).strip()
    is_key_only = bool(re.search(r"\.key\s*\(\s*\)\s*$|\.key\s*$", expr))
    # Strip leading refs/derefs/parens
    while expr and expr[0] in "&*( ":
        if expr.startswith("&mut "):
            expr = expr[5:].strip()
        elif expr.startswith("mut "):
            expr = expr[4:].strip()
        else:
            expr = expr[1:].strip()
    expr = expr.rstrip(")").strip()

    if expr == "ctx" or expr.startswith("ctx.") and not expr.startswith("ctx.accounts."):
        return ("__ctx__" if expr == "ctx" else None), False

    m_ctx = re.match(r"^ctx\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\b", expr)
    if m_ctx:
        return m_ctx.group(1), is_key_only

    m_id = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\b", expr)
    if m_id:
        tok = m_id.group(1)
        if tok in rev_aliases:
            return rev_aliases[tok], is_key_only
        if tok in known_accounts:
            return tok, is_key_only
    return None, is_key_only


def _is_thin_dispatcher(fn: FunctionItem, call_sites: List[_CallSite]) -> bool:
    """Return True if `fn` is a thin `#[program]` wrapper that only forwards `ctx` to another instruction file."""
    if not fn.context_struct:
        return False
    fwd = [
        cs
        for cs in call_sites
        if cs.caller is fn and cs.forwards_ctx and cs.callee.file != fn.file
    ]
    if not fwd:
        return False
    # Thin wrapper body has no direct state mutations or CPI calls of its own
    body = fn.masked_body
    if re.search(r"\bctx\.accounts\.", body):
        return False
    if CPI_INVOKE_RE.search(body):
        return False
    return True


def _propagate_guards_along_edges(
    ir: ProgramIR,
    active_fns: List[FunctionItem],
    profiles: Dict[Tuple[str, str, int], _HelperProfile],
    call_sites: List[_CallSite],
) -> Tuple[Dict[Tuple[str, str, int], _PropagatedGuards], Dict[Tuple[str, str, str, str], Set[str]]]:
    """Compute transitive guard propagation from callees to callers (cycle-safe, max depth 4)."""
    # First propagate helper-to-helper parameter guards transitively (up to 3 rounds)
    for _ in range(3):
        changed = False
        for cs in call_sites:
            caller_key = (cs.caller.file, cs.caller.name, cs.caller.start_line)
            callee_key = (cs.callee.file, cs.callee.name, cs.callee.start_line)
            c_prof = profiles[caller_key]
            t_prof = profiles[callee_key]
            caller_param_idx = {p.name: p.index for p in c_prof.params}

            arg_to_caller_pidx: Dict[int, Tuple[int, bool]] = {}
            for idx, arg in enumerate(cs.args):
                ref, is_key_only = _extract_caller_account_ref(arg, set(caller_param_idx), {})
                if ref and ref in caller_param_idx:
                    arg_to_caller_pidx[idx] = (caller_param_idx[ref], is_key_only)

            for s_idx in t_prof.signer_params:
                if s_idx in arg_to_caller_pidx:
                    cp_idx, key_only = arg_to_caller_pidx[s_idx]
                    if not key_only and cp_idx not in c_prof.signer_params:
                        c_prof.signer_params.add(cp_idx)
                        changed = True
            for o_idx in t_prof.owner_params:
                if o_idx in arg_to_caller_pidx:
                    cp_idx, key_only = arg_to_caller_pidx[o_idx]
                    if not key_only and cp_idx not in c_prof.owner_params:
                        c_prof.owner_params.add(cp_idx)
                        changed = True
            for st_idx, auth_f, sig_idx in t_prof.authority_bindings:
                if st_idx in arg_to_caller_pidx and sig_idx in arg_to_caller_pidx:
                    entry = (arg_to_caller_pidx[st_idx][0], auth_f, arg_to_caller_pidx[sig_idx][0])
                    if entry not in c_prof.authority_bindings:
                        c_prof.authority_bindings.append(entry)
                        changed = True
            for st_idx, pf in t_prof.pause_checks:
                if st_idx in arg_to_caller_pidx:
                    entry_p = (arg_to_caller_pidx[st_idx][0], pf)
                    if entry_p not in c_prof.pause_checks:
                        c_prof.pause_checks.append(entry_p)
                        changed = True
            for tm_idx in t_prof.token_mint_params:
                if tm_idx in arg_to_caller_pidx:
                    cp_idx, _ = arg_to_caller_pidx[tm_idx]
                    if cp_idx not in c_prof.token_mint_params:
                        c_prof.token_mint_params.add(cp_idx)
                        changed = True
            for ta_idx in t_prof.token_authority_params:
                if ta_idx in arg_to_caller_pidx:
                    cp_idx, _ = arg_to_caller_pidx[ta_idx]
                    if cp_idx not in c_prof.token_authority_params:
                        c_prof.token_authority_params.add(cp_idx)
                        changed = True
            for pid_idx in t_prof.program_id_checked_params:
                if pid_idx in arg_to_caller_pidx:
                    cp_idx, _ = arg_to_caller_pidx[pid_idx]
                    if cp_idx not in c_prof.program_id_checked_params:
                        c_prof.program_id_checked_params.add(cp_idx)
                        changed = True
            # Propagate unverified CPI forwarding through chained helpers
            if t_prof.invokes_cpi:
                if not c_prof.invokes_cpi:
                    c_prof.invokes_cpi = True
                    c_prof.cpi_kind = t_prof.cpi_kind
                    c_prof.cpi_line = t_prof.cpi_line
                    changed = True
                for u_idx, _u_name in t_prof.unverified_cpi_program_params:
                    if u_idx in arg_to_caller_pidx:
                        cp_idx, _ = arg_to_caller_pidx[u_idx]
                        if cp_idx not in c_prof.program_id_checked_params:
                            cp_name = c_prof.params[cp_idx].name if cp_idx < len(c_prof.params) else ""
                            pair = (cp_idx, cp_name)
                            if pair not in c_prof.unverified_cpi_program_params:
                                c_prof.unverified_cpi_program_params.append(pair)
                                changed = True
        if not changed:
            break

    # Now propagate guards into every caller (especially instruction handlers)
    by_caller: Dict[Tuple[str, str, int], _PropagatedGuards] = {}
    edge_guards: Dict[Tuple[str, str, str, str], Set[str]] = {}

    for cs in call_sites:
        # Cross-file propagation only (prevents altering single-file detector semantics)
        if cs.caller.file == cs.callee.file:
            continue
        caller_key = (cs.caller.file, cs.caller.name, cs.caller.start_line)
        callee_key = (cs.callee.file, cs.callee.name, cs.callee.start_line)
        t_prof = profiles[callee_key]
        pg = by_caller.setdefault(caller_key, _PropagatedGuards())

        struct = ir.accounts_structs.get(cs.caller.context_struct or "")
        known_accounts: Set[str] = set()
        if struct:
            known_accounts.update(f.name for f in struct.fields)
        known_accounts.update(_unpacked_native_accounts(cs.caller.masked_body))
        rev_aliases = _reverse_alias_map(cs.caller.masked_body)

        arg_refs: Dict[int, Tuple[str, bool]] = {}
        for idx, arg in enumerate(cs.args):
            ref, is_key_only = _extract_caller_account_ref(arg, known_accounts, rev_aliases)
            if ref:
                arg_refs[idx] = (ref, is_key_only)

        this_edge_tags: Set[str] = set()

        # Context-forwarding or &ctx helper calls
        forwards_ctx_any = cs.forwards_ctx or any(ref == "__ctx__" for ref, _ in arg_refs.values())
        if forwards_ctx_any:
            for sf in t_prof.ctx_signer_fields:
                pg.signers.add(sf)
                this_edge_tags.add("signer_check")
            for of in t_prof.ctx_owner_fields:
                pg.owners.add(of)
                this_edge_tags.add("owner_check")
            for st_acc, auth_f, sig_acc in t_prof.ctx_authority_bindings:
                pg.authority_bindings.add((st_acc, auth_f, sig_acc))
                this_edge_tags.add("authority_check")
            for st_acc, pf in t_prof.ctx_pause_checks:
                pg.pause_guards.add((st_acc, pf))
                this_edge_tags.add("pause_check")
            for tf in t_prof.ctx_token_mint_fields:
                pg.token_mints.add(tf)
                this_edge_tags.add("token_mint_check")
            for tf in t_prof.ctx_token_auth_fields:
                pg.token_authorities.add(tf)
                this_edge_tags.add("token_authority_check")
            for pf_acc in t_prof.ctx_program_checked_fields:
                pg.program_ids.add(pf_acc)
                this_edge_tags.add("program_id_check")
            # Also inherit from callee's own propagated guards when forwarding ctx
            callee_pg = by_caller.get(callee_key)
            if callee_pg:
                pg.signers.update(callee_pg.signers)
                pg.owners.update(callee_pg.owners)
                pg.authority_bindings.update(callee_pg.authority_bindings)
                pg.pause_guards.update(callee_pg.pause_guards)
                pg.token_mints.update(callee_pg.token_mints)
                pg.token_authorities.update(callee_pg.token_authorities)
                pg.program_ids.update(callee_pg.program_ids)
                this_edge_tags.update(callee_pg.guard_tags)

        # Positional argument bindings
        for s_idx in t_prof.signer_params:
            if s_idx in arg_refs:
                acc, key_only = arg_refs[s_idx]
                if acc != "__ctx__" and not key_only:
                    pg.signers.add(acc)
                    this_edge_tags.add("signer_check")
        for o_idx in t_prof.owner_params:
            if o_idx in arg_refs:
                acc, key_only = arg_refs[o_idx]
                if acc != "__ctx__" and not key_only:
                    pg.owners.add(acc)
                    this_edge_tags.add("owner_check")
        for st_idx, auth_f, sig_idx in t_prof.authority_bindings:
            if st_idx in arg_refs and sig_idx in arg_refs:
                st_acc, _ = arg_refs[st_idx]
                sig_acc, _ = arg_refs[sig_idx]
                if st_acc != "__ctx__" and sig_acc != "__ctx__":
                    pg.authority_bindings.add((st_acc, auth_f, sig_acc))
                    this_edge_tags.add("authority_check")
        for st_idx, pf in t_prof.pause_checks:
            if st_idx in arg_refs:
                st_acc, _ = arg_refs[st_idx]
                if st_acc != "__ctx__":
                    pg.pause_guards.add((st_acc, pf))
                    this_edge_tags.add("pause_check")
        for tm_idx in t_prof.token_mint_params:
            if tm_idx in arg_refs:
                acc, _ = arg_refs[tm_idx]
                if acc != "__ctx__":
                    pg.token_mints.add(acc)
                    this_edge_tags.add("token_mint_check")
        for ta_idx in t_prof.token_authority_params:
            if ta_idx in arg_refs:
                acc, _ = arg_refs[ta_idx]
                if acc != "__ctx__":
                    pg.token_authorities.add(acc)
                    this_edge_tags.add("token_authority_check")
        for pid_idx in t_prof.program_id_checked_params:
            if pid_idx in arg_refs:
                acc, _ = arg_refs[pid_idx]
                if acc != "__ctx__":
                    pg.program_ids.add(acc)
                    this_edge_tags.add("program_id_check")

        if t_prof.checks_pda:
            pg.pda_checked = True
            this_edge_tags.add("pda_check")
        if t_prof.checked_math:
            pg.checked_math = True
            this_edge_tags.add("checked_math")

        pg.guard_tags.update(this_edge_tags)
        helper_label = f"{cs.callee.file}::{cs.callee.name}"
        if helper_label not in pg.helper_calls:
            pg.helper_calls.append(helper_label)

        ekey = (cs.caller.file, cs.caller.name, cs.callee.file, cs.callee.name)
        edge_guards.setdefault(ekey, set()).update(this_edge_tags)

    # One extra pass for `lib.rs` dispatchers that appeared before their target instruction in iteration order
    for cs in call_sites:
        if cs.caller.file == cs.callee.file or not cs.forwards_ctx:
            continue
        caller_key = (cs.caller.file, cs.caller.name, cs.caller.start_line)
        callee_key = (cs.callee.file, cs.callee.name, cs.callee.start_line)
        callee_pg = by_caller.get(callee_key)
        if not callee_pg:
            continue
        pg = by_caller.setdefault(caller_key, _PropagatedGuards())
        pg.signers.update(callee_pg.signers)
        pg.owners.update(callee_pg.owners)
        pg.authority_bindings.update(callee_pg.authority_bindings)
        pg.pause_guards.update(callee_pg.pause_guards)
        pg.token_mints.update(callee_pg.token_mints)
        pg.token_authorities.update(callee_pg.token_authorities)
        pg.program_ids.update(callee_pg.program_ids)
        pg.guard_tags.update(callee_pg.guard_tags)
        ekey = (cs.caller.file, cs.caller.name, cs.callee.file, cs.callee.name)
        edge_guards.setdefault(ekey, set()).update(callee_pg.guard_tags)

    return by_caller, edge_guards


# ---------------------------------------------------------------------------
# PDA Namespace Indexing
# ---------------------------------------------------------------------------


def _normalize_seed_token(raw_seed: str, consts: Dict[str, str]) -> Tuple[str, str]:
    """Normalize a single PDA seed expression into `(kind, canonical_token)`."""
    s = " ".join(raw_seed.split()).strip()
    # Strip trailing `.as_ref()` / `.as_bytes()` / `.to_bytes()` and leading `&`
    s_core = re.sub(r"^(?:&\s*)+", "", s)
    s_core = re.sub(r"(?:\.(?:as_ref|as_bytes)\s*\(\s*\))+$", "", s_core).strip()

    # Byte string or string literal: b"vault" or "vault"
    m_lit = re.match(r'^b?"([^"]*)"$', s_core)
    if m_lit:
        return "literal", f"lit:{m_lit.group(1)}"

    # Constant identifier (possibly path-qualified): VAULT_SEED or Vault::SEED
    m_const = re.match(r"^(?:[A-Za-z0-9_]+::)*([A-Z][A-Z0-9_]*)$", s_core)
    if m_const:
        cname = m_const.group(1)
        if cname in consts:
            return "literal", f"lit:{consts[cname]}"
        return "const", f"const:{cname}"

    # Pubkey seed: user.key().as_ref(), authority.key.as_ref(), &mint.key().to_bytes(), create_key.as_ref()
    if re.search(r"\.key(?:\s*\(\s*\))?(?:\.(?:as_ref|to_bytes)\s*\(\s*\))?$", s) or re.search(
        r"\b(?:user|owner|authority|admin|payer|mint|pool|vault|escrow|sender|recipient|creator|maker|taker|[a-z0-9_]*_key|[a-z0-9_]*_pubkey)\b[^,]*\.(?:as_ref|to_bytes)\s*\(\s*\)$",
        s,
    ):
        return "pubkey", "pubkey"

    # Fixed-width integer bytes: id.to_le_bytes(), nonce.to_be_bytes()
    if re.search(r"\.to_(?:le|be)_bytes\s*\(\s*\)", s):
        return "int_bytes", "int_bytes"

    # Bump byte slice: &[bump]
    if re.match(r"^\[[^\]]*bump[^\]]*\]$", s_core):
        return "bump", "bump"

    return "dynamic", "dynamic"


def _index_pda_namespaces(
    ir: ProgramIR,
    sources: Dict[str, str],
    masked_files: Dict[str, str],
    active_fns: List[FunctionItem],
    consts: Dict[str, str],
) -> List[Dict[str, Any]]:
    namespaces: List[Dict[str, Any]] = []

    # Map AccountsStruct -> primary instruction name
    struct_to_ix: Dict[str, str] = {}
    for fn in active_fns:
        if fn.context_struct:
            # Prefer instruction in the same file as the AccountsStruct if available
            struct = ir.accounts_structs.get(fn.context_struct)
            if fn.context_struct not in struct_to_ix or (struct and fn.file == struct.file):
                struct_to_ix[fn.context_struct] = fn.name

    # 1. Anchor #[account(seeds = [...], ...)]
    for s in sorted(ir.accounts_structs.values(), key=lambda x: (x.file, x.start_line, x.name)):
        for f in s.fields:
            if not f.has_seeds:
                continue
            seeds_expr = _extract_seeds_block(f.raw_attrs)
            if not seeds_expr:
                continue
            raw_parts = [p.strip() for p in _split_top_level(seeds_expr, ",", include_angles=False) if p.strip()]
            if not raw_parts:
                continue
            norm_items = [_normalize_seed_token(p, consts) for p in raw_parts]
            leading_lits: List[str] = []
            for kind, tok in norm_items:
                if kind == "literal":
                    leading_lits.append(tok[4:])
                elif kind == "const":
                    leading_lits.append(tok)
                else:
                    break
            domain_tag = "/".join(leading_lits)
            sig = "|".join(tok for _, tok in norm_items)

            attr_blob = "\n".join(f.raw_attrs)
            m_prog = re.search(r"\bseeds::program\s*=\s*([^,\]]+)", attr_blob)
            seeds_program = m_prog.group(1).strip() if m_prog else ""

            namespaces.append({
                "file": s.file,
                "line": f.line,
                "source_kind": "anchor_attr",
                "struct": s.name,
                "instruction": struct_to_ix.get(s.name, ""),
                "account_name": f.name,
                "account_type": f.inner_type or "",
                "seeds_raw": raw_parts,
                "domain_tag": domain_tag,
                "seed_signature": sig,
                "has_bump": bool(f.has_bump),
                "seeds_program": seeds_program,
            })

    # 2. Native / runtime find_program_address(&[...], program_id)
    fpa_re = re.compile(r"\b(?:Pubkey::)?(?:try_)?find_program_address\s*\(")
    fns_by_file: Dict[str, List[FunctionItem]] = {}
    for fn in active_fns:
        fns_by_file.setdefault(fn.file, []).append(fn)

    for relpath in sorted(sources.keys()):
        src = sources[relpath]
        masked = masked_files.get(relpath, mask_rust_code(src))
        for m in fpa_re.finditer(masked):
            open_p = m.end() - 1
            close_p = _find_matching_paren(masked, open_p)
            if close_p == -1:
                continue
            line = masked.count("\n", 0, m.start()) + 1
            # Extract original unmasked call arguments so byte string literals are preserved
            raw_call_args = _split_top_level(src[open_p + 1 : close_p], ",", include_angles=False)
            if not raw_call_args:
                continue
            seeds_arg = raw_call_args[0].strip()
            prog_arg = raw_call_args[1].strip() if len(raw_call_args) >= 2 else ""
            # Only treat non-standard external program IDs as distinct seeds_program
            seeds_program = "" if prog_arg in {"", "program_id", "&crate::ID", "ctx.program_id", "&ID", "program_id()"} else prog_arg
            b_open = seeds_arg.find("[")
            if b_open == -1:
                continue
            b_close = _find_matching(seeds_arg, b_open, "[", "]")
            if b_close == -1:
                continue
            seeds_inner = seeds_arg[b_open + 1 : b_close]
            raw_parts = [p.strip() for p in _split_top_level(seeds_inner, ",", include_angles=False) if p.strip()]
            if not raw_parts:
                continue
            norm_items = [_normalize_seed_token(p, consts) for p in raw_parts]
            leading_lits = []
            for kind, tok in norm_items:
                if kind == "literal":
                    leading_lits.append(tok[4:])
                elif kind == "const":
                    leading_lits.append(tok)
                else:
                    break
            domain_tag = "/".join(leading_lits)
            sig = "|".join(tok for _, tok in norm_items)

            # Determine enclosing function and LHS target account name
            enclosing_fn = ""
            for fn in fns_by_file.get(relpath, []):
                if fn.start_line <= line <= fn.end_line:
                    enclosing_fn = fn.name
                    break
            line_start = src.rfind("\n", 0, m.start()) + 1
            lhs_prefix = src[line_start : m.start()]
            acc_name = ""
            m_lhs = re.search(r"\blet\s+(?:\(\s*)?(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)", lhs_prefix)
            if m_lhs:
                acc_name = m_lhs.group(1)

            namespaces.append({
                "file": relpath,
                "line": line,
                "source_kind": "find_program_address",
                "struct": "",
                "instruction": enclosing_fn,
                "account_name": acc_name,
                "account_type": "",
                "seeds_raw": raw_parts,
                "domain_tag": domain_tag,
                "seed_signature": sig,
                "has_bump": True,
                "seeds_program": seeds_program,
            })

    namespaces.sort(key=lambda x: (x["file"], x["line"], x["account_name"], x["struct"]))
    return namespaces


# ---------------------------------------------------------------------------
# Shared State Account Indexing
# ---------------------------------------------------------------------------


def _detect_mutated_fields(
    fn: FunctionItem,
    af: AccountField,
    state: StateStruct,
    rev_aliases: Dict[str, str],
) -> List[str]:
    names = [af.name] + [v for v, f in rev_aliases.items() if f == af.name]
    name_alt = "|".join(re.escape(n) for n in dict.fromkeys(names))
    mutated: List[str] = []
    if re.search(rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.set_inner\s*\(", fn.masked_body):
        return ["*"]
    for sf in state.fields:
        if re.search(
            rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.{re.escape(sf.name)}\s*(?:=(?!=)|\+=|-=|\*=|/=)|"
            rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.{re.escape(sf.name)}\."
            rf"(?:push|pop|insert|remove|clear|extend|copy_from_slice)\s*\(",
            fn.masked_body,
        ):
            mutated.append(sf.name)
    return sorted(set(mutated))


def _index_shared_state_accounts(
    ir: ProgramIR,
    active_fns: List[FunctionItem],
    call_sites: List[_CallSite],
    propagated: Dict[Tuple[str, str, int], _PropagatedGuards],
    profiles: Dict[Tuple[str, str, int], _HelperProfile],
) -> List[Dict[str, Any]]:
    thin_dispatchers = {
        (fn.file, fn.name, fn.start_line)
        for fn in active_fns
        if _is_thin_dispatcher(fn, call_sites)
    }

    entries: List[Dict[str, Any]] = []
    for state in sorted(ir.state_structs.values(), key=lambda s: (s.name, s.file)):
        auth_fields = [
            sf.name for sf in state.fields if sf.name.lower() in AUTH_FIELD_SET and "Pubkey" in sf.raw_type
        ]
        pause_fields = [
            sf.name for sf in state.fields if sf.name.lower() in PAUSE_FIELD_NAMES and "bool" in sf.raw_type
        ]
        closed_fields = [
            sf.name for sf in state.fields if sf.name.lower() in CLOSED_FIELD_NAMES and "bool" in sf.raw_type
        ]

        writers: List[Dict[str, Any]] = []
        readers: List[Dict[str, Any]] = []
        all_access_files: Set[str] = {state.file}

        for fn in active_fns:
            fn_key = (fn.file, fn.name, fn.start_line)
            if fn_key in thin_dispatchers:
                continue
            if not fn.context_struct:
                continue
            struct = ir.accounts_structs.get(fn.context_struct)
            if not struct:
                continue
            matching_afs = [af for af in struct.fields if af.inner_type == state.name]
            if not matching_afs:
                continue

            pg = propagated.get(fn_key, _PropagatedGuards())
            rev_aliases = _reverse_alias_map(fn.masked_body)
            all_access_files.add(fn.file)

            # Determine signers available in this instruction (direct + propagated)
            direct_signers = {f.name for f in struct.fields if f.is_signer}
            runtime_signers = {
                f.name
                for f in struct.fields
                if not f.is_signer and re.search(rf"\b{re.escape(f.name)}\.is_signer\b", fn.masked_body)
            }
            all_signers = direct_signers | runtime_signers | pg.signers

            # Check if any peer account in struct is strictly authority-bound
            any_peer_bound = False
            for peer in struct.fields:
                pst = ir.state_structs.get(peer.inner_type or "")
                if not pst:
                    continue
                p_auths = [sf.name for sf in pst.fields if sf.name.lower() in AUTH_FIELD_SET and "Pubkey" in sf.raw_type]
                if p_auths and is_authority_strictly_bound(struct, peer, p_auths, fn.masked_body):
                    any_peer_bound = True
                    break
                if any(st_a == peer.name and sig_a in all_signers for st_a, _, sig_a in pg.authority_bindings):
                    any_peer_bound = True
                    break

            # Helper calls made by this fn that close accounts
            called_profiles = [
                profiles[(cs.callee.file, cs.callee.name, cs.callee.start_line)]
                for cs in call_sites
                if cs.caller is fn
            ]
            body_closes, body_safe_close = _body_closes_safely(fn.masked_body)
            helper_closes = any(cp.closes_account for cp in called_profiles)
            helper_safe_close = all(cp.safe_close for cp in called_profiles if cp.closes_account) if helper_closes else False

            for af in matching_afs:
                mutated_fields = _detect_mutated_fields(fn, af, state, rev_aliases)
                is_init = bool(af.is_init or af.is_init_if_needed or INIT_HANDLER_RE.search(fn.name))

                # Check soft close (`vault.is_closed = true`)
                names = [af.name] + [v for v, f in rev_aliases.items() if f == af.name]
                name_alt = "|".join(re.escape(n) for n in dict.fromkeys(names))
                sets_closed_flag = any(
                    bool(re.search(rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.{re.escape(cf)}\s*=\s*true\b", fn.masked_body))
                    for cf in closed_fields
                )
                closes_this_field = False
                safe_close_this_field = False
                if af.has_close:
                    closes_this_field = True
                    safe_close_this_field = True
                elif body_closes and (
                    re.search(rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\b[^\n;]*lamports", fn.masked_body)
                    or re.search(rf"\b(?:ctx\.accounts\.)?(?:{name_alt})\.close\s*\(", fn.masked_body)
                    or len([x for x in struct.fields if x.is_mut]) <= 2
                ):
                    closes_this_field = True
                    safe_close_this_field = body_safe_close or sets_closed_flag
                elif helper_closes:
                    closes_this_field = True
                    safe_close_this_field = helper_safe_close or sets_closed_flag
                elif sets_closed_flag:
                    closes_this_field = True
                    safe_close_this_field = False  # Soft close only — consumers MUST check closed flag

                # Guards enforced on this account
                guards: Set[str] = set()
                if all_signers:
                    guards.add("signer")

                has_auth_guard = False
                if auth_fields:
                    if is_authority_strictly_bound(struct, af, auth_fields, fn.masked_body):
                        has_auth_guard = True
                    elif any(
                        st_a == af.name and af_name in auth_fields and sig_a in all_signers
                        for st_a, af_name, sig_a in pg.authority_bindings
                    ):
                        has_auth_guard = True
                    # Also allow PDA derived directly from a signer's key seed
                    elif af.has_seeds and af.has_bump:
                        seeds_expr = _extract_seeds_block(af.raw_attrs)
                        if seeds_expr and any(re.search(rf"\b{re.escape(sn)}\b", seeds_expr) for sn in all_signers):
                            has_auth_guard = True
                if has_auth_guard:
                    guards.add("authority")

                has_pause_guard = False
                for pf in pause_fields:
                    checked_attr = any(
                        re.search(rf"\b{re.escape(pf)}\b", c)
                        for f_item in struct.fields
                        for c in f_item.constraints
                    )
                    checked_body = bool(re.search(rf"\.{re.escape(pf)}\b", fn.masked_body))
                    checked_prop = (af.name, pf) in pg.pause_guards
                    if checked_attr or checked_body or checked_prop:
                        has_pause_guard = True
                        break
                if has_pause_guard:
                    guards.add("pause")

                # Checks closed state?
                checks_closed = bool(
                    re.search(r"\bCLOSED_ACCOUNT_DISCRIMINATOR\b", fn.masked_body)
                    or any(
                        re.search(rf"\b{re.escape(cf)}\b", c)
                        for f_item in struct.fields
                        for c in f_item.constraints
                        for cf in closed_fields
                    )
                    or any(
                        re.search(rf"\.{re.escape(cf)}\b", fn.masked_body)
                        for cf in closed_fields
                    )
                    or bool(re.search(rf"\b(?:ctx\.accounts\.)?(?:{name_alt})(?:\.to_account_info\s*\(\s*\))?\.lamports\s*\(\s*\)\s*(?:>|!=)\s*0", fn.masked_body))
                )
                if checks_closed:
                    guards.add("closed_check")

                if af.is_mut or mutated_fields or closes_this_field or is_init:
                    writers.append({
                        "instruction": fn.name,
                        "file": fn.file,
                        "line": fn.start_line,
                        "struct": struct.name,
                        "account_field": af.name,
                        "is_init": is_init,
                        "is_close": closes_this_field,
                        "safe_close": safe_close_this_field,
                        "sets_closed_flag": sets_closed_flag,
                        "checks_closed": checks_closed,
                        "any_peer_bound": any_peer_bound,
                        "mutated_fields": mutated_fields,
                        "guards": sorted(guards),
                    })
                else:
                    readers.append({
                        "instruction": fn.name,
                        "file": fn.file,
                        "line": fn.start_line,
                        "struct": struct.name,
                        "account_field": af.name,
                        "checks_closed": checks_closed,
                        "guards": sorted(guards),
                    })

        writers.sort(key=lambda w: (w["file"], w["line"], w["instruction"], w["account_field"]))
        readers.sort(key=lambda r: (r["file"], r["line"], r["instruction"], r["account_field"]))
        writer_files = sorted({w["file"] for w in writers})
        entries.append({
            "state": state.name,
            "file": state.file,
            "line": state.start_line,
            "authority_fields": sorted(auth_fields),
            "pause_fields": sorted(pause_fields),
            "closed_fields": sorted(closed_fields),
            "writers": writers,
            "readers": readers,
            "writer_files": writer_files,
            "cross_file_access": len(all_access_files) > 1,
        })

    return entries


# ---------------------------------------------------------------------------
# Public API 1: build_workspace_graph
# ---------------------------------------------------------------------------


def build_workspace_graph(
    ir: ProgramIR,
    sources: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    """Build deterministic cross-file workspace call graph, PDA namespace index, and shared state account index."""
    src_map: Dict[str, str] = dict(sources) if sources is not None else dict(ir.files)
    masked_files: Dict[str, str] = {
        relpath: ir.masked_files.get(relpath) or mask_rust_code(content)
        for relpath, content in sorted(src_map.items())
    }

    file_to_mod: Dict[str, str] = {relpath: _file_to_module_path(relpath) for relpath in sorted(src_map.keys())}
    mod_to_file: Dict[str, str] = {}
    for relpath, mod_path in file_to_mod.items():
        mod_to_file.setdefault(mod_path, relpath)

    modules: List[Dict[str, Any]] = []
    file_aliases: Dict[str, Dict[str, str]] = {}
    for relpath in sorted(src_map.keys()):
        mod_entry, alias_map = _parse_file_modules_and_imports(relpath, masked_files[relpath], mod_to_file)
        modules.append(mod_entry)
        file_aliases[relpath] = alias_map

    test_ranges = _test_line_ranges(masked_files)
    impl_blocks = _index_impl_blocks(masked_files)
    active_fns = [fn for fn in ir.functions if not _is_test_fn(fn, test_ranges)]

    profiles: Dict[Tuple[str, str, int], _HelperProfile] = {}
    for fn in active_fns:
        impl_t = _fn_impl_type(fn, impl_blocks)
        profiles[(fn.file, fn.name, fn.start_line)] = _analyze_helper_profile(fn, impl_t, ir)

    call_sites = _extract_call_sites(ir, active_fns, profiles, file_aliases, file_to_mod)
    propagated, edge_guards = _propagate_guards_along_edges(ir, active_fns, profiles, call_sites)

    # Build helper_functions list (non-instruction functions across all files)
    helper_functions: List[Dict[str, Any]] = []
    for fn in sorted(active_fns, key=lambda f: (f.file, f.start_line, f.name)):
        if fn.is_instruction:
            continue
        prof = profiles[(fn.file, fn.name, fn.start_line)]
        helper_functions.append({
            "file": fn.file,
            "name": fn.name,
            "line": fn.start_line,
            "impl_type": prof.impl_type,
            "params": [{"name": p.name, "type": p.raw_type} for p in prof.params],
            "guards": prof.guard_tags(),
            "checks_pda": prof.checks_pda,
            "invokes_cpi": prof.invokes_cpi,
            "verifies_cpi_program_id": prof.verifies_cpi_program_id,
            "checked_math": prof.checked_math,
        })

    # Build deduplicated, deterministically sorted cross_file_edges
    edge_first_line: Dict[Tuple[str, str, str, str], int] = {}
    for cs in call_sites:
        if cs.caller.file == cs.callee.file:
            continue
        ekey = (cs.caller.file, cs.caller.name, cs.callee.file, cs.callee.name)
        if ekey not in edge_first_line or cs.line < edge_first_line[ekey]:
            edge_first_line[ekey] = cs.line

    cross_file_edges: List[Dict[str, Any]] = []
    helper_checks_propagated = 0
    for ekey in sorted(edge_first_line.keys()):
        c_file, c_fn, t_file, t_fn = ekey
        p_guards = sorted(edge_guards.get(ekey, set()))
        helper_checks_propagated += len(p_guards)
        cross_file_edges.append({
            "caller_file": c_file,
            "caller_fn": c_fn,
            "caller_line": edge_first_line[ekey],
            "callee_file": t_file,
            "callee_fn": t_fn,
            "propagated_guards": p_guards,
        })

    consts = _index_byte_constants(src_map)
    pda_namespaces = _index_pda_namespaces(ir, src_map, masked_files, active_fns, consts)
    shared_state_accounts = _index_shared_state_accounts(ir, active_fns, call_sites, propagated, profiles)

    graph: Dict[str, Any] = {
        "format": WORKSPACE_GRAPH_FORMAT,
        "files_indexed": len(src_map),
        "multi_file": len(src_map) > 1,
        "modules": modules,
        "helper_functions": helper_functions,
        "cross_file_edges": cross_file_edges,
        "shared_state_accounts": shared_state_accounts,
        "pda_namespaces": pda_namespaces,
        "helper_checks_propagated": helper_checks_propagated,
    }
    return graph


# ---------------------------------------------------------------------------
# Internal Re-Analysis Helper (for enrich + cross-file detectors)
# ---------------------------------------------------------------------------


def _compute_internal_graph_state(
    ir: ProgramIR,
    sources: Dict[str, str],
) -> Tuple[
    List[FunctionItem],
    Dict[Tuple[str, str, int], _HelperProfile],
    List[_CallSite],
    Dict[Tuple[str, str, int], _PropagatedGuards],
]:
    masked_files: Dict[str, str] = {
        relpath: ir.masked_files.get(relpath) or mask_rust_code(content)
        for relpath, content in sorted(sources.items())
    }
    file_to_mod = {relpath: _file_to_module_path(relpath) for relpath in sorted(sources.keys())}
    mod_to_file: Dict[str, str] = {}
    for relpath, mod_path in file_to_mod.items():
        mod_to_file.setdefault(mod_path, relpath)

    file_aliases: Dict[str, Dict[str, str]] = {}
    for relpath in sorted(sources.keys()):
        _, alias_map = _parse_file_modules_and_imports(relpath, masked_files[relpath], mod_to_file)
        file_aliases[relpath] = alias_map

    test_ranges = _test_line_ranges(masked_files)
    impl_blocks = _index_impl_blocks(masked_files)
    active_fns = [fn for fn in ir.functions if not _is_test_fn(fn, test_ranges)]
    profiles = {
        (fn.file, fn.name, fn.start_line): _analyze_helper_profile(fn, _fn_impl_type(fn, impl_blocks), ir)
        for fn in active_fns
    }
    call_sites = _extract_call_sites(ir, active_fns, profiles, file_aliases, file_to_mod)
    propagated, _ = _propagate_guards_along_edges(ir, active_fns, profiles, call_sites)
    return active_fns, profiles, call_sites, propagated


# ---------------------------------------------------------------------------
# Public API 2: enrich_ir_with_cross_file_guards
# ---------------------------------------------------------------------------


def enrich_ir_with_cross_file_guards(
    ir: ProgramIR,
    graph: Dict[str, Any],
    sources: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    """Propagate verified cross-file helper guards onto `ir` to suppress false positives without weakening real checks."""
    src_map: Dict[str, str] = dict(sources) if sources is not None else dict(ir.files)
    if len(src_map) <= 1:
        summary = {
            "propagated_count": 0,
            "instructions_enriched": [],
            "guards_by_instruction": {},
        }
        setattr(ir, "cross_file_guards", summary)
        return summary

    active_fns, _profiles, call_sites, propagated = _compute_internal_graph_state(ir, src_map)
    thin_dispatchers = {
        (fn.file, fn.name, fn.start_line)
        for fn in active_fns
        if _is_thin_dispatcher(fn, call_sites)
    }

    # Group real (non-dispatcher) instructions by context_struct
    real_ixs_by_struct: Dict[str, List[FunctionItem]] = {}
    for fn in active_fns:
        if fn.context_struct and (fn.file, fn.name, fn.start_line) not in thin_dispatchers:
            real_ixs_by_struct.setdefault(fn.context_struct, []).append(fn)

    guards_by_instruction: Dict[str, Dict[str, Any]] = {}
    instructions_enriched: List[str] = []
    propagated_count = 0

    for fn in sorted(active_fns, key=lambda f: (f.file, f.start_line, f.name)):
        fn_key = (fn.file, fn.name, fn.start_line)
        pg = propagated.get(fn_key)
        if not pg:
            continue
        if not (
            pg.signers
            or pg.owners
            or pg.authority_bindings
            or pg.pause_guards
            or pg.token_mints
            or pg.token_authorities
            or pg.program_ids
        ):
            continue
        inst_id = f"{fn.file}::{fn.name}"
        guards_by_instruction[inst_id] = {
            "file": fn.file,
            "instruction": fn.name,
            "line": fn.start_line,
            "context_struct": fn.context_struct,
            "signers": sorted(pg.signers),
            "owners": sorted(pg.owners),
            "authority_bindings": [
                {"account": a, "field": f, "signer": s}
                for a, f, s in sorted(pg.authority_bindings)
            ],
            "pause_guards": [
                {"account": a, "field": f} for a, f in sorted(pg.pause_guards)
            ],
            "token_mints": sorted(pg.token_mints),
            "token_authorities": sorted(pg.token_authorities),
            "program_ids": sorted(pg.program_ids),
            "helpers": sorted(pg.helper_calls),
        }
        instructions_enriched.append(inst_id)

    # Safely enrich AccountsStruct fields ONLY when EVERY real instruction using that struct
    # enforces the guard (either directly or via propagated helper checks)
    for struct_name, struct in sorted(ir.accounts_structs.items()):
        linked_real = real_ixs_by_struct.get(struct_name, [])
        if not linked_real:
            continue

        field_by_name = {f.name: f for f in struct.fields}

        # 1. Propagated signer checks
        candidate_signers: Set[str] = set()
        for fn in linked_real:
            pg = propagated.get((fn.file, fn.name, fn.start_line))
            if pg:
                candidate_signers.update(pg.signers)
        for sname in sorted(candidate_signers):
            af = field_by_name.get(sname)
            if not af or af.is_signer:
                continue
            all_enforce = all(
                (
                    sname in propagated.get((fn.file, fn.name, fn.start_line), _PropagatedGuards()).signers
                    or bool(re.search(rf"\b{re.escape(sname)}\.is_signer\b", fn.masked_body))
                )
                for fn in linked_real
            )
            if all_enforce:
                af.is_signer = True
                propagated_count += 1

        # 2. Propagated owner checks
        candidate_owners: Set[str] = set()
        for fn in linked_real:
            pg = propagated.get((fn.file, fn.name, fn.start_line))
            if pg:
                candidate_owners.update(pg.owners)
        for oname in sorted(candidate_owners):
            af = field_by_name.get(oname)
            if not af or af.has_owner:
                continue
            all_enforce = all(
                (
                    oname in propagated.get((fn.file, fn.name, fn.start_line), _PropagatedGuards()).owners
                    or bool(re.search(rf"\b{re.escape(oname)}\.owner\b", fn.masked_body))
                )
                for fn in linked_real
            )
            if all_enforce:
                af.has_owner = True
                propagated_count += 1

        # 3. Propagated authority bindings (ONLY when the bound signer is a verified signer!)
        candidate_bindings: Set[Tuple[str, str, str]] = set()
        for fn in linked_real:
            pg = propagated.get((fn.file, fn.name, fn.start_line))
            if pg:
                candidate_bindings.update(pg.authority_bindings)
        for st_acc, auth_f, sig_acc in sorted(candidate_bindings):
            st_af = field_by_name.get(st_acc)
            sig_af = field_by_name.get(sig_acc)
            if not st_af or not sig_af:
                continue
            # Require sig_af to actually be a verified signer (declared or propagated above)
            if not sig_af.is_signer:
                all_runtime_sig = all(
                    bool(re.search(rf"\b{re.escape(sig_acc)}\.is_signer\b", fn.masked_body))
                    for fn in linked_real
                )
                if not all_runtime_sig:
                    continue
            all_enforce = all(
                (
                    (st_acc, auth_f, sig_acc)
                    in propagated.get((fn.file, fn.name, fn.start_line), _PropagatedGuards()).authority_bindings
                    or is_authority_strictly_bound(struct, st_af, [auth_f], fn.masked_body)
                )
                for fn in linked_real
            )
            if all_enforce:
                c_str = f"{st_acc}.{auth_f} == {sig_acc}.key()"
                if c_str not in st_af.constraints:
                    st_af.constraints.append(c_str)
                    propagated_count += 1

        # 4. Propagated pause guards (also covers `lib.rs` dispatchers for SOL-025!)
        candidate_pauses: Set[Tuple[str, str]] = set()
        for fn in linked_real:
            pg = propagated.get((fn.file, fn.name, fn.start_line))
            if pg:
                candidate_pauses.update(pg.pause_guards)
            # Also if the real handler in `instructions/*.rs` directly checks `.paused` and there is a `lib.rs`
            # dispatcher sharing this `AccountsStruct`, propagate so SOL-025 doesn't FP on the dispatcher
            for af_item in struct.fields:
                st_obj = ir.state_structs.get(af_item.inner_type or "")
                if not st_obj:
                    continue
                for sf in st_obj.fields:
                    if sf.name.lower() in PAUSE_FIELD_NAMES and "bool" in sf.raw_type:
                        if re.search(rf"\.{re.escape(sf.name)}\b", fn.masked_body):
                            has_dispatcher = any(
                                d.context_struct == struct_name and (d.file, d.name, d.start_line) in thin_dispatchers
                                for d in active_fns
                            )
                            if has_dispatcher:
                                candidate_pauses.add((af_item.name, sf.name))
        for st_acc, pf in sorted(candidate_pauses):
            st_af = field_by_name.get(st_acc)
            if not st_af:
                continue
            all_enforce = all(
                (
                    (st_acc, pf) in propagated.get((fn.file, fn.name, fn.start_line), _PropagatedGuards()).pause_guards
                    or bool(re.search(rf"\.{re.escape(pf)}\b", fn.masked_body))
                    or any(re.search(rf"\b{re.escape(pf)}\b", c) for c in st_af.constraints)
                )
                for fn in linked_real
            )
            if all_enforce:
                c_str = f"!{st_acc}.{pf}"
                if c_str not in st_af.constraints:
                    st_af.constraints.append(c_str)
                    propagated_count += 1

        # 5. Propagated token mint & token authority checks
        candidate_tm: Set[str] = set()
        candidate_ta: Set[str] = set()
        for fn in linked_real:
            pg = propagated.get((fn.file, fn.name, fn.start_line))
            if pg:
                candidate_tm.update(pg.token_mints)
                candidate_ta.update(pg.token_authorities)
        for tname in sorted(candidate_tm):
            af = field_by_name.get(tname)
            if not af:
                continue
            all_enforce = all(
                tname in propagated.get((fn.file, fn.name, fn.start_line), _PropagatedGuards()).token_mints
                or bool(re.search(rf"\b{re.escape(tname)}\.mint\b", fn.masked_body))
                for fn in linked_real
            )
            if all_enforce:
                c_str = f"{tname}.mint == expected_mint"
                if c_str not in af.constraints:
                    af.constraints.append(c_str)
                    propagated_count += 1
        for tname in sorted(candidate_ta):
            af = field_by_name.get(tname)
            if not af:
                continue
            all_enforce = all(
                tname in propagated.get((fn.file, fn.name, fn.start_line), _PropagatedGuards()).token_authorities
                or bool(re.search(rf"\b{re.escape(tname)}\.(?:owner|authority)\b", fn.masked_body))
                for fn in linked_real
            )
            if all_enforce:
                c_str = f"{tname}.owner == expected_authority"
                if c_str not in af.constraints:
                    af.constraints.append(c_str)
                    propagated_count += 1

        # 6. Propagated CPI program ID checks
        candidate_pids: Set[str] = set()
        for fn in linked_real:
            pg = propagated.get((fn.file, fn.name, fn.start_line))
            if pg:
                candidate_pids.update(pg.program_ids)
        for pname in sorted(candidate_pids):
            af = field_by_name.get(pname)
            if not af:
                continue
            all_enforce = all(
                pname in propagated.get((fn.file, fn.name, fn.start_line), _PropagatedGuards()).program_ids
                for fn in linked_real
            )
            if all_enforce:
                c_str = f"{pname}.key() == expected_program_id"
                if c_str not in af.constraints:
                    af.constraints.append(c_str)
                    propagated_count += 1

    # Update graph metric deterministically (never shrinking existing edge guard count)
    graph["helper_checks_propagated"] = max(
        int(graph.get("helper_checks_propagated", 0)),
        propagated_count,
    )

    summary = {
        "propagated_count": propagated_count,
        "instructions_enriched": sorted(set(instructions_enriched)),
        "guards_by_instruction": guards_by_instruction,
    }
    setattr(ir, "cross_file_guards", summary)
    return summary


def suppress_helper_guarded_findings(
    findings: List[AuditFinding],
    ir: ProgramIR,
    graph: Dict[str, Any],
) -> List[AuditFinding]:
    """Suppress native SOL-026/SOL-027 (and shared-struct SOL-001/SOL-003/SOL-016/SOL-025) FPs proven guarded by cross-file helpers."""
    meta = getattr(ir, "cross_file_guards", None)
    if not isinstance(meta, dict):
        return findings
    guards_by_ix: Dict[str, Dict[str, Any]] = meta.get("guards_by_instruction", {})
    if not guards_by_ix:
        return findings

    filtered: List[AuditFinding] = []
    for f in findings:
        if f.rule_id not in {"SOL-026", "SOL-027", "SOL-001", "SOL-003", "SOL-016", "SOL-025"}:
            filtered.append(f)
            continue
        if not f.evidence:
            filtered.append(f)
            continue
        ev0 = f.evidence[0]
        # Match finding to its instruction's propagated guard entry
        matched_entry: Optional[Dict[str, Any]] = None
        for entry in guards_by_ix.values():
            if entry.get("file") == ev0.file and f"`{entry.get('instruction')}`" in f.title:
                matched_entry = entry
                break
        if matched_entry is None:
            filtered.append(f)
            continue

        suppressed = False
        if f.rule_id == "SOL-026":
            # Native missing signer check on `<acc>`
            for sig in matched_entry.get("signers", []):
                if f"`{sig}`" in f.title:
                    suppressed = True
                    break
        elif f.rule_id == "SOL-027":
            # Native missing owner check on `<acc>`
            for own in matched_entry.get("owners", []):
                if f"`{own}`" in f.title:
                    suppressed = True
                    break
        elif f.rule_id == "SOL-025":
            for pg_item in matched_entry.get("pause_guards", []):
                if f".{pg_item['field']}`" in f.title:
                    suppressed = True
                    break
        if not suppressed:
            filtered.append(f)
    return filtered


# ---------------------------------------------------------------------------
# Cross-File Detectors (SOL-042 .. SOL-045)
# ---------------------------------------------------------------------------


def _display_fn(file_path: str, fn_name: str) -> str:
    """Format a readable instruction/function label, disambiguating generic names like `handler` with module stem."""
    if not fn_name:
        return file_path
    if fn_name in {"handler", "process", "execute", "run", "entry", "handle"}:
        stem = PurePosixPath(file_path).stem
        if stem and stem not in {"lib", "mod", "main"}:
            return f"{stem}::{fn_name}"
    return fn_name


def _normalize_pda_noun(name: str) -> str:
    n = name.lower().strip()
    for pfx in ("expected_", "derived_", "user_", "program_", "account_", "new_", "init_"):
        if n.startswith(pfx) and len(n) > len(pfx):
            n = n[len(pfx) :]
    for sfx in ("_pda", "_key", "_pubkey", "_address", "_addr", "_account", "_info", "_state"):
        if n.endswith(sfx) and len(n) > len(sfx):
            n = n[: -len(sfx)]
    return n


def _pda_signatures_can_collide(sig1: str, sig2: str, d1: str, d2: str) -> Tuple[bool, str]:
    """Return `(collides, reason)` comparing full positional PDA seed signatures."""
    if not sig1 or not sig2:
        return False, ""

    toks1 = sig1.split("|")
    toks2 = sig2.split("|")

    # Compare fixed-width tokens from index 0 up to the first variable-length `dynamic` token.
    # Two different static literal/const separators at the same fixed offset prove disjointness.
    for t1, t2 in zip(toks1, toks2):
        if t1 == "dynamic" or t2 == "dynamic":
            break
        is_static_1 = t1.startswith("lit:") or t1.startswith("const:")
        is_static_2 = t2.startswith("lit:") or t2.startswith("const:")
        if is_static_1 and is_static_2 and t1 != t2:
            return False, ""
        # Fixed-width type mismatch at an aligned offset before any dynamic token
        if is_static_1 != is_static_2:
            # e.g., `lit:multisig|lit:multisig|...` vs `lit:multisig|pubkey|...`
            return False, ""

    has_dyn = ("dynamic" in toks1) or ("dynamic" in toks2)
    has_any_static_1 = any(t.startswith("lit:") or t.startswith("const:") for t in toks1)
    has_any_static_2 = any(t.startswith("lit:") or t.startswith("const:") for t in toks2)

    if sig1 == sig2:
        if not d1 and not has_any_static_1:
            return True, "identical seed layout with no static domain separator tag"
        return True, f"identical seed layout sharing domain prefix `b\"{d1}\"`" if d1 else "identical seed layout sharing static separators"

    if not has_dyn:
        # All tokens are fixed-width; distinct lengths with static domain tags cannot collide
        if not has_any_static_1 and not has_any_static_2:
            shorter, longer = (toks1, toks2) if len(toks1) <= len(toks2) else (toks2, toks1)
            if longer[: len(shorter)] == shorter:
                return True, "overlapping untagged seed prefixes without distinct domain discriminators"
        return False, ""

    # At least one signature contains a variable-length `dynamic` seed and no static mismatch preceded it
    if not d1 and not d2:
        shorter, longer = (toks1, toks2) if len(toks1) <= len(toks2) else (toks2, toks1)
        if longer[: len(shorter)] == shorter:
            return True, "overlapping untagged dynamic seed prefixes without distinct domain discriminators"
    if d1 and d1 == d2:
        # Only collide if the variable-length `dynamic` token appears at or before the first differing index
        first_diff = min(len(toks1), len(toks2))
        for idx, (a, b) in enumerate(zip(toks1, toks2)):
            if a != b:
                first_diff = idx
                break
        dyn_before_diff = any(t == "dynamic" for t in toks1[: first_diff + 1]) or any(
            t == "dynamic" for t in toks2[: first_diff + 1]
        )
        if dyn_before_diff:
            return True, f"shared domain tag `b\"{d1}\"` with ambiguous variable-length dynamic seeds"

    return False, ""


def _extract_monotonic_counter_key(seeds_raw: Sequence[str]) -> Optional[str]:
    """If the trailing integer seed increments a shared parent counter (`x.y.checked_add(1)` / `+ 1`), return `x.y`."""
    if not seeds_raw:
        return None
    last = " ".join(seeds_raw[-1].split())
    m = re.search(
        r"\b([A-Za-z_][A-Za-z0-9_]*\.[A-Za-z_][A-Za-z0-9_]*)\s*(?:\.(?:checked_add|saturating_add)\s*\(\s*1\s*\)|\+\s*1\b)",
        last,
    )
    return m.group(1) if m else None


def _check_sol042_cross_file_pda_collision(
    ir: ProgramIR,
    graph: Dict[str, Any],
    sources: Dict[str, str],
) -> List[AuditFinding]:
    """SOL-042 (HIGH): Cross-File PDA Seed Namespace Collision."""
    findings: List[AuditFinding] = []
    pdas: List[Dict[str, Any]] = list(graph.get("pda_namespaces", []))
    if len(pdas) < 2:
        return findings

    # Index monotonic counter-indexed Anchor account types (e.g. polymorphic transaction slots)
    counter_by_type_sig: Dict[Tuple[str, str], Set[str]] = {}
    for p in pdas:
        t = p.get("account_type", "")
        sig = p.get("seed_signature", "")
        if p.get("source_kind") == "anchor_attr" and t and sig:
            ck = _extract_monotonic_counter_key(p.get("seeds_raw", []))
            if ck:
                counter_by_type_sig.setdefault((t, sig), set()).add(ck)

    reported_pairs: Set[Tuple[str, int, str, int]] = set()
    reported_type_sigs: Set[Tuple[str, str, str]] = set()
    for i in range(len(pdas)):
        p1 = pdas[i]
        for j in range(i + 1, len(pdas)):
            p2 = pdas[j]
            # Must span distinct files
            if p1["file"] == p2["file"]:
                continue
            # Different PDA derivation programs cannot collide
            if p1.get("seeds_program", "") != p2.get("seeds_program", ""):
                continue

            t1 = p1.get("account_type", "")
            t2 = p2.get("account_type", "")
            # Same typed account derived across multiple instructions (e.g. init + withdraw) is normal and safe!
            if t1 and t2 and t1 == t2:
                continue

            # If both lack account_type (native find_program_address), require distinct account nouns
            if not t1 and not t2:
                n1 = _normalize_pda_noun(p1.get("account_name", ""))
                n2 = _normalize_pda_noun(p2.get("account_name", ""))
                if not n1 or not n2 or n1 == n2 or n1.replace("_", "") == n2.replace("_", ""):
                    continue
                if n1 in GENERIC_PDA_NAMES or n2 in GENERIC_PDA_NAMES:
                    continue
            # If only one has account_type, ensure they aren't obviously the same account (normalize underscores!)
            elif bool(t1) != bool(t2):
                known_t = (t1 or t2).lower().replace("_", "")
                other_n = _normalize_pda_noun(p2.get("account_name", "") if t1 else p1.get("account_name", "")).replace("_", "")
                if other_n and (other_n == known_t or other_n in known_t or known_t in other_n):
                    continue

            d1 = p1.get("domain_tag", "")
            d2 = p2.get("domain_tag", "")
            sig1 = p1.get("seed_signature", "")
            sig2 = p2.get("seed_signature", "")

            # Distinct non-empty domain tags cleanly isolate PDA namespaces
            if d1 and d2 and d1 != d2:
                continue

            collides, reason = _pda_signatures_can_collide(sig1, sig2, d1, d2)
            if not collides:
                continue

            # Skip polymorphic Anchor accounts sharing a monotonic parent sequence counter
            # (e.g. `multisig.transaction_index.checked_add(1)`) — each slot holds one discriminated type.
            if t1 and t2 and sig1 == sig2:
                c1 = counter_by_type_sig.get((t1, sig1), set())
                c2 = counter_by_type_sig.get((t2, sig2), set())
                if c1 and c2 and (c1 & c2):
                    continue

            # Deduplicate by canonical account pair + seed signature to avoid O(N^2) noise across files
            id1 = t1 or _normalize_pda_noun(p1.get("account_name", ""))
            id2 = t2 or _normalize_pda_noun(p2.get("account_name", ""))
            pair_sig_key = (min(id1, id2), max(id1, id2), min(sig1, sig2))
            if pair_sig_key in reported_type_sigs:
                continue

            pair_key = (p1["file"], int(p1["line"]), p2["file"], int(p2["line"]))
            if pair_key in reported_pairs:
                continue
            reported_pairs.add(pair_key)
            reported_type_sigs.add(pair_sig_key)

            ix1 = _display_fn(p1["file"], p1.get("instruction", "")) if p1.get("instruction") else (p1.get("struct") or p1["file"])
            ix2 = _display_fn(p2["file"], p2.get("instruction", "")) if p2.get("instruction") else (p2.get("struct") or p2["file"])
            label1 = f"{t1 or p1.get('account_name') or 'PDA'} ({ix1})"
            label2 = f"{t2 or p2.get('account_name') or 'PDA'} ({ix2})"
            seeds1_disp = ", ".join(p1.get("seeds_raw", []))
            seeds2_disp = ", ".join(p2.get("seeds_raw", []))
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-042",
                    title=f"Cross-file PDA seed namespace collision between `{label1}` and `{label2}`",
                    severity="high",
                    category="Cross-File PDA Namespace Collision",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Distinct PDA accounts in `{p1['file']}:{p1['line']}` (`[{seeds1_disp}]`) and "
                        f"`{p2['file']}:{p2['line']}` (`[{seeds2_disp}]`) share {reason}."
                    ),
                    root_cause=(
                        "Program-Derived Addresses are hashed solely from the concatenated seed bytes and program ID. "
                        "When two distinct account types across separate instruction files derive PDAs with identical or "
                        "untagged seed prefixes, they map to the same on-chain address."
                    ),
                    attack_scenario=(
                        "An attacker front-runs initialization of one account type to squat on the shared PDA address "
                        "(permanently DoS-ing the second instruction) or exploits overlapping account layouts to substitute "
                        "one account type where another is expected."
                    ),
                    recommendation=(
                        "Prefix every PDA derivation with a unique, static per-account domain separator tag "
                        "(e.g., `b\"vault_v1\"` vs `b\"escrow_v1\"`) defined centrally in `state` or `constants`."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Enforce disjoint static domain tags across all PDA derivations in Rust.",
                    evidence=[
                        EvidenceRef(p1["file"], int(p1["line"]), _snippet(sources, p1["file"], int(p1["line"]))),
                        EvidenceRef(p2["file"], int(p2["line"]), _snippet(sources, p2["file"], int(p2["line"]))),
                    ],
                )
            )
    return findings


def _check_sol043_cross_file_write_asymmetry(
    ir: ProgramIR,
    graph: Dict[str, Any],
    sources: Dict[str, str],
) -> List[AuditFinding]:
    """SOL-043 (CRITICAL/HIGH): Cross-Instruction Unprotected State Mutation (Write-Path Asymmetry)."""
    findings: List[AuditFinding] = []
    for st_entry in graph.get("shared_state_accounts", []):
        state_name = st_entry["state"]
        state_obj = ir.state_structs.get(state_name)
        writers = [w for w in st_entry.get("writers", []) if not w.get("is_init")]
        if len(writers) < 2:
            continue

        auth_fields = st_entry.get("authority_fields", [])
        pause_fields = st_entry.get("pause_fields", [])

        is_shared_pool_state = bool(
            any(tok in state_name.lower() for tok in SHARED_POOL_NAME_HINTS)
            and state_obj
            and any(sf.name.lower() in SHARED_POOL_FIELD_HINTS for sf in state_obj.fields)
        )

        # 1. Authority / Signer write-path asymmetry across distinct files
        if auth_fields:
            auth_guarded = [
                w for w in writers if "authority" in w["guards"] and "signer" in w["guards"]
            ]
            auth_unguarded = [
                w for w in writers if not ("authority" in w["guards"] and "signer" in w["guards"])
            ]
            for w_bad in auth_unguarded:
                # Find a guarded writer in a DIFFERENT file
                ref_good = next((g for g in auth_guarded if g["file"] != w_bad["file"]), None)
                if ref_good is None:
                    continue

                # Skip legitimate shared-pool user actions when another account in struct is strictly authority-bound
                # and no privileged fields are mutated
                mutated = set(w_bad.get("mutated_fields", []))
                mutates_priv = bool(
                    mutated & (AUTH_FIELD_SET | PAUSE_FIELD_NAMES | {"fee", "fee_bps", "protocol_fee"})
                )
                if (
                    is_shared_pool_state
                    and "signer" in w_bad["guards"]
                    and w_bad.get("any_peer_bound")
                    and not mutates_priv
                ):
                    continue

                missing_parts = []
                if "signer" not in w_bad["guards"]:
                    missing_parts.append("signer")
                if "authority" not in w_bad["guards"]:
                    missing_parts.append("authority")
                if pause_fields and "pause" in ref_good["guards"] and "pause" not in w_bad["guards"]:
                    missing_parts.append("pause")
                missing_desc = "/".join(missing_parts) or "authority"
                fields_desc = (
                    f" (`{', '.join(w_bad['mutated_fields'])}`)" if w_bad.get("mutated_fields") else ""
                )

                bad_label = _display_fn(w_bad["file"], w_bad["instruction"])
                good_label = _display_fn(ref_good["file"], ref_good["instruction"])
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-043",
                        title=(
                            f"Cross-file write-path asymmetry: `{bad_label}` mutates `{state_name}` "
                            f"without {missing_desc} guard enforced in `{good_label}`"
                        ),
                        severity="critical",
                        category="Cross-File Access Control / Write-Path Asymmetry",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Instruction `{ref_good['instruction']}` (`{ref_good['file']}:{ref_good['line']}`) enforces "
                            f"authority/signer protection before mutating `{state_name}`, whereas `{w_bad['instruction']}` "
                            f"(`{w_bad['file']}:{w_bad['line']}`) mutates `{state_name}`{fields_desc} without {missing_desc} verification."
                        ),
                        root_cause=(
                            f"Shared state struct `{state_name}` is written from multiple instruction files, but authorization "
                            f"and/or emergency pause invariants are enforced inconsistently across write paths."
                        ),
                        attack_scenario=(
                            f"An unprivileged attacker bypasses the guarded `{ref_good['instruction']}` path and directly "
                            f"invokes `{w_bad['instruction']}` to drain or corrupt `{state_name}` state without authority."
                        ),
                        recommendation=(
                            f"Enforce the same signer + authority binding (`has_one = {auth_fields[0]}` or shared access helper) "
                            f"and pause checks in `{w_bad['instruction']}` (`{w_bad['file']}`)."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale=(
                            "High-ROI Lean 4 target: prove that every state-mutating transition on "
                            f"`{state_name}` requires `caller = state.{auth_fields[0]}` and preserves state invariants."
                        ),
                        evidence=[
                            EvidenceRef(w_bad["file"], int(w_bad["line"]), _snippet(sources, w_bad["file"], int(w_bad["line"]))),
                            EvidenceRef(ref_good["file"], int(ref_good["line"]), _snippet(sources, ref_good["file"], int(ref_good["line"]))),
                        ],
                    )
                )

        # 2. Pause-only write-path asymmetry across distinct files (for writers that already had authority)
        if pause_fields:
            pause_guarded = [w for w in writers if "pause" in w["guards"]]
            already_flagged = {
                (f.evidence[0].file, f.evidence[0].line)
                for f in findings
                if f.rule_id == "SOL-043" and f.evidence
            }
            for w_bad in writers:
                if "pause" in w_bad["guards"]:
                    continue
                if (w_bad["file"], int(w_bad["line"])) in already_flagged:
                    continue
                # Skip dedicated pause/unpause setters
                if PAUSE_SETTER_RE.search(w_bad["instruction"]):
                    continue
                if set(w_bad.get("mutated_fields", [])) & set(pause_fields):
                    continue
                ref_good = next((g for g in pause_guarded if g["file"] != w_bad["file"]), None)
                if ref_good is None:
                    continue
                pf_name = pause_fields[0]
                bad_label = _display_fn(w_bad["file"], w_bad["instruction"])
                good_label = _display_fn(ref_good["file"], ref_good["instruction"])
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-043",
                        title=(
                            f"Cross-file pause-guard asymmetry: `{bad_label}` mutates `{state_name}` "
                            f"without `{pf_name}` check enforced in `{good_label}`"
                        ),
                        severity="high",
                        category="Cross-File State Machine / Write-Path Asymmetry",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{ref_good['instruction']}` (`{ref_good['file']}:{ref_good['line']}`) enforces "
                            f"`!{state_name}.{pf_name}`, while `{w_bad['instruction']}` (`{w_bad['file']}:{w_bad['line']}`) "
                            f"mutates `{state_name}` without checking `{pf_name}`."
                        ),
                        root_cause=(
                            f"Emergency pause flag `{state_name}.{pf_name}` is enforced in one instruction module "
                            f"but omitted in another file's write path."
                        ),
                        attack_scenario=(
                            f"While the protocol is paused (`{pf_name} == true`), an attacker invokes "
                            f"`{w_bad['instruction']}` in `{w_bad['file']}` to continue mutating `{state_name}`."
                        ),
                        recommendation=(
                            f"Check `require!(!{w_bad['account_field']}.{pf_name}, ErrorCode::Paused)` (or call the shared "
                            f"guard helper) in `{w_bad['instruction']}`."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale=(
                            f"Prove in Lean 4 that `{state_name}.{pf_name} = true` blocks all non-admin state mutations "
                            f"across every instruction."
                        ),
                        evidence=[
                            EvidenceRef(w_bad["file"], int(w_bad["line"]), _snippet(sources, w_bad["file"], int(w_bad["line"]))),
                            EvidenceRef(ref_good["file"], int(ref_good["line"]), _snippet(sources, ref_good["file"], int(ref_good["line"]))),
                        ],
                    )
                )
    return findings


def _caller_validates_program_account(
    caller: FunctionItem,
    acc_name: str,
    ir: ProgramIR,
    pg: _PropagatedGuards,
) -> bool:
    """Return True iff `acc_name` is validated as a trusted program ID in `caller` (type, attr, body, or helper)."""
    if acc_name in pg.program_ids:
        return True
    struct = ir.accounts_structs.get(caller.context_struct or "")
    if struct:
        af = next((f for f in struct.fields if f.name == acc_name), None)
        if af is not None:
            if af.wrapper_type in {"Program", "Interface"} or af.has_address:
                return True
            if any(
                re.search(r"(?<![!<>=])==(?!=)|check_id", c) and re.search(rf"\b{re.escape(acc_name)}\b", c)
                for c in af.constraints
            ):
                return True

    rev = _reverse_alias_map(caller.masked_body)
    names = [acc_name] + [v for v, f in rev.items() if f == acc_name]
    alt = "|".join(re.escape(n) for n in dict.fromkeys(names))
    body = caller.masked_body
    if re.search(
        rf"\b(?:{alt})\.key(?:\s*\(\s*\))?\s*(?:==|!=)|"
        rf"(?:==|!=)\s*&?\*?\s*(?:ctx\.accounts\.)?(?:{alt})\.key(?:\s*\(\s*\))?\b|"
        rf"check_id\s*\(\s*&?\*?\s*(?:ctx\.accounts\.)?(?:{alt})(?:\.key(?:\s*\(\s*\))?)?\s*\)",
        body,
    ):
        return True
    for args in _extract_macro_calls(body, "require_keys_eq") + _extract_macro_calls(body, "require_eq"):
        if len(args) >= 2 and any(re.search(rf"\b(?:{alt})\b", a) for a in args[:2]):
            return True
    return False


def _check_sol044_unchecked_cross_file_cpi_helper(
    ir: ProgramIR,
    sources: Dict[str, str],
    active_fns: List[FunctionItem],
    profiles: Dict[Tuple[str, str, int], _HelperProfile],
    call_sites: List[_CallSite],
    propagated: Dict[Tuple[str, str, int], _PropagatedGuards],
) -> List[AuditFinding]:
    """SOL-044 (CRITICAL): Unchecked Cross-File CPI Helper Forwarding."""
    findings: List[AuditFinding] = []
    thin_dispatchers = {
        (fn.file, fn.name, fn.start_line)
        for fn in active_fns
        if _is_thin_dispatcher(fn, call_sites)
    }

    reported: Set[Tuple[str, int, str, int]] = set()
    for cs in call_sites:
        if cs.caller.file == cs.callee.file:
            continue
        caller_key = (cs.caller.file, cs.caller.name, cs.caller.start_line)
        if caller_key in thin_dispatchers:
            continue
        callee_key = (cs.callee.file, cs.callee.name, cs.callee.start_line)
        t_prof = profiles[callee_key]
        if not (t_prof.invokes_cpi and t_prof.unverified_cpi_program_params):
            continue

        struct = ir.accounts_structs.get(cs.caller.context_struct or "")
        known_accounts: Set[str] = set()
        if struct:
            known_accounts.update(f.name for f in struct.fields)
        known_accounts.update(_unpacked_native_accounts(cs.caller.masked_body))
        rev_aliases = _reverse_alias_map(cs.caller.masked_body)
        caller_pg = propagated.get(caller_key, _PropagatedGuards())

        for param_idx, param_name in t_prof.unverified_cpi_program_params:
            if param_idx >= len(cs.args):
                continue
            acc_ref, _ = _extract_caller_account_ref(cs.args[param_idx], known_accounts, rev_aliases)
            if not acc_ref or acc_ref == "__ctx__":
                continue
            if _caller_validates_program_account(cs.caller, acc_ref, ir, caller_pg):
                continue

            cpi_line = t_prof.cpi_line or cs.callee.start_line
            rkey = (cs.caller.file, cs.line, cs.callee.file, cpi_line)
            if rkey in reported:
                continue
            reported.add(rkey)

            caller_label = _display_fn(cs.caller.file, cs.caller.name)
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="SOL-044",
                    title=(
                        f"Unchecked cross-file CPI forwarding of `{acc_ref}` from `{caller_label}` "
                        f"to `{cs.callee.name}`"
                    ),
                    severity="critical",
                    category="Cross-File CPI / Arbitrary Program Invocation",
                    confidence="high",
                    source="static_analyzer",
                    summary=(
                        f"Instruction `{cs.caller.name}` (`{cs.caller.file}:{cs.line}`) forwards unvalidated program "
                        f"account `{acc_ref}` into helper `{cs.callee.name}` (`{cs.callee.file}:{cpi_line}`), which "
                        f"executes `{t_prof.cpi_kind}` without verifying `{param_name}`'s program ID."
                    ),
                    root_cause=(
                        "Neither the calling instruction (via `Program<'info, T>`, `Interface<'info, T>`, or "
                        "`#[account(address = ...)]`) nor the cross-file CPI helper verifies the target program ID "
                        "before invoking CPI."
                    ),
                    attack_scenario=(
                        f"An attacker supplies a malicious program in `{acc_ref}` when calling `{cs.caller.name}`. "
                        f"`{cs.callee.name}` invokes the attacker's program (potentially forwarding PDA signer authority "
                        f"under `invoke_signed`), allowing fake transfer success or vault takeover."
                    ),
                    recommendation=(
                        f"Type `{acc_ref}` as `Program<'info, Token>` (or `Interface<'info, TokenInterface>` / "
                        f"`#[account(address = expected_program::ID)]`) in `{cs.caller.file}` AND enforce "
                        f"`require_keys_eq!({param_name}.key(), expected_program::ID)` inside `{cs.callee.name}`."
                    ),
                    fv_recommendation="patch_only",
                    fv_rationale="Pin the CPI target program ID at both the Anchor account boundary and inside the CPI helper.",
                    evidence=[
                        EvidenceRef(cs.caller.file, cs.line, _snippet(sources, cs.caller.file, cs.line)),
                        EvidenceRef(cs.callee.file, cpi_line, _snippet(sources, cs.callee.file, cpi_line)),
                    ],
                )
            )
    return findings


def _check_sol045_cross_file_closure_revival(
    ir: ProgramIR,
    graph: Dict[str, Any],
    sources: Dict[str, str],
    active_fns: List[FunctionItem],
    call_sites: List[_CallSite],
) -> List[AuditFinding]:
    """SOL-045 (HIGH): Cross-File Account Closure / Revival Asymmetry."""
    findings: List[AuditFinding] = []
    reported: Set[Tuple[str, int, str, int]] = set()

    # 1. Typed StateStruct cross-file closure/revival check
    for st_entry in graph.get("shared_state_accounts", []):
        state_name = st_entry["state"]
        writers = st_entry.get("writers", [])
        readers = st_entry.get("readers", [])

        unsafe_closers = [w for w in writers if w.get("is_close") and not w.get("safe_close")]
        if not unsafe_closers:
            continue

        # Consumers in a DIFFERENT file that read/mutate/re-init this state without closed-account checks
        consumers = [
            item
            for item in (writers + readers)
            if not item.get("is_close")
            and not item.get("checks_closed")
        ]

        for closer in unsafe_closers:
            for consumer in consumers:
                if closer["file"] == consumer["file"]:
                    continue
                # Skip pure `#[account(init)]` (Anchor `init` rejects already-allocated accounts);
                # DO flag `init_if_needed`, readers, and non-init mutators!
                if consumer.get("is_init"):
                    struct = ir.accounts_structs.get(consumer.get("struct", ""))
                    af = (
                        next((f for f in struct.fields if f.name == consumer["account_field"]), None)
                        if struct
                        else None
                    )
                    if af and af.is_init and not af.is_init_if_needed:
                        continue

                rkey = (closer["file"], int(closer["line"]), consumer["file"], int(consumer["line"]))
                if rkey in reported:
                    continue
                reported.add(rkey)

                if closer.get("sets_closed_flag"):
                    close_desc = f"marks `{state_name}` closed via a flag"
                    fix_desc = (
                        f"Use Anchor `#[account(mut, close = destination)]` in `{closer['instruction']}` and "
                        f"enforce closed-flag checks in `{consumer['instruction']}`."
                    )
                else:
                    close_desc = (
                        f"drains `{state_name}` lamports without zeroing account data / writing "
                        f"`CLOSED_ACCOUNT_DISCRIMINATOR` or using Anchor `close`"
                    )
                    fix_desc = (
                        f"Replace manual lamport draining in `{closer['instruction']}` with Anchor's "
                        f"`#[account(mut, close = destination)]` (or zero data, write `CLOSED_ACCOUNT_DISCRIMINATOR`, "
                        f"and reassign owner to System Program), and reject closed accounts in `{consumer['instruction']}`."
                    )

                closer_label = _display_fn(closer["file"], closer["instruction"])
                consumer_label = _display_fn(consumer["file"], consumer["instruction"])
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-045",
                        title=(
                            f"Cross-file account closure/revival asymmetry on `{state_name}` between "
                            f"`{closer_label}` and `{consumer_label}`"
                        ),
                        severity="high",
                        category="Cross-File Account Lifecycle / Revival Asymmetry",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{closer['instruction']}` (`{closer['file']}:{closer['line']}`) {close_desc}, while "
                            f"`{consumer['instruction']}` (`{consumer['file']}:{consumer['line']}`) reads or reuses "
                            f"`{state_name}` without closed-account or discriminator verification."
                        ),
                        root_cause=(
                            "Draining lamports without wiping account data/discriminator leaves serialized bytes intact "
                            "until transaction end, allowing same-transaction lamport refunding to revive the closed account "
                            "for consumption by another instruction."
                        ),
                        attack_scenario=(
                            f"An attacker invokes `{closer['instruction']}` to drain `{state_name}` lamports, refunds rent "
                            f"in the same transaction to prevent runtime garbage collection, and immediately calls "
                            f"`{consumer['instruction']}` to replay claims/withdrawals against the stale revived state."
                        ),
                        recommendation=fix_desc,
                        fv_recommendation="verify_in_lean",
                        fv_rationale=(
                            f"Model `{state_name}` lifecycle transitions (`Active -> Closed`) in Lean 4 to prove "
                            f"closed accounts cannot be revived or consumed by `{consumer['instruction']}`."
                        ),
                        evidence=[
                            EvidenceRef(closer["file"], int(closer["line"]), _snippet(sources, closer["file"], int(closer["line"]))),
                            EvidenceRef(consumer["file"], int(consumer["line"]), _snippet(sources, consumer["file"], int(consumer["line"]))),
                        ],
                    )
                )

    # 2. Fallback: unsafe manual close on raw AccountInfo in file A whose field name matches a StateStruct consumed in file B
    thin_dispatchers = {
        (fn.file, fn.name, fn.start_line)
        for fn in active_fns
        if _is_thin_dispatcher(fn, call_sites)
    }
    state_by_lower = {s.name.lower(): s for s in ir.state_structs.values()}
    st_entries_by_name = {e["state"]: e for e in graph.get("shared_state_accounts", [])}
    for fn in active_fns:
        if (fn.file, fn.name, fn.start_line) in thin_dispatchers:
            continue
        closes, safe_close = _body_closes_safely(fn.masked_body)
        if not closes or safe_close:
            continue
        struct = ir.accounts_structs.get(fn.context_struct or "")
        if not struct:
            continue
        for af in struct.fields:
            if af.inner_type in ir.state_structs:
                continue  # Already handled above
            norm = _normalize_pda_noun(af.name)
            matched_state = state_by_lower.get(norm)
            if not matched_state:
                continue
            st_entry = st_entries_by_name.get(matched_state.name)
            if not st_entry:
                continue
            consumers = [
                item
                for item in (st_entry.get("writers", []) + st_entry.get("readers", []))
                if item["file"] != fn.file and not item.get("is_close") and not item.get("checks_closed")
            ]
            for consumer in consumers:
                rkey = (fn.file, fn.start_line, consumer["file"], int(consumer["line"]))
                if rkey in reported:
                    continue
                reported.add(rkey)
                closer_label = _display_fn(fn.file, fn.name)
                consumer_label = _display_fn(consumer["file"], consumer["instruction"])
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-045",
                        title=(
                            f"Cross-file account closure/revival asymmetry on `{matched_state.name}` between "
                            f"`{closer_label}` and `{consumer_label}`"
                        ),
                        severity="high",
                        category="Cross-File Account Lifecycle / Revival Asymmetry",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{fn.name}` (`{fn.file}:{fn.start_line}`) drains raw `{af.name}` lamports without "
                            f"zeroing data/discriminator, while `{consumer['instruction']}` (`{consumer['file']}:{consumer['line']}`) "
                            f"consumes `{matched_state.name}` without closed-account checks."
                        ),
                        root_cause=(
                            "Draining lamports on an account without zeroing data and writing `CLOSED_ACCOUNT_DISCRIMINATOR` "
                            "allows same-transaction revival and replay in another instruction."
                        ),
                        attack_scenario=(
                            f"An attacker closes `{af.name}` via `{fn.name}`, refunds lamports in the same transaction, "
                            f"and invokes `{consumer['instruction']}` against the revived `{matched_state.name}` state."
                        ),
                        recommendation=(
                            f"Use Anchor `#[account(mut, close = destination)]` (or zero data, write "
                            f"`CLOSED_ACCOUNT_DISCRIMINATOR`, and reassign to System Program) in `{fn.name}`."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale=f"Prove `{matched_state.name}` cannot transition from Closed back to Active in Lean 4.",
                        evidence=[
                            EvidenceRef(fn.file, fn.start_line, _snippet(sources, fn.file, fn.start_line)),
                            EvidenceRef(consumer["file"], int(consumer["line"]), _snippet(sources, consumer["file"], int(consumer["line"]))),
                        ],
                    )
                )

    return findings


# ---------------------------------------------------------------------------
# Public API 3: run_cross_file_detectors
# ---------------------------------------------------------------------------


def run_cross_file_detectors(
    ir: ProgramIR,
    graph: Dict[str, Any],
    sources: Optional[Dict[str, str]] = None,
) -> List[AuditFinding]:
    """Run all 4 cross-file Solana detectors (SOL-042 through SOL-045)."""
    src_map: Dict[str, str] = dict(sources) if sources is not None else dict(ir.files)
    if len(src_map) <= 1:
        return []

    active_fns, profiles, call_sites, propagated = _compute_internal_graph_state(ir, src_map)

    raw: List[AuditFinding] = []
    raw.extend(_check_sol042_cross_file_pda_collision(ir, graph, src_map))
    raw.extend(_check_sol043_cross_file_write_asymmetry(ir, graph, src_map))
    raw.extend(_check_sol044_unchecked_cross_file_cpi_helper(ir, src_map, active_fns, profiles, call_sites, propagated))
    raw.extend(_check_sol045_cross_file_closure_revival(ir, graph, src_map, active_fns, call_sites))

    raw.sort(
        key=lambda f: (
            SEVERITY_ORDER.get(f.severity, 9),
            f.rule_id,
            f.evidence[0].file if f.evidence else "",
            f.evidence[0].line if f.evidence else 0,
            f.title,
        )
    )
    for idx, finding in enumerate(raw, 1):
        finding.id = f"LC-{idx:03d}"
    return raw
