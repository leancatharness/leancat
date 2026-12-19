"""Native Solana (`solana-program`) and Pinocchio framework detection and vulnerability detectors (SOL-026..SOL-031)."""
from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from leancat.analyze.detectors import AuditFinding, EvidenceRef, SEVERITY_ORDER
from leancat.analyze.rust_parser import FunctionItem, ProgramIR

# ---------------------------------------------------------------------------
# Framework & Entrypoint Patterns
# ---------------------------------------------------------------------------

PINOCCHIO_RE = re.compile(
    r"\buse\s+pinocchio(?:_[A-Za-z0-9_]+)?(?:::|;|\s+as\b)"
    r"|\bpinocchio(?:_[A-Za-z0-9_]+)?::"
    r"|\bAccountView\b"
    r"|\b(?:program_entrypoint|lazy_program_entrypoint)!\s*\("
)

SOLANA_PROGRAM_ENTRYPOINT_RE = re.compile(r"\bsolana_program::entrypoint!\s*\(")
GENERIC_ENTRYPOINT_RE = re.compile(
    r"(?:(?P<prefix>[A-Za-z0-9_:]+)::)?(?:program_entrypoint|lazy_program_entrypoint|entrypoint)!\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)"
)
NEXT_ACCOUNT_INFO_RE = re.compile(r"\bnext_account_info\s*\(")
USE_SOLANA_PROGRAM_RE = re.compile(r"\buse\s+solana_program(?:::|;|\s+as\b)|\bsolana_program::")

ACCOUNT_SLICE_PARAM_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_]*)\s*:\s*&\s*(?:'[A-Za-z_][A-Za-z0-9_]*\s+)?(?:mut\s+)?"
    r"\[\s*(?:[A-Za-z0-9_]+::)*(?:AccountInfo|AccountView)(?:<[^>]*>)?\s*\]"
)

BYTE_SLICE_PARAM_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_]*)\s*:\s*&\s*(?:'[A-Za-z_][A-Za-z0-9_]*\s+)?\[\s*u8\s*\]"
)

# ---------------------------------------------------------------------------
# Account Role & Operation Patterns
# ---------------------------------------------------------------------------

AUTHORITY_NAME_TOKENS = frozenset({
    "authority",
    "admin",
    "owner",
    "payer",
    "signer",
    "governor",
    "operator",
    "minter",
    "updater",
    "pauser",
})

NON_SIGNER_PREFIXES = (
    "new_",
    "next_",
    "pending_",
    "proposed_",
    "recipient_",
    "dest_",
    "target_",
    "old_",
    "previous_",
)

PDA_AUTHORITY_PREFIXES = frozenset({"pda", "vault", "pool", "escrow", "program", "mint", "protocol"})

NON_STATE_OWNER_TOKENS = frozenset({
    "program",
    "sysvar",
    "rent",
    "clock",
    "instructions",
    "system",
    "spl",
})

PAYER_OR_WALLET_TOKENS = frozenset({
    "payer",
    "signer",
    "authority",
    "admin",
    "owner",
    "user",
    "wallet",
    "recipient",
    "destination",
    "receiver",
    "caller",
})

MUTATION_OR_TRANSFER_RE = re.compile(
    r"\.(?:try_borrow_mut_data|try_borrow_mut_lamports|borrow_mut_data_unchecked|"
    r"borrow_mut_lamports_unchecked|try_borrow_mut|borrow_mut_unchecked|"
    r"data\.borrow_mut|lamports\.borrow_mut|data_mut|lamports_mut|serialize|"
    r"copy_from_slice|invoke|invoke_signed)\s*\("
    r"|\b(?:invoke|invoke_signed)\s*\("
    r"|::(?:pack|pack_into_slice)\s*\("
    r"|\bbytemuck::(?:try_)?from_bytes_mut\b"
)

DESERIALIZE_CALL_RE = re.compile(
    r"(?:(?P<qualifier>[A-Za-z0-9_:<> ]+?)::)?\b(?P<method>"
    r"try_from_slice_unchecked|try_from_slice|unpack_from_slice|unpack_unchecked|unpack|"
    r"try_from_bytes_mut|try_from_bytes|from_bytes_mut|from_bytes"
    r")\s*(?:::<[^>]*>)?\s*\("
)

UNCHECKED_MUT_BORROW_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_]*)\.(borrow_mut_data_unchecked|borrow_mut_lamports_unchecked|borrow_mut_unchecked)\s*\("
)

ANY_ACCOUNT_BORROW_RE = re.compile(
    r"\b([A-Za-z_][A-Za-z0-9_]*)\.(?:"
    r"borrow_mut_data_unchecked|borrow_data_unchecked|"
    r"borrow_mut_lamports_unchecked|borrow_lamports_unchecked|"
    r"borrow_mut_unchecked|borrow_unchecked|"
    r"try_borrow_mut_data|try_borrow_data|"
    r"try_borrow_mut_lamports|try_borrow_lamports|"
    r"try_borrow_mut|try_borrow|"
    r"data\.borrow_mut|data\.borrow|lamports\.borrow_mut|lamports\.borrow"
    r")\s*\("
)

UNSAFE_RAW_CAST_RE = re.compile(
    r"\b(?:(?:std|core)::mem::|mem::)?transmute\b"
    r"|\.(?:as_mut_ptr|as_ptr)\s*\(\s*\)\s*as\s*\*(?:mut|const)\b"
)


@dataclass
class UnpackedAccount:
    name: str
    line: int
    offset: int


# ---------------------------------------------------------------------------
# Internal Helpers
# ---------------------------------------------------------------------------


def _snippet(files: Dict[str, str], relpath: str, line: int) -> str:
    text = files.get(relpath, "")
    lines = text.splitlines()
    if 1 <= line <= len(lines):
        return lines[line - 1].strip()
    return ""


def _body_line(fn: FunctionItem, offset: int) -> int:
    base = fn.body_start_line if fn.body_start_line > 0 else (fn.end_line - fn.masked_body.count("\n"))
    return base + fn.masked_body.count("\n", 0, offset)


def _find_matching(text: str, open_idx: int, open_ch: str, close_ch: str) -> int:
    depth = 0
    for idx in range(open_idx, len(text)):
        c = text[idx]
        if c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return idx
    return -1


def _leading_attributes(masked: str, item_start: int) -> List[str]:
    attrs: List[str] = []
    pos = item_start
    while pos > 0:
        j = pos - 1
        while j >= 0 and masked[j].isspace():
            j -= 1
        if j < 0 or masked[j] != "]":
            break
        depth = 0
        k = j
        while k >= 0:
            if masked[k] == "]":
                depth += 1
            elif masked[k] == "[":
                depth -= 1
                if depth == 0:
                    break
            k -= 1
        if k <= 0 or masked[k - 1] != "#":
            break
        attrs.append(masked[k - 1 : j + 1])
        pos = k - 1
    attrs.reverse()
    return attrs


def _test_line_ranges(masked_files: Dict[str, str]) -> Dict[str, List[Tuple[int, int]]]:
    """Identify 1-based line ranges of `#[cfg(test)]` modules and `#[test]` functions."""
    ranges: Dict[str, List[Tuple[int, int]]] = {}
    for relpath, masked in masked_files.items():
        file_ranges: List[Tuple[int, int]] = []
        for m in re.finditer(r"\bmod\s+[A-Za-z_][A-Za-z0-9_]*\s*\{", masked):
            attrs = _leading_attributes(masked, m.start())
            if any(re.search(r"#\[\s*cfg\s*\(\s*test\s*\)\s*\]", a) for a in attrs):
                open_idx = masked.find("{", m.start())
                close_idx = _find_matching(masked, open_idx, "{", "}")
                if close_idx != -1:
                    start_ln = masked.count("\n", 0, m.start()) + 1
                    end_ln = masked.count("\n", 0, close_idx) + 1
                    file_ranges.append((start_ln, end_ln))
        for m in re.finditer(r"\b(?:pub(?:\s*\([^)]*\))?\s+)?(?:async\s+)?fn\s+[A-Za-z_][A-Za-z0-9_]*\s*(?:<[^>]*>)?\s*\(", masked):
            attrs = _leading_attributes(masked, m.start())
            if any(re.search(r"#\[\s*(?:[A-Za-z0-9_:]+::)?test\b", a) for a in attrs):
                start_ln = masked.count("\n", 0, m.start()) + 1
                file_ranges.append((start_ln, start_ln))
        if file_ranges:
            ranges[relpath] = file_ranges
    return ranges


def _is_test_function(fn: FunctionItem, test_ranges: Dict[str, List[Tuple[int, int]]]) -> bool:
    for lo, hi in test_ranges.get(fn.file, ()):
        if lo <= fn.start_line <= hi:
            return True
    return False


def _entrypoint_fn_names(masked_files: Dict[str, str]) -> Dict[str, Set[str]]:
    """Map relpath -> set of function names registered via `entrypoint!(...)` / `program_entrypoint!(...)`."""
    out: Dict[str, Set[str]] = {}
    for relpath, masked in masked_files.items():
        names: Set[str] = set()
        for m in GENERIC_ENTRYPOINT_RE.finditer(masked):
            names.add(m.group(2))
        if names:
            out[relpath] = names
    return out


def _detect_framework(
    ir: ProgramIR,
    test_ranges: Dict[str, List[Tuple[int, int]]],
    entrypoint_names: Dict[str, Set[str]],
) -> Tuple[str, bool, bool]:
    """Detect `(framework, uses_pinocchio, uses_native_solana)` from masked Rust code and Cargo manifests."""
    uses_anchor = bool(ir.uses_anchor) or any(c.uses_anchor for c in ir.cargo_summaries)
    uses_pinocchio = False
    has_solana_ep = False
    has_generic_ep = False
    has_next_account_info = False
    has_use_solana_program = False
    has_non_anchor_account_info_slice = False

    for masked in ir.masked_files.values():
        if PINOCCHIO_RE.search(masked):
            uses_pinocchio = True
        if SOLANA_PROGRAM_ENTRYPOINT_RE.search(masked):
            has_solana_ep = True
        if NEXT_ACCOUNT_INFO_RE.search(masked):
            has_next_account_info = True
        if USE_SOLANA_PROGRAM_RE.search(masked):
            has_use_solana_program = True
        for m in GENERIC_ENTRYPOINT_RE.finditer(masked):
            prefix = (m.group("prefix") or "").strip()
            if "pinocchio" in prefix:
                uses_pinocchio = True
            elif "solana_program" in prefix:
                has_solana_ep = True
            else:
                has_generic_ep = True

    for fn in ir.functions:
        if fn.is_instruction or _is_test_function(fn, test_ranges):
            continue
        if ACCOUNT_SLICE_PARAM_RE.search(fn.params):
            if "AccountView" in fn.params:
                uses_pinocchio = True
            elif "AccountInfo" in fn.params:
                has_non_anchor_account_info_slice = True

    cargo_uses_solana = any(c.uses_solana_program for c in ir.cargo_summaries)

    # Distinguish pure Pinocchio from native solana-program:
    # A Pinocchio crate often writes `use pinocchio::entrypoint; entrypoint!(process_instruction);`
    # and/or `accounts: &[AccountInfo]` (pinocchio::account_info::AccountInfo).
    # Pure Anchor crates passing `remaining_accounts: &[AccountInfo]` to helper fns are NOT native_solana.
    uses_native_solana = bool(
        has_solana_ep
        or has_next_account_info
        or (has_use_solana_program and (has_generic_ep or (has_non_anchor_account_info_slice and not uses_anchor)))
        or (not uses_pinocchio and (has_generic_ep or (has_non_anchor_account_info_slice and not uses_anchor)))
        or (
            not uses_anchor
            and not uses_pinocchio
            and cargo_uses_solana
            and any(
                fn.name == "process_instruction" or fn.name in entrypoint_names.get(fn.file, set())
                for fn in ir.functions
                if not fn.is_instruction and not _is_test_function(fn, test_ranges)
            )
        )
    )

    active_count = int(uses_anchor) + int(uses_native_solana) + int(uses_pinocchio)
    if active_count >= 2:
        framework = "mixed"
    elif uses_pinocchio:
        framework = "pinocchio"
    elif uses_native_solana:
        framework = "native_solana"
    elif uses_anchor:
        framework = "anchor"
    else:
        framework = "rust"

    return framework, uses_pinocchio, uses_native_solana


def _is_native_handler(
    fn: FunctionItem,
    entrypoint_names: Dict[str, Set[str]],
    test_ranges: Dict[str, List[Tuple[int, int]]],
) -> bool:
    """Return True iff `fn` is a non-Anchor native Solana or Pinocchio handler/entrypoint."""
    if fn.is_instruction:
        return False
    if _is_test_function(fn, test_ranges):
        return False
    if "Context<" in fn.params:
        return False
    if ACCOUNT_SLICE_PARAM_RE.search(fn.params):
        return True
    if NEXT_ACCOUNT_INFO_RE.search(fn.masked_body):
        return True
    if fn.name in entrypoint_names.get(fn.file, set()):
        return True
    if fn.name == "process_instruction" and (
        "AccountInfo" in fn.params or "AccountView" in fn.params or "ProgramResult" in fn.return_type
    ):
        return True
    return False


def _extract_unpacked_accounts(fn: FunctionItem) -> List[UnpackedAccount]:
    """Extract account variable bindings from `next_account_info`, slice indexing, destructuring, or `.next()`."""
    body = fn.masked_body
    found: List[Tuple[int, str]] = []
    seen: Set[str] = set()

    def _add(name: str, offset: int) -> None:
        if not name or name.startswith("_") or name in seen:
            return
        seen.add(name)
        found.append((offset, name))

    # 1. `let [mut] acc = next_account_info(...)`
    for m in re.finditer(
        r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*(?:[A-Za-z0-9_]+::)*next_account_info\s*\(",
        body,
    ):
        _add(m.group(1), m.start())

    # Identify the `&[AccountInfo]` / `&[AccountView]` parameter name(s)
    slice_params = [m.group(1) for m in ACCOUNT_SLICE_PARAM_RE.finditer(fn.params)]
    if not slice_params and re.search(r"\baccounts\b", fn.params):
        slice_params = ["accounts"]

    for sp in slice_params:
        sp_esc = re.escape(sp)

        # 2. `let [mut] acc = &accounts[i]` or `accounts[i]` or `accounts.get(i)...` / `accounts.first()...`
        for m in re.finditer(
            rf"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*"
            rf"(?:&\s*(?:mut\s+)?)?{sp_esc}\s*(?:\[\s*\d+\s*\]|\.\s*(?:get|get_unchecked|first)\s*\()",
            body,
        ):
            _add(m.group(1), m.start())

        # 3. Slice destructuring: `let [a, b, ..] = accounts` / `if let [a, b, ..] = accounts`
        for m in re.finditer(
            rf"\blet\s+\[([^\]]+)\]\s*=\s*&?\s*{sp_esc}\b",
            body,
        ):
            inner = m.group(1)
            for item in inner.split(","):
                tok = item.strip()
                if not tok or ".." in tok or tok == "_":
                    continue
                tok = re.sub(r"^(?:ref\s+mut|mut\s+ref|ref|mut)\s+", "", tok).strip()
                ident_m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)$", tok)
                if ident_m:
                    _add(ident_m.group(1), m.start())

        # 4. Iterator `.next()` on `let iter = &mut accounts.iter();`
        iter_vars: Set[str] = set()
        for im in re.finditer(
            rf"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*(?:&\s*(?:mut\s+)?)?{sp_esc}\.iter\s*\(\s*\)",
            body,
        ):
            iter_vars.add(im.group(1))
        for iv in iter_vars:
            for nm in re.finditer(
                rf"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*{re.escape(iv)}\.next\s*\(\s*\)",
                body,
            ):
                _add(nm.group(1), nm.start())

    found.sort(key=lambda pair: pair[0])
    return [
        UnpackedAccount(name=name, line=_body_line(fn, offset), offset=offset)
        for offset, name in found
    ]


def _account_local_aliases(masked_body: str, account_names: Sequence[str]) -> Dict[str, List[str]]:
    """Map unpacked account name -> local variable aliases bound directly to it."""
    aliases: Dict[str, List[str]] = {n: [] for n in account_names}
    if not account_names:
        return aliases
    alt = "|".join(re.escape(n) for n in account_names)
    pat = re.compile(
        rf"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*&?\s*(?:mut\s+)?({alt})\s*;"
    )
    for m in pat.finditer(masked_body):
        alias, orig = m.group(1), m.group(2)
        if alias != orig and not alias.startswith("_"):
            aliases.setdefault(orig, []).append(alias)
    return aliases


def _account_data_vars(masked_body: str, account_names: Sequence[str]) -> Dict[str, str]:
    """Map local variable names bound to borrowed account data -> owning account name."""
    data_vars: Dict[str, str] = {}
    if not account_names:
        return data_vars
    alt = "|".join(re.escape(n) for n in account_names)
    pat = re.compile(
        rf"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*"
        rf"(?:unsafe\s*\{{\s*)?&?\s*(?:mut\s+)?({alt})\.(?:"
        r"try_borrow_mut_data|try_borrow_data|borrow_mut_data_unchecked|borrow_data_unchecked|"
        r"try_borrow_mut|try_borrow|borrow_mut_unchecked|borrow_unchecked|"
        r"data\.borrow_mut|data\.borrow|data_mut"
        r")\s*\("
    )
    for m in pat.finditer(masked_body):
        var_name, acc_name = m.group(1), m.group(2)
        if not var_name.startswith("_"):
            data_vars[var_name] = acc_name
    return data_vars


def _names_alt(name: str, aliases: Dict[str, List[str]]) -> str:
    all_names = list(dict.fromkeys([name] + aliases.get(name, [])))
    return "|".join(re.escape(n) for n in all_names)


def _has_signer_check(acc_name: str, aliases: Dict[str, List[str]], body: str) -> bool:
    alt = _names_alt(acc_name, aliases)
    if re.search(rf"\b(?:{alt})\.is_signer(?:\s*\(\s*\))?\b", body):
        return True
    if re.search(rf"\b[A-Za-z0-9_]*signer[A-Za-z0-9_]*\s*\([^;\n]*\b(?:{alt})\b", body, re.IGNORECASE):
        return True
    return False


def _has_owner_check(acc_name: str, aliases: Dict[str, List[str]], body: str) -> bool:
    alt = _names_alt(acc_name, aliases)
    if re.search(rf"\b(?:{alt})\.(?:is_owned_by|owned_by)\s*\(", body):
        return True
    if re.search(rf"\b(?:{alt})\.owner(?:\s*\(\s*\))?\s*(?:==|!=)", body):
        return True
    if re.search(rf"(?:==|!=)\s*&?\s*(?:unsafe\s*\{{\s*)?(?:{alt})\.owner(?:\s*\(\s*\))?\b", body):
        return True
    if re.search(rf"\bcheck_id\s*\([^;\n]*\b(?:{alt})\.owner(?:\s*\(\s*\))?\b", body):
        return True
    if re.search(rf"\b(?:assert_eq|assert_ne)!\s*\([^;\n]*\b(?:{alt})\.owner(?:\s*\(\s*\))?\b", body):
        return True
    if re.search(
        rf"\b[A-Za-z0-9_]*(?:owner|owned_by)[A-Za-z0-9_]*\s*\([^;\n]*\b(?:{alt})\b",
        body,
        re.IGNORECASE,
    ):
        return True
    return False


def _has_writable_check(acc_name: str, aliases: Dict[str, List[str]], body_prefix: str) -> bool:
    alt = _names_alt(acc_name, aliases)
    if re.search(rf"\b(?:{alt})\.is_writable(?:\s*\(\s*\))?\b", body_prefix):
        return True
    if re.search(
        rf"\b[A-Za-z0-9_]*writable[A-Za-z0-9_]*\s*\([^;\n]*\b(?:{alt})\b",
        body_prefix,
        re.IGNORECASE,
    ):
        return True
    return False


def _has_aliasing_guard(acc_a: str, acc_b: str, aliases: Dict[str, List[str]], body: str) -> bool:
    alt_a = _names_alt(acc_a, aliases)
    alt_b = _names_alt(acc_b, aliases)
    key_a = rf"\*?\s*(?:{alt_a})\.(?:key|address)(?:\s*\(\s*\))?"
    key_b = rf"\*?\s*(?:{alt_b})\.(?:key|address)(?:\s*\(\s*\))?"
    # Covers both `a.key() != b.key()` and `if a.key() == b.key() { return Err(...); }`
    if re.search(
        rf"{key_a}\s*(?:!=|==)\s*{key_b}|{key_b}\s*(?:!=|==)\s*{key_a}",
        body,
    ):
        return True
    # Covers `assert_ne!(a.key(), b.key())`, `require_keys_neq!(a, b)`, `ptr::eq(a, b)`
    for m in re.finditer(r"\b(?:assert_ne|require_keys_neq)!\s*\(|\bptr::eq\s*\(", body):
        open_idx = m.end() - 1
        close_idx = _find_matching(body, open_idx, "(", ")")
        if close_idx != -1:
            inner = body[open_idx + 1 : close_idx]
            if re.search(rf"\b(?:{alt_a})\b", inner) and re.search(rf"\b(?:{alt_b})\b", inner):
                return True
    return False


# ---------------------------------------------------------------------------
# Detectors SOL-026 .. SOL-031
# ---------------------------------------------------------------------------


def _is_pda_or_delegated_authority(acc_name: str, aliases: Dict[str, List[str]], body: str) -> bool:
    """Return True if `acc_name` is validated as a PDA, delegated to SPL Token CPI as signer, or purely an output recipient."""
    alt = _names_alt(acc_name, aliases)
    # 1. Validated as a PDA authority (PDAs cannot sign transactions; verified by derived key equality)
    if re.search(
        rf"\b(?:check_authority_\w*|check_program_derived_authority|check_stake_deposit_authority)\s*\([^)]*\b(?:{alt})\b",
        body,
        re.DOTALL,
    ):
        return True
    if re.search(r"\b(?:find_\w*program_address|create_program_address)\s*\(", body) and re.search(
        rf"\b(?:{alt})\.key(?:\s*\(\s*\))?\s*(?:==|!=)|(?:==|!=)\s*\*?&?\s*(?:{alt})\.key(?:\s*\(\s*\))?\b",
        body,
    ):
        return True
    # 2. Passed directly as the signing authority into an SPL Token CPI (Token Program enforces `is_signer`)
    if re.search(
        rf"\b(?:token_burn|token_transfer|token_mint_to|spl_token(?:_2022)?::instruction::(?:burn|transfer|transfer_checked|approve|close_account))\s*\([^;]*\b(?:{alt})\b",
        body,
        re.DOTALL,
    ):
        return True
    # 3. Output-only recipient authority (e.g. `Authorized::auto(user_stake_authority_info.key)` or `stake_authorize` target)
    if re.search(
        rf"\b(?:Authorized::auto|stake_authorize|Authorized\s*\{{)[^;]*\b(?:{alt})\.key\b",
        body,
        re.DOTALL,
    ) and not re.search(rf"\b(?:{alt})\.(?:data|try_borrow|lamports)\b", body):
        return True
    return False


def _check_native_missing_signer(
    ir: ProgramIR,
    fn: FunctionItem,
    accounts: Sequence[UnpackedAccount],
    aliases: Dict[str, List[str]],
) -> List[AuditFinding]:
    """SOL-026: Missing `.is_signer` check on authority/admin/owner/payer/signer account."""
    if not accounts or not MUTATION_OR_TRANSFER_RE.search(fn.masked_body):
        return []

    findings: List[AuditFinding] = []
    has_pda_signing = bool(re.search(r"\b(?:invoke_signed|find_program_address)\b", fn.masked_body))

    for acc in accounts:
        lname = acc.name.lower()
        if lname.startswith(NON_SIGNER_PREFIXES):
            continue
        parts = [p for p in lname.split("_") if p]
        if not any(p in AUTHORITY_NAME_TOKENS for p in parts):
            continue
        # Skip PDA signing authorities when invoke_signed / find_program_address is used
        if has_pda_signing and "authority" in parts and any(p in PDA_AUTHORITY_PREFIXES for p in parts):
            continue
        if _has_signer_check(acc.name, aliases, fn.masked_body):
            continue
        if _is_pda_or_delegated_authority(acc.name, aliases, fn.masked_body):
            continue

        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-026",
                title=f"Missing signer check (`.is_signer`) on native account `{acc.name}` in `{fn.name}`",
                severity="critical",
                category="Access Control / Missing Signer",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"Native handler `{fn.name}` unpacks privileged account `{acc.name}` and mutates state or "
                    f"transfers funds without verifying `{acc.name}.is_signer`."
                ),
                root_cause=(
                    "Native Solana and Pinocchio handlers do not automatically enforce transaction signatures "
                    "on unpacked `AccountInfo`/`AccountView` references."
                ),
                attack_scenario=(
                    f"Any unprivileged caller can pass the legitimate `{acc.name}` public key as a non-signing "
                    f"account and execute privileged mutations or fund transfers in `{fn.name}`."
                ),
                recommendation=(
                    f"Explicitly guard `if !{acc.name}.is_signer {{ return Err(ProgramError::MissingRequiredSignature); }}` "
                    f"(or `!{acc.name}.is_signer()` in Pinocchio) before performing state changes or transfers."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Enforce `.is_signer` directly at the native entrypoint before any state mutation.",
                evidence=[EvidenceRef(fn.file, acc.line, _snippet(ir.files, fn.file, acc.line))],
            )
        )
    return findings


def _check_native_missing_owner(
    ir: ProgramIR,
    fn: FunctionItem,
    accounts: Sequence[UnpackedAccount],
    aliases: Dict[str, List[str]],
    data_vars: Dict[str, str],
) -> List[AuditFinding]:
    """SOL-027: Missing `.owner == program_id` / `.is_owned_by(program_id)` before reading/mutating state."""
    if not accounts:
        return []

    findings: List[AuditFinding] = []
    body = fn.masked_body
    # Reverse map account -> local data variables borrowed from it
    acc_to_dvars: Dict[str, List[str]] = {}
    for dvar, aname in data_vars.items():
        acc_to_dvars.setdefault(aname, []).append(dvar)

    for acc in accounts:
        lname = acc.name.lower()
        parts = [p for p in lname.split("_") if p]
        if any(p in NON_STATE_OWNER_TOKENS for p in parts) or lname.endswith("_program"):
            continue
        if _has_owner_check(acc.name, aliases, body):
            continue

        alt = _names_alt(acc.name, aliases)
        # Skip accounts created in this same handler via `create_account` / `create_*_account` / `CreateAccount`
        if re.search(
            rf"(?:create_(?:[a-z0-9_]+_)?account|CreateAccount)[^;]*\b(?:{alt})\b",
            body,
            re.DOTALL,
        ):
            continue
        # Skip external accounts (SPL Mint / Stake Program) whose pubkey is explicitly pinned to trusted state
        # via a validation helper (`check_mint`, `check_reserve_stake`, `check_validator_list`, `check_manager_fee_info`)
        if re.search(
            rf"\bcheck_(?:mint|reserve_stake|validator_list|manager_fee_info)\s*\([^)]*\b(?:{alt})\b",
            body,
        ):
            continue
        # Skip external Solana Stake Program accounts read via StakeStateV2 when validated by Stake Program CPI / PDA
        if re.search(
            rf"try_from_slice_unchecked\s*::\s*<[^>]*StakeState(?:V2)?\s*>\s*\([^)]*\b(?:{alt})\b",
            body,
            re.DOTALL,
        ) and re.search(r"\b(?:check_stake_program|stake_split|stake_delegate|stake_merge|stake_withdraw|find_stake_program_address)\b", body):
            continue

        # Detect data borrow / mutation or deserialization on this account
        data_borrow_m = re.search(
            rf"\b(?:{alt})\.(?:"
            r"try_borrow_mut_data|try_borrow_data|"
            r"borrow_mut_data_unchecked|borrow_data_unchecked|"
            r"try_borrow_mut|try_borrow|"
            r"borrow_mut_unchecked|borrow_unchecked|"
            r"data\.borrow_mut|data\.borrow|data_mut"
            r")\s*\(",
            body,
        )
        direct_deser_m = re.search(
            rf"\b(?:try_from_slice|try_from_slice_unchecked|unpack|unpack_from_slice|from_bytes|from_bytes_mut|try_from_bytes|try_from_bytes_mut)\s*(?:::<[^>]*>)?\s*\([^;\n]*\b(?:{alt})\b",
            body,
        )
        if not data_borrow_m and not direct_deser_m:
            # Also skip pure payer/signer/wallet accounts that only sign or receive lamports
            continue

        # If account is strictly a payer/signer wallet AND only checked for signer/key (already excluded above),
        # here it actually borrows/deserializes account data! Still skip if name is purely a system/token account
        # that is only unpacked by `spl_token::state::*::unpack` with no state mutation?
        # Wait: even SPL Token accounts need owner == spl_token::ID! So flagging missing owner check is right.
        use_match = data_borrow_m or direct_deser_m
        assert use_match is not None
        use_line = _body_line(fn, use_match.start())
        evidence = [EvidenceRef(fn.file, use_line, _snippet(ir.files, fn.file, use_line))]
        if acc.line != use_line:
            evidence.append(EvidenceRef(fn.file, acc.line, _snippet(ir.files, fn.file, acc.line)))

        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-027",
                title=f"Missing owner check (`.owner == program_id`) on native state account `{acc.name}` in `{fn.name}`",
                severity="critical",
                category="Access Control / Missing Owner Check",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"Native handler `{fn.name}` reads or mutates data of `{acc.name}` without verifying "
                    f"that `{acc.name}` is owned by `program_id` (`.owner == program_id` or `.is_owned_by(program_id)`)."
                ),
                root_cause=(
                    "Without checking the account owner field, Solana passes accounts owned by any external "
                    "program—including attacker-controlled programs holding forged bytes."
                ),
                attack_scenario=(
                    f"An attacker creates a fake account owned by their own program with forged state bytes "
                    f"(e.g., attacker authority or inflated balance) and passes it as `{acc.name}`."
                ),
                recommendation=(
                    f"Verify ownership before deserializing or mutating `{acc.name}`: "
                    f"`if {acc.name}.owner != program_id {{ return Err(ProgramError::IncorrectProgramId); }}` "
                    f"(or `if !{acc.name}.is_owned_by(program_id)` in Pinocchio)."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Account ownership validation must be enforced at the Solana runtime boundary before deserialization.",
                evidence=evidence,
            )
        )
    return findings


def _check_native_missing_writable(
    ir: ProgramIR,
    fn: FunctionItem,
    accounts: Sequence[UnpackedAccount],
    aliases: Dict[str, List[str]],
) -> List[AuditFinding]:
    """SOL-028: Missing `.is_writable` check before mutable borrow of account data or lamports."""
    if not accounts:
        return []

    findings: List[AuditFinding] = []
    body = fn.masked_body

    for acc in accounts:
        alt = _names_alt(acc.name, aliases)
        m = re.search(
            rf"\b(?:{alt})\.("
            r"try_borrow_mut_data|try_borrow_mut_lamports|"
            r"borrow_mut_data_unchecked|borrow_mut_lamports_unchecked|"
            r"try_borrow_mut|borrow_mut_unchecked|"
            r"data\.borrow_mut|lamports\.borrow_mut"
            r")\s*\(",
            body,
        )
        if not m:
            continue
        borrow_method = m.group(1)
        is_unchecked_borrow = "unchecked" in borrow_method
        if _has_writable_check(acc.name, aliases, body[: m.start()]):
            continue
        # For safe RefCell borrows on owner-verified accounts, the Solana runtime enforces
        # `ReadonlyDataModified` / `ReadonlyLamportChange` atomically; only flag unchecked borrows
        # or accounts that also lack ownership verification.
        if not is_unchecked_borrow and _has_owner_check(acc.name, aliases, body):
            continue

        borrow_line = _body_line(fn, m.start())
        evidence = [EvidenceRef(fn.file, borrow_line, _snippet(ir.files, fn.file, borrow_line))]
        if acc.line != borrow_line:
            evidence.append(EvidenceRef(fn.file, acc.line, _snippet(ir.files, fn.file, acc.line)))

        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-028",
                title=f"Missing `.is_writable` check before mutable borrow of `{acc.name}` in `{fn.name}`",
                severity="high",
                category="Account Validation / Missing Writable Check",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"Handler `{fn.name}` mutably borrows `{acc.name}` without verifying `{acc.name}.is_writable` first."
                ),
                root_cause=(
                    "Mutating data or lamports of a read-only account fails late at runtime (or risks undefined "
                    "behavior under Pinocchio unchecked mutable borrows) instead of failing cleanly at validation."
                ),
                attack_scenario=(
                    f"Callers passing `{acc.name}` as read-only trigger runtime aborts or inconsistent error "
                    f"paths; with `borrow_mut_data_unchecked`, missing writability checks compound memory-safety risks."
                ),
                recommendation=(
                    f"Check `if !{acc.name}.is_writable {{ return Err(ProgramError::InvalidAccountData); }}` "
                    f"(or `!{acc.name}.is_writable()` in Pinocchio) before borrowing mutably."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Writability is a Solana runtime account-meta invariant checked at instruction entry.",
                evidence=evidence,
            )
        )
    return findings


def _has_is_initialized_guard(body: str) -> bool:
    """Return True if `is_initialized` is actually checked/read (not solely assigned via `= true`)."""
    for m in re.finditer(r"\bis_initialized\b", body):
        after = body[m.end() :].lstrip()
        # Exclude bare assignment `x.is_initialized = ...` (single '=' not '==')
        if after.startswith("=") and not after.startswith("=="):
            continue
        return True
    return False


def _struct_unpack_has_guard(ir: ProgramIR, qualifier: str) -> bool:
    """Check if a custom `Struct::unpack_from_slice` in the codebase itself validates discriminator or `is_initialized`."""
    type_name = qualifier.split("::")[-1].strip().strip("<>")
    if not type_name:
        return False
    for fn in ir.functions:
        if fn.name in {"unpack_from_slice", "unpack", "try_from_slice"}:
            if re.search(r"discriminator|ACCOUNT_DISC", fn.masked_body, re.IGNORECASE) or _has_is_initialized_guard(
                fn.masked_body
            ):
                # Verify the file references this type name
                if re.search(rf"\b{re.escape(type_name)}\b", ir.masked_files.get(fn.file, "")):
                    return True
    return False


def _crate_method_checks_discriminator(ir: ProgramIR, method_name: str) -> bool:
    """Return True if a method like `is_valid` / `is_uninitialized` in the crate checks `account_type`/discriminator."""
    for fn in ir.functions:
        if fn.name == method_name and re.search(
            r"\b(?:account_type|discriminator|ACCOUNT_DISC|AccountType|Uninitialized|is_initialized)\b",
            fn.masked_body,
        ):
            return True
    return False


def _has_discriminator_guard(
    body: str,
    account_data_vars: Sequence[str],
    account_names: Sequence[str],
    state_var: Optional[str],
    ir: Optional[ProgramIR] = None,
) -> bool:
    """Return True if the handler checks a discriminator, magic/tag bytes, or `is_initialized`."""
    if _has_is_initialized_guard(body):
        return True
    if re.search(r"\b[A-Za-z0-9_]*discriminator[A-Za-z0-9_]*\b", body, re.IGNORECASE):
        return True
    if re.search(r"\b(?:ACCOUNT_DISC|DISC_LEN|ACCOUNT_TAG|ACCOUNT_TYPE|MAGIC_BYTES)\b", body):
        return True

    # Check tag/type/disc/magic field access or validated state methods (`is_valid()`/`is_uninitialized()`) on deserialized state
    if state_var:
        sv = re.escape(state_var)
        if re.search(
            rf"\b{sv}\.(?:tag|account_type|account_tag|kind|magic|version|disc|discriminator)\b",
            body,
        ):
            return True
        for meth_m in re.finditer(
            rf"\b{sv}(?:\.[A-Za-z_][A-Za-z0-9_]*)?\.(is_valid|is_uninitialized|is_initialized|check_account_type)\s*\(\s*\)",
            body,
        ):
            mname = meth_m.group(1)
            if mname in {"is_uninitialized", "is_initialized", "check_account_type"} or (
                ir is not None and _crate_method_checks_discriminator(ir, mname)
            ):
                return True
        # Explicit Rust enum variant match on deserialized tagged enum (e.g. `match stake_state { StakeStateV2::Initialized(..) => ... }`)
        if re.search(rf"\bmatch\s+{sv}\b|\bif\s+let\s+[A-Za-z0-9_:]+::(?:Initialized|Stake|Uninitialized)\b[^=\n]*=\s*{sv}\b", body):
            return True

    # Check leading byte/prefix comparisons on any account-data buffer or account data borrow
    buf_names = list(dict.fromkeys(list(account_data_vars) + [f"{a}.data" for a in account_names]))
    for bname in buf_names:
        besc = re.escape(bname)
        if re.search(
            rf"\b{besc}\s*\[\s*(?:0\s*)?\.\.\s*\d+\s*\]\s*(?:==|!=)"
            rf"|(?:==|!=)\s*&?\s*{besc}\s*\[\s*(?:0\s*)?\.\.\s*\d+\s*\]"
            rf"|\b{besc}\.starts_with\s*\("
            rf"|\b{besc}\.get\s*\(\s*(?:0\s*)?\.\.\s*\d+\s*\)"
            rf"|\b{besc}\s*\[\s*0\s*\]\s*(?:==|!=)"
            rf"|(?:==|!=)\s*{besc}\s*\[\s*0\s*\]",
            body,
        ):
            return True

    return False


def _check_native_missing_discriminator(
    ir: ProgramIR,
    fn: FunctionItem,
    accounts: Sequence[UnpackedAccount],
    aliases: Dict[str, List[str]],
    data_vars: Dict[str, str],
) -> List[AuditFinding]:
    """SOL-029: Missing discriminator or `is_initialized` guard on native account deserialization."""
    if not accounts:
        return []

    body = fn.masked_body
    ix_params = {m.group(1) for m in BYTE_SLICE_PARAM_RE.finditer(fn.params)}
    # Also collect slices derived from instruction_data (e.g. `let (_, rest) = instruction_data.split_first()`)
    ix_derived: Set[str] = set(ix_params)
    for ix_p in list(ix_params):
        for dm in re.finditer(
            rf"\blet\s+(?:\([^)]*?([A-Za-z_][A-Za-z0-9_]*)\s*\)|(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*))\s*=\s*&?\s*{re.escape(ix_p)}\b",
            body,
        ):
            v = dm.group(1) or dm.group(2)
            if v and not v.startswith("_"):
                ix_derived.add(v)

    all_acc_names: Set[str] = set()
    for acc in accounts:
        all_acc_names.add(acc.name)
        all_acc_names.update(aliases.get(acc.name, []))
    dvar_names = set(data_vars.keys())

    findings: List[AuditFinding] = []
    reported_lines: Set[int] = set()

    for m in DESERIALIZE_CALL_RE.finditer(body):
        qualifier = (m.group("qualifier") or "").strip()
        method = m.group("method")

        # Skip instruction enum deserialization and built-in SPL Token / Token-2022 Pack::unpack (which checks is_initialized)
        if re.search(r"Instruction\b", qualifier):
            continue
        if method == "unpack" and re.search(
            r"\bspl_token(?:_2022)?::state::|\b(?:Pod)?StateWithExtensions(?:Mut)?\s*::\s*<\s*(?:[A-Za-z0-9_]+::)*(?:Mint|Account)\s*>",
            qualifier,
        ):
            continue
        # Skip Borsh-tagged Solana Stake Program enum deserialization (`StakeStateV2` / `StakeState`)
        if re.search(r"\bStakeState(?:V2)?\b", body[m.start() : m.end()]):
            continue

        open_idx = m.end() - 1
        close_idx = _find_matching(body, open_idx, "(", ")")
        if close_idx == -1:
            continue
        arg_text = body[open_idx + 1 : close_idx]

        # Must reference an unpacked account or an account-data variable (not instruction_data!)
        refs_account = any(re.search(rf"\b{re.escape(n)}\b", arg_text) for n in all_acc_names)
        refs_dvar = any(re.search(rf"\b{re.escape(v)}\b", arg_text) for v in dvar_names)
        if not (refs_account or refs_dvar):
            continue
        if (not refs_account) and (not refs_dvar) and any(
            re.search(rf"\b{re.escape(v)}\b", arg_text) for v in ix_derived
        ):
            continue

        # Detect optional bound state variable `let [mut] state = ...` (supports multiline rustfmt)
        stmt_start = max(body.rfind(";", 0, m.start()), body.rfind("{", 0, m.start()), body.rfind("}", 0, m.start())) + 1
        stmt_prefix = body[stmt_start : m.start()]
        st_m = re.search(r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=", stmt_prefix)
        state_var = st_m.group(1) if st_m else None

        if _has_discriminator_guard(body, list(dvar_names), list(all_acc_names), state_var, ir=ir):
            continue
        if method in {"unpack", "unpack_from_slice"} and _struct_unpack_has_guard(ir, qualifier):
            continue

        call_line = _body_line(fn, m.start())
        if call_line in reported_lines:
            continue
        reported_lines.add(call_line)

        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-029",
                title=f"Missing discriminator or `is_initialized` check on `{method}` in `{fn.name}`",
                severity="high",
                category="Account Validation / Type Cosplaying",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"Handler `{fn.name}` deserializes account bytes with `{method}` without verifying "
                    f"an account type discriminator or `is_initialized` flag."
                ),
                root_cause=(
                    "Unlike Anchor's typed `Account<'info, T>`, raw native deserialization (`try_from_slice`, "
                    "`unpack`, `bytemuck::from_bytes`) does not verify an 8-byte type discriminator or initialization state."
                ),
                attack_scenario=(
                    "An attacker substitutes a different program-owned account type with compatible byte layout "
                    "(type cosplaying) or re-initializes an already-initialized state account to hijack authority."
                ),
                recommendation=(
                    "Prefix every state struct with a unique constant discriminator (e.g. 8-byte tag) and verify "
                    "both the discriminator bytes and `is_initialized` before trusting or mutating deserialized fields."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Validate type discriminators and initialization flags directly at the native deserialization boundary.",
                evidence=[EvidenceRef(fn.file, call_line, _snippet(ir.files, fn.file, call_line))],
            )
        )
    return findings


def _index_needs_only_nonempty(index_expr: str) -> bool:
    """Return True if an index expression like `0`, `..1`, `0..1`, or `1..` only requires `len >= 1`."""
    cleaned = "".join(index_expr.split())
    return cleaned in {"0", "0..1", "..1", "1.."}


def _has_preceding_slice_guard(var: str, index_expr: str, prefix: str, parent_var: Optional[str] = None) -> bool:
    vesc = re.escape(var)
    if re.search(
        rf"\b{vesc}\.(?:len|split_first|split_at_checked|first)\s*\(\s*\)"
        rf"|\b{vesc}\.get\s*\("
        rf"|\bmatch\s+{vesc}\b"
        rf"|\blet\s+\[[^\]]+\]\s*=\s*&?\s*{vesc}\b",
        prefix,
    ):
        return True
    if _index_needs_only_nonempty(index_expr) and re.search(rf"\b{vesc}\.is_empty\s*\(\s*\)", prefix):
        return True
    if parent_var:
        pesc = re.escape(parent_var)
        if re.search(rf"\b{pesc}\.len\s*\(\s*\)", prefix):
            return True
    return False


def _check_unchecked_instruction_data_indexing(ir: ProgramIR, fn: FunctionItem) -> List[AuditFinding]:
    """SOL-030: Unchecked `instruction_data[...]` indexing without preceding `.len()` / `split_first()` / `.get(`."""
    ix_params = [m.group(1) for m in BYTE_SLICE_PARAM_RE.finditer(fn.params)]
    if not ix_params:
        return []

    body = fn.masked_body
    hits: List[Tuple[int, str]] = []
    seen_lines: Set[int] = set()

    # Track `(slice_var, parent_var_or_None, active_start, active_end)`
    slices_to_check: List[Tuple[str, Optional[str], int, int]] = []
    for var in ix_params:
        if var.startswith("_"):
            continue
        # Stop checking if a local `let [mut] <var> = ...` shadows the parameter
        shadow_m = re.search(rf"\blet\s+(?:mut\s+)?{re.escape(var)}\b", body)
        end_pos = shadow_m.start() if shadow_m else len(body)
        slices_to_check.append((var, None, 0, end_pos))

        # Also check sub-slices returned by `let (&tag, rest) = instruction_data.split_first()...`
        for sf_m in re.finditer(
            rf"\blet\s+\(\s*[^,]+,\s*(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*=\s*{re.escape(var)}\.split_first\s*\(\s*\)",
            body[:end_pos],
        ):
            rest_var = sf_m.group(1)
            if not rest_var.startswith("_"):
                slices_to_check.append((rest_var, var, sf_m.end(), len(body)))

    for var, parent_var, start_pos, end_pos in slices_to_check:
        segment = body[start_pos:end_pos]
        for idx_m in re.finditer(rf"(?<!\.)\b{re.escape(var)}\s*\[\s*([^\]]+)\s*\]", segment):
            abs_pos = start_pos + idx_m.start()
            index_expr = idx_m.group(1).strip()
            # Full-slice reborrow `&data[..]` cannot panic on bounds
            if index_expr == "..":
                continue
            prefix = body[:abs_pos]
            if _has_preceding_slice_guard(var, index_expr, prefix, parent_var=parent_var):
                continue
            line = _body_line(fn, abs_pos)
            if line not in seen_lines:
                seen_lines.add(line)
                hits.append((line, f"{var}[{index_expr}]"))

    if not hits:
        return []

    hits.sort(key=lambda pair: pair[0])
    evidence = [EvidenceRef(fn.file, ln, _snippet(ir.files, fn.file, ln)) for ln, _ in hits[:3]]
    return [
        AuditFinding(
            id="",
            rule_id="SOL-030",
            title=f"Unchecked `instruction_data` indexing (`{hits[0][1]}`) in `{fn.name}`",
            severity="high",
            category="Denial of Service / Unchecked Slice Indexing",
            confidence="high",
            source="static_analyzer",
            summary=(
                f"Native handler `{fn.name}` directly indexes `{hits[0][1]}` ({len(hits)} unchecked site(s)) "
                f"without a preceding `.len()`, `.split_first()`, or `.get()` bounds check."
            ),
            root_cause=(
                "Direct Rust slice indexing (`data[0]`, `data[1..9]`) panics and aborts the BPF VM on short "
                "or malformed instruction payloads instead of returning `ProgramError::InvalidInstructionData`."
            ),
            attack_scenario=(
                "Passing an empty or truncated instruction payload triggers an unrecoverable panic DoS and "
                "produces opaque transaction failures instead of deterministic error handling."
            ),
            recommendation=(
                "Use `let (&tag, rest) = instruction_data.split_first().ok_or(ProgramError::InvalidInstructionData)?;`, "
                "`.get(...)`, or an explicit `if instruction_data.len() < EXPECTED_LEN { return Err(...); }` check before indexing."
            ),
            fv_recommendation="patch_only",
            fv_rationale="Validate instruction byte length explicitly with checked slice accessors at entrypoint decoding.",
            evidence=evidence,
        )
    ]


def _check_unsafe_unchecked_borrow_and_cast(
    ir: ProgramIR,
    fn: FunctionItem,
    accounts: Sequence[UnpackedAccount],
    aliases: Dict[str, List[str]],
) -> List[AuditFinding]:
    """SOL-031: Unsafe Pinocchio/native unchecked mutable borrow aliasing or unguarded raw-data cast."""
    body = fn.masked_body
    findings: List[AuditFinding] = []

    # Build alias -> canonical account map
    alias_to_acc: Dict[str, str] = {}
    for acc in accounts:
        alias_to_acc[acc.name] = acc.name
        for al in aliases.get(acc.name, []):
            alias_to_acc[al] = acc.name

    # Sub-case A: `borrow_mut_data_unchecked` / `borrow_mut_lamports_unchecked` / `borrow_mut_unchecked`
    # when multiple accounts are borrowed without a `.key() !=` / `.address() !=` aliasing guard.
    unchecked_mut: Dict[str, Tuple[int, str]] = {}
    for m in UNCHECKED_MUT_BORROW_RE.finditer(body):
        raw_name = m.group(1)
        canon = alias_to_acc.get(raw_name, raw_name)
        if canon not in unchecked_mut:
            unchecked_mut[canon] = (_body_line(fn, m.start()), m.group(2))

    if unchecked_mut:
        all_borrowed: Dict[str, int] = {}
        for m in ANY_ACCOUNT_BORROW_RE.finditer(body):
            raw_name = m.group(1)
            canon = alias_to_acc.get(raw_name, raw_name)
            if canon not in all_borrowed:
                all_borrowed[canon] = _body_line(fn, m.start())

        borrowed_names = list(all_borrowed.keys())
        reported_pairs: Set[Tuple[str, str]] = set()
        for a_name, (a_line, method_name) in unchecked_mut.items():
            for b_name in borrowed_names:
                if b_name == a_name:
                    continue
                pair = (a_name, b_name) if a_name < b_name else (b_name, a_name)
                if pair in reported_pairs:
                    continue
                if _has_aliasing_guard(a_name, b_name, aliases, body):
                    continue
                reported_pairs.add(pair)
                b_line = all_borrowed[b_name]
                evidence = [EvidenceRef(fn.file, a_line, _snippet(ir.files, fn.file, a_line))]
                if b_line != a_line:
                    evidence.append(EvidenceRef(fn.file, b_line, _snippet(ir.files, fn.file, b_line)))
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="SOL-031",
                        title=(
                            f"Unsafe unchecked mutable borrow (`{method_name}`) on `{a_name}` and `{b_name}` "
                            f"without aliasing guard in `{fn.name}`"
                        ),
                        severity="high",
                        category="Memory Safety / Account Aliasing",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"Handler `{fn.name}` uses `{method_name}()` across multiple borrowed accounts "
                            f"(`{a_name}`, `{b_name}`) without verifying `{a_name}.key() != {b_name}.key()`."
                        ),
                        root_cause=(
                            "Pinocchio/native `borrow_mut_*_unchecked()` bypasses runtime borrow tracking. "
                            "If the caller supplies the same account pubkey for both accounts, Rust creates "
                            "simultaneous aliasing `&mut` references (undefined behavior and state corruption)."
                        ),
                        attack_scenario=(
                            f"An attacker passes the same account for both `{a_name}` and `{b_name}` (self-transfer "
                            f"aliasing), causing aliased mutable slices and balance duplication or memory corruption."
                        ),
                        recommendation=(
                            f"Enforce `if {a_name}.key() == {b_name}.key() {{ return Err(ProgramError::InvalidArgument); }}` "
                            f"(or compare `.address()` / use safe `try_borrow_mut_data()`) before calling `{method_name}()`."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale=(
                            "Guard distinct account keys in Rust, then prove balance conservation under "
                            "distinct-account preconditions in Lean 4."
                        ),
                        evidence=evidence,
                    )
                )

    # Sub-case B: Unsafe `transmute` or raw-pointer cast without preceding length/size check
    for m in UNSAFE_RAW_CAST_RE.finditer(body):
        prefix = body[: m.start()]
        if re.search(r"\.(?:len|data_len)\s*\(\s*\)|\bsize_of\s*::\s*<", prefix):
            continue
        cast_line = _body_line(fn, m.start())
        findings.append(
            AuditFinding(
                id="",
                rule_id="SOL-031",
                title=f"Unsafe raw-data cast without length check in `{fn.name}`",
                severity="high",
                category="Memory Safety / Unsafe Cast",
                confidence="high",
                source="static_analyzer",
                summary=(
                    f"Handler `{fn.name}` performs an unsafe raw cast/transmute without verifying "
                    f"account buffer length against the target type size."
                ),
                root_cause=(
                    "Reinterpreting raw account bytes via `transmute` or pointer casts without checking "
                    "`data.len() >= core::mem::size_of::<T>()` causes out-of-bounds memory access or UB."
                ),
                attack_scenario=(
                    "An attacker supplies a shorter or unaligned account buffer to trigger out-of-bounds reads/writes "
                    "or undefined behavior inside the Solana VM."
                ),
                recommendation=(
                    "Verify `data.len() >= core::mem::size_of::<T>()` and alignment before casting, or prefer "
                    "safe `bytemuck::try_from_bytes` / `try_from_bytes_mut`."
                ),
                fv_recommendation="patch_only",
                fv_rationale="Replace unchecked raw pointer casts with length- and alignment-checked deserialization in Rust.",
                evidence=[EvidenceRef(fn.file, cast_line, _snippet(ir.files, fn.file, cast_line))],
            )
        )
        break

    return findings


# ---------------------------------------------------------------------------
# Public Entrypoint
# ---------------------------------------------------------------------------


def analyze_native_solana(ir: ProgramIR) -> Tuple[List[AuditFinding], Dict[str, Any]]:
    """Detect Solana Rust framework (Anchor / native Solana / Pinocchio / mixed / rust)
    and run native Solana & Pinocchio vulnerability detectors (SOL-026..SOL-031).
    """
    test_ranges = _test_line_ranges(ir.masked_files)
    entrypoint_names = _entrypoint_fn_names(ir.masked_files)
    framework, uses_pinocchio, uses_native_solana = _detect_framework(ir, test_ranges, entrypoint_names)

    native_entrypoints: List[Dict[str, Any]] = []
    findings: List[AuditFinding] = []

    if uses_pinocchio or uses_native_solana:
        for fn in ir.functions:
            if not _is_native_handler(fn, entrypoint_names, test_ranges):
                continue
            unpacked = _extract_unpacked_accounts(fn)
            acc_names = [a.name for a in unpacked]
            native_entrypoints.append(
                {
                    "name": fn.name,
                    "file": fn.file,
                    "line": fn.start_line,
                    "accounts_unpacked": acc_names,
                }
            )
            aliases = _account_local_aliases(fn.masked_body, acc_names)
            data_vars = _account_data_vars(fn.masked_body, acc_names)

            findings.extend(_check_native_missing_signer(ir, fn, unpacked, aliases))
            findings.extend(_check_native_missing_owner(ir, fn, unpacked, aliases, data_vars))
            findings.extend(_check_native_missing_writable(ir, fn, unpacked, aliases))
            findings.extend(_check_native_missing_discriminator(ir, fn, unpacked, aliases, data_vars))
            findings.extend(_check_unchecked_instruction_data_indexing(ir, fn))
            findings.extend(_check_unsafe_unchecked_borrow_and_cast(ir, fn, unpacked, aliases))

    native_entrypoints.sort(key=lambda ep: (ep["file"], ep["line"], ep["name"]))
    findings.sort(
        key=lambda f: (
            SEVERITY_ORDER.get(f.severity, 9),
            f.rule_id,
            f.evidence[0].file if f.evidence else "",
            f.evidence[0].line if f.evidence else 0,
            f.title,
        )
    )
    for idx, finding in enumerate(findings, 1):
        finding.id = f"LC-{idx:03d}"

    native_summary: Dict[str, Any] = {
        "framework": framework,
        "uses_pinocchio": uses_pinocchio,
        "uses_native_solana": uses_native_solana,
        "native_entrypoints": native_entrypoints,
    }
    return findings, native_summary
