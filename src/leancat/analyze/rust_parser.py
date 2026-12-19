"""Zero-dependency, comment-aware Rust & Anchor structural parser for Solana Program IR."""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import PurePosixPath
from typing import Dict, List, Optional, Tuple


@dataclass
class AccountField:
    name: str
    raw_type: str
    wrapper_type: str  # Account, Signer, AccountInfo, UncheckedAccount, Program, SystemAccount, ...
    inner_type: Optional[str]
    line: int
    raw_attrs: List[str] = field(default_factory=list)
    is_mut: bool = False
    is_signer: bool = False
    is_init: bool = False
    is_init_if_needed: bool = False
    has_one: List[str] = field(default_factory=list)
    has_seeds: bool = False
    has_bump: bool = False
    has_close: bool = False
    has_realloc: bool = False
    has_address: bool = False
    has_owner: bool = False
    constraints: List[str] = field(default_factory=list)
    has_check_comment: bool = False


@dataclass
class AccountsStruct:
    name: str
    file: str
    start_line: int
    end_line: int
    fields: List[AccountField] = field(default_factory=list)


@dataclass
class StateField:
    name: str
    raw_type: str
    line: int


@dataclass
class StateStruct:
    name: str
    file: str
    start_line: int
    end_line: int
    fields: List[StateField] = field(default_factory=list)
    is_zero_copy: bool = False


@dataclass
class FunctionItem:
    name: str
    file: str
    start_line: int
    end_line: int
    params: str
    return_type: str
    body: str
    masked_body: str
    is_instruction: bool = False
    context_struct: Optional[str] = None
    is_pure_math: bool = False
    body_start_line: int = 0


@dataclass
class ErrorEnum:
    name: str
    file: str
    line: int
    variants: List[str] = field(default_factory=list)


@dataclass
class CargoSummary:
    file: str
    has_release_overflow_checks: bool
    has_release_section: bool
    uses_anchor: bool
    uses_solana_program: bool
    uses_token_2022: bool
    release_line: int = 1
    package_name: Optional[str] = None
    crate_dir: str = ""
    is_workspace_root: bool = False
    is_virtual_workspace: bool = False
    has_cdylib: bool = False
    is_bin_crate: bool = False
    is_cli_or_client_crate: bool = False
    is_program_crate: bool = False
    crate_kind: str = "unknown"  # "program" | "library" | "cli_client" | "workspace_root" | "unknown"
    inherited_release_profile: bool = False


@dataclass
class ProgramIR:
    """Structured Solana/Anchor Program Intermediate Representation."""

    files: Dict[str, str] = field(default_factory=dict)
    masked_files: Dict[str, str] = field(default_factory=dict)
    accounts_structs: Dict[str, AccountsStruct] = field(default_factory=dict)
    state_structs: Dict[str, StateStruct] = field(default_factory=dict)
    instructions: List[FunctionItem] = field(default_factory=list)
    functions: List[FunctionItem] = field(default_factory=list)
    error_enums: List[ErrorEnum] = field(default_factory=list)
    cargo_summaries: List[CargoSummary] = field(default_factory=list)
    uses_anchor: bool = False
    lean_ir: Optional[object] = None
    file_crate_kinds: Dict[str, str] = field(default_factory=dict)
    program_files: List[str] = field(default_factory=list)
    library_files: List[str] = field(default_factory=list)

    def summary_dict(self) -> Dict[str, object]:
        return {
            "uses_anchor": self.uses_anchor,
            "rust_file_count": len(self.files),
            "instructions": [
                {
                    "name": fn.name,
                    "file": fn.file,
                    "lines": [fn.start_line, fn.end_line],
                    "context": fn.context_struct,
                    "params": fn.params,
                }
                for fn in self.instructions
            ],
            "accounts_structs": [
                {
                    "name": s.name,
                    "file": s.file,
                    "lines": [s.start_line, s.end_line],
                    "fields": [
                        {
                            "name": f.name,
                            "type": f.raw_type,
                            "mut": f.is_mut,
                            "signer": f.is_signer,
                            "has_one": f.has_one,
                            "seeds": f.has_seeds,
                            "bump": f.has_bump,
                            "constraints": f.constraints,
                        }
                        for f in s.fields
                    ],
                }
                for s in self.accounts_structs.values()
            ],
            "state_structs": [
                {
                    "name": s.name,
                    "file": s.file,
                    "lines": [s.start_line, s.end_line],
                    "fields": [{"name": f.name, "type": f.raw_type} for f in s.fields],
                }
                for s in self.state_structs.values()
            ],
            "pure_math_functions": [
                {"name": fn.name, "file": fn.file, "lines": [fn.start_line, fn.end_line]}
                for fn in self.functions
                if fn.is_pure_math
            ],
        }


def mask_rust_code(source: str) -> str:
    """Replace Rust comments and string/char literals with spaces while preserving newlines."""
    out: List[str] = []
    n = len(source)
    i = 0
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        # Line comment
        if ch == "/" and nxt == "/":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Nested block comment
        if ch == "/" and nxt == "*":
            depth = 1
            out.extend([" ", " "])
            i += 2
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "*":
                    depth += 1
                    out.extend([" ", " "])
                    i += 2
                elif source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    out.extend([" ", " "])
                    i += 2
                else:
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
            continue

        # Raw string r#"..."#, br#"..."#, or cr#"..."# (only outside an identifier)
        prev_is_ident = i > 0 and (source[i - 1].isalnum() or source[i - 1] == "_")
        if not prev_is_ident and (ch == "r" or (ch in ("b", "c") and nxt == "r")):
            j = i + (2 if ch in ("b", "c") else 1)
            hashes = 0
            while j < n and source[j] == "#":
                hashes += 1
                j += 1
            if j < n and source[j] == '"':
                while i <= j:
                    out.append(" ")
                    i += 1
                end_seq = '"' + ("#" * hashes)
                while i < n:
                    if source.startswith(end_seq, i):
                        for _ in end_seq:
                            out.append(" ")
                        i += len(end_seq)
                        break
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
                continue

        # Normal string literal
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = source[i]
                if c == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if source[i + 1] == "\n" else " ")
                    i += 2
                    continue
                out.append("\n" if c == "\n" else " ")
                i += 1
                if c == '"':
                    break
            continue

        # Character literal (avoid lifetimes like 'info or 'a)
        if ch == "'" and i + 2 < n:
            if source[i + 1] == "\\" and i + 3 < n:
                end_idx = source.find("'", i + 2)
                if end_idx != -1 and end_idx - i <= 12 and "\n" not in source[i:end_idx]:
                    out.extend([" "] * (end_idx - i + 1))
                    i = end_idx + 1
                    continue
            elif source[i + 2] == "'" and source[i + 1] != "\n":
                out.extend([" ", " ", " "])
                i += 3
                continue

        out.append(ch)
        i += 1
    return "".join(out)


_TEST_FN_ATTR_RE = re.compile(
    r"^(?:[A-Za-z_][A-Za-z0-9_]*::)*(?:test|bench|rstest|test_case|proptest|quickcheck)(?:\(.*\))?$"
)
_DECL_ITEM_KEYWORDS = frozenset({
    "mod",
    "fn",
    "struct",
    "enum",
    "trait",
    "impl",
    "use",
    "const",
    "static",
    "type",
    "extern",
    "union",
    "macro_rules",
})


def _is_test_only_cfg(inner: str) -> bool:
    """Return True for cfg(test) and cfg(all(..., test, ...)), False for cfg(not(test)) / cfg(any(...)) / cfg_attr."""
    compact = "".join(inner.split())
    if compact == "cfg(test)":
        return True
    if compact.startswith("cfg(all(") and compact.endswith("))"):
        all_inner = compact[len("cfg(all(") : -2]
        args = _split_top_level(all_inner, ",", include_angles=False)
        return "test" in args
    return False


def _is_test_only_outer_attr(attr_text: str) -> bool:
    if not (attr_text.startswith("#[") and attr_text.endswith("]")):
        return False
    inner = attr_text[2:-1].strip()
    if _is_test_only_cfg(inner):
        return True
    compact = "".join(inner.split())
    return bool(_TEST_FN_ATTR_RE.match(compact))


def _is_test_only_inner_attr(attr_text: str) -> bool:
    if not (attr_text.startswith("#![") and attr_text.endswith("]")):
        return False
    return _is_test_only_cfg(attr_text[3:-1].strip())


def _blank_span(chars: List[str], start: int, end: int) -> None:
    for idx in range(max(0, start), min(len(chars), end)):
        if chars[idx] != "\n":
            chars[idx] = " "


def strip_rust_test_blocks(masked: str) -> str:
    """Mask #[cfg(test)], #![cfg(test)], and #[test] items with spaces while preserving newlines/line numbers."""
    n = len(masked)
    chars = list(masked)
    brace_stack: List[int] = []
    i = 0
    while i < n:
        # Inner attribute #![...]
        if masked[i : i + 3] == "#![":
            close_b = _find_matching(masked, i + 2, "[", "]")
            if close_b == -1:
                i += 3
                continue
            if _is_test_only_inner_attr(masked[i : close_b + 1]):
                if not brace_stack:
                    _blank_span(chars, 0, n)
                    return "".join(chars)
                enclosing_open = brace_stack[-1]
                enclosing_close = _find_matching(masked, enclosing_open, "{", "}")
                if enclosing_close != -1:
                    _blank_span(chars, i, enclosing_close)
                    i = enclosing_close
                    continue
            i = close_b + 1
            continue

        # Outer attribute #[...]
        if masked[i : i + 2] == "#[":
            close_b = _find_matching(masked, i + 1, "[", "]")
            if close_b == -1:
                i += 2
                continue
            if _is_test_only_outer_attr(masked[i : close_b + 1]):
                _, group_start = _leading_attributes(masked, i)
                # Advance past any following contiguous attributes on the same item
                scan = close_b + 1
                while scan < n:
                    while scan < n and masked[scan].isspace():
                        scan += 1
                    if masked[scan : scan + 2] == "#[":
                        nxt_close = _find_matching(masked, scan + 1, "[", "]")
                        if nxt_close == -1:
                            break
                        scan = nxt_close + 1
                    else:
                        break
                kw_m = re.match(
                    r"(?:pub(?:\s*\([^)]*\))?\s+)?(?:default\s+)?(?:const\s+)?(?:async\s+)?(?:unsafe\s+)?(?:extern\s+)?([A-Za-z_][A-Za-z0-9_]*)\b",
                    masked[scan:],
                )
                kw = kw_m.group(1) if kw_m else ""
                is_macro_call = bool(
                    re.match(r"(?:[A-Za-z_][A-Za-z0-9_]*::)*[A-Za-z_][A-Za-z0-9_]*\s*!", masked[scan:])
                )
                is_decl_item = kw in _DECL_ITEM_KEYWORDS or is_macro_call
                p_depth = 0
                b_depth = 0
                p = scan
                item_end = scan
                while p < n:
                    ch = masked[p]
                    if ch == "(":
                        p_depth += 1
                    elif ch == ")":
                        p_depth = max(0, p_depth - 1)
                    elif ch == "[":
                        b_depth += 1
                    elif ch == "]":
                        b_depth = max(0, b_depth - 1)
                    elif p_depth == 0 and b_depth == 0:
                        if ch == "{":
                            end_brace = _find_matching(masked, p, "{", "}")
                            if end_brace == -1:
                                item_end = n
                                break
                            if kw == "use":
                                p = end_brace + 1
                                continue
                            item_end = end_brace + 1
                            if kw in {"const", "static", "let", "type"}:
                                tail = item_end
                                while tail < n and masked[tail].isspace():
                                    tail += 1
                                if tail < n and masked[tail] == ";":
                                    item_end = tail + 1
                            break
                        if ch == ";":
                            item_end = p + 1
                            break
                        if ch == "," and not is_decl_item:
                            item_end = p + 1
                            break
                        if ch == "}":
                            # Stop before enclosing block's closing brace
                            item_end = p
                            break
                    p += 1
                else:
                    item_end = n
                _blank_span(chars, group_start, item_end)
                i = max(item_end, close_b + 1)
                continue
            i = close_b + 1
            continue

        if masked[i] == "{":
            brace_stack.append(i)
        elif masked[i] == "}" and brace_stack:
            brace_stack.pop()
        i += 1
    return "".join(chars)


def _line_of_offset(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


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


def _split_top_level(text: str, sep: str = ",", *, include_angles: bool = True) -> List[str]:
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    opens = "([{<" if include_angles else "([{"
    closes = ")]}>" if include_angles else ")]}"
    for ch in text:
        if ch in opens:
            depth += 1
            cur.append(ch)
        elif ch in closes:
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == sep and depth == 0:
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


def _leading_attributes(masked: str, item_start: int) -> Tuple[List[str], int]:
    """Collect contiguous #[...] attributes immediately preceding an item."""
    attrs: List[str] = []
    pos = item_start
    while pos > 0:
        # Walk backwards over whitespace
        j = pos - 1
        while j >= 0 and masked[j].isspace():
            j -= 1
        if j < 0 or masked[j] != "]":
            break
        # Find matching '['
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
    return attrs, pos


def _parse_account_attrs(masked_attrs: List[str], field_obj: AccountField) -> None:
    for attr in masked_attrs:
        m = re.match(r"#\[\s*account\s*\((.*)\)\s*\]$", attr, re.DOTALL)
        if not m:
            continue
        inner = m.group(1)
        for token in _split_top_level(inner, ",", include_angles=False):
            tok = token.strip()
            if tok == "mut":
                field_obj.is_mut = True
            elif tok == "signer":
                field_obj.is_signer = True
            elif tok == "init":
                field_obj.is_init = True
                field_obj.is_mut = True
            elif tok == "init_if_needed":
                field_obj.is_init_if_needed = True
                field_obj.is_mut = True
            elif tok.startswith("has_one"):
                eq = tok.split("=", 1)
                if len(eq) == 2:
                    target = eq[1].split("@", 1)[0].strip()
                    field_obj.has_one.append(target)
            elif tok.startswith("seeds"):
                field_obj.has_seeds = True
            elif tok == "bump" or tok.startswith("bump"):
                field_obj.has_bump = True
            elif tok.startswith("close"):
                field_obj.has_close = True
            elif tok.startswith("realloc"):
                field_obj.has_realloc = True
            elif tok.startswith("address"):
                field_obj.has_address = True
            elif tok.startswith("owner"):
                field_obj.has_owner = True
            elif tok.startswith("constraint"):
                eq = tok.split("=", 1)
                if len(eq) == 2:
                    field_obj.constraints.append(eq[1].strip())


def _classify_account_type(raw_type: str) -> Tuple[str, Optional[str]]:
    cleaned = " ".join(raw_type.split()).rstrip(",").strip()
    # Unwrap arbitrary nesting of Option<...> and Box<...> (including path-qualified wrappers)
    while True:
        wm = re.match(r"^(?:[A-Za-z0-9_]+::)*(?:Option|Box)\s*<(.+)>$", cleaned)
        if not wm:
            break
        lt_idx = cleaned.find("<")
        if _find_matching(cleaned, lt_idx, "<", ">") != len(cleaned) - 1:
            break
        cleaned = wm.group(1).strip().rstrip(",").strip()
    m = re.match(r"(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)\s*(?:<(.+)>)?$", cleaned)
    if not m:
        return cleaned, None
    base = m.group(1)
    generics = m.group(2)
    inner = None
    if generics:
        parts = [
            p.strip()
            for p in _split_top_level(generics, ",", include_angles=True)
            if not p.strip().startswith("'")
        ]
        if parts:
            inner_raw = parts[-1].rstrip(",").strip()
            m_inner = re.match(r"^(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)(?:<.*>)?$", inner_raw)
            inner = m_inner.group(1) if m_inner else inner_raw
    return base, inner


def _parse_accounts_fields(
    source: str, masked: str, body_start: int, body_end: int
) -> List[AccountField]:
    fields: List[AccountField] = []
    pos = body_start + 1
    prev_field_end = body_start + 1
    while pos < body_end:
        while pos < body_end and masked[pos].isspace():
            pos += 1
        if pos >= body_end:
            break
        raw_attrs: List[str] = []
        masked_attrs: List[str] = []
        while pos < body_end and masked[pos : pos + 2] == "#[":
            close_b = _find_matching(masked, pos + 1, "[", "]")
            if close_b == -1 or close_b >= body_end:
                break
            raw_attrs.append(source[pos : close_b + 1])
            masked_attrs.append(masked[pos : close_b + 1])
            pos = close_b + 1
            while pos < body_end and masked[pos].isspace():
                pos += 1
        # Parse field: [pub[(...)]] name : Type [,]
        m = re.match(
            r"(?:pub(?:\s*\([^)]*\))?\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:\s*",
            masked[pos:body_end],
        )
        if not m:
            # Skip to next comma or newline
            nxt_comma = masked.find(",", pos, body_end)
            if nxt_comma == -1:
                break
            pos = nxt_comma + 1
            prev_field_end = pos
            continue
        fname = m.group(1)
        fline = _line_of_offset(source, pos)
        type_start = pos + m.end()
        # Scan until top-level comma or end of struct
        depth = 0
        t_end = type_start
        while t_end < body_end:
            c = masked[t_end]
            if c in "<([{":
                depth += 1
            elif c in ">)]}":
                depth = max(0, depth - 1)
            elif c == "," and depth == 0:
                break
            t_end += 1
        raw_type = " ".join(masked[type_start:t_end].split())
        wrapper, inner = _classify_account_type(raw_type)

        # Check this field's full leading trivia (comments + attributes) for /// CHECK:
        # Exclude any trailing comment on the previous field's comma line.
        trivia_start = prev_field_end
        if prev_field_end > body_start + 1:
            nl_idx = source.find("\n", prev_field_end, pos)
            if nl_idx != -1:
                trivia_start = nl_idx + 1
        check_window = source[trivia_start:pos]
        has_check = bool(re.search(r"///\s*CHECK\s*:", check_window, re.IGNORECASE))

        af = AccountField(
            name=fname,
            raw_type=raw_type,
            wrapper_type=wrapper,
            inner_type=inner,
            line=fline,
            raw_attrs=raw_attrs,
            is_signer=(wrapper == "Signer"),
            has_check_comment=has_check,
        )
        _parse_account_attrs(masked_attrs, af)
        fields.append(af)
        pos = t_end + 1
        prev_field_end = pos
    return fields


def _parse_state_fields(source: str, masked: str, body_start: int, body_end: int) -> List[StateField]:
    fields: List[StateField] = []
    pos = body_start + 1
    while pos < body_end:
        while pos < body_end and masked[pos].isspace():
            pos += 1
        if pos >= body_end:
            break
        while pos < body_end and masked[pos : pos + 2] == "#[":
            close_b = _find_matching(masked, pos + 1, "[", "]")
            if close_b == -1 or close_b >= body_end:
                break
            pos = close_b + 1
            while pos < body_end and masked[pos].isspace():
                pos += 1
        m = re.match(
            r"(?:pub(?:\s*\([^)]*\))?\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:\s*",
            masked[pos:body_end],
        )
        if not m:
            nxt_comma = masked.find(",", pos, body_end)
            if nxt_comma == -1:
                break
            pos = nxt_comma + 1
            continue
        fname = m.group(1)
        fline = _line_of_offset(source, pos)
        type_start = pos + m.end()
        depth = 0
        t_end = type_start
        while t_end < body_end:
            c = masked[t_end]
            if c in "<([{":
                depth += 1
            elif c in ">)]}":
                depth = max(0, depth - 1)
            elif c == "," and depth == 0:
                break
            t_end += 1
        raw_type = " ".join(masked[type_start:t_end].split())
        if raw_type:
            fields.append(StateField(name=fname, raw_type=raw_type, line=fline))
        pos = t_end + 1
    return fields


INT_TYPES = {"u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool"}


def _looks_like_pure_math(params: str, return_type: str, masked_body: str) -> bool:
    if "Context<" in params or "AccountInfo" in params or "Account<" in params:
        return False
    if "invoke" in masked_body or "CpiContext" in masked_body:
        return False
    has_numeric_param = any(re.search(rf"\b{t}\b", params) for t in INT_TYPES)
    has_numeric_ret = any(re.search(rf"\b{t}\b", return_type) for t in INT_TYPES)
    has_math_ops = bool(
        re.search(r"checked_(?:add|sub|mul|div)|saturating_|[+\-*/]", masked_body)
    )
    return has_numeric_param and has_numeric_ret and has_math_ops


_CLI_CLIENT_DEPS = frozenset({
    "solana-client",
    "solana-rpc-client",
    "solana-rpc-client-api",
    "solana-cli-config",
    "solana-clap-utils",
    "solana-clap-v3-utils",
    "anchor-client",
    "clap",
    "dialoguer",
    "indicatif",
})

_ONCHAIN_PROGRAM_CODE_RE = re.compile(
    r"#\[\s*(?:[A-Za-z0-9_]+::)*program\s*\]"
    r"|(?<![A-Za-z0-9_])(?:[A-Za-z0-9_]+::)*(?:program_entrypoint|lazy_program_entrypoint|entrypoint)!\s*\(\s*[A-Za-z_][A-Za-z0-9_]*"
)


def parse_cargo_toml(relpath: str, content: str) -> CargoSummary:
    lines = content.splitlines()
    section = ""
    has_workspace = False
    has_package = False
    package_name: Optional[str] = None
    has_release_section = False
    has_overflow_checks = False
    release_line = 1
    has_cdylib = False
    is_bin_crate = False
    in_crate_type_list = False
    dep_names: set = set()

    for idx, line in enumerate(lines, 1):
        stripped = line.split("#", 1)[0].strip()
        if not stripped:
            continue
        if stripped.startswith("[") and stripped.endswith("]"):
            is_array_table = stripped.startswith("[[") and stripped.endswith("]]")
            section = stripped[2:-2].strip() if is_array_table else stripped[1:-1].strip()
            in_crate_type_list = False
            if section == "workspace" or section.startswith("workspace."):
                has_workspace = True
            elif section == "package":
                has_package = True
            elif section == "bin" and is_array_table:
                is_bin_crate = True
            elif section == "profile.release":
                has_release_section = True
                release_line = idx
            elif section.startswith("dependencies."):
                dep_key = section.split(".", 1)[1].strip().strip("\"'")
                if dep_key:
                    dep_names.add(dep_key)
            continue

        if section == "profile.release":
            if re.match(r"overflow-checks\s*=\s*true\b", stripped):
                has_overflow_checks = True
            continue

        if section == "package" and package_name is None:
            m_name = re.match(r'^name\s*=\s*["\']([^"\']+)["\']', stripped)
            if m_name:
                package_name = m_name.group(1)
            continue

        if section == "lib":
            if re.match(r"^crate-type\s*=", stripped):
                if re.search(r'["\']cdylib["\']', stripped):
                    has_cdylib = True
                if "[" in stripped and "]" not in stripped:
                    in_crate_type_list = True
            elif in_crate_type_list:
                if re.search(r'["\']cdylib["\']', stripped):
                    has_cdylib = True
                if "]" in stripped:
                    in_crate_type_list = False
            continue

        is_runtime_dep_section = (
            section == "dependencies"
            or (
                section.endswith(".dependencies")
                and not section.startswith("dev-dependencies")
                and not section.endswith(".dev-dependencies")
                and not section.startswith("build-dependencies")
                and not section.endswith(".build-dependencies")
                and not section.startswith("workspace.")
            )
        )
        if is_runtime_dep_section and "=" in stripped:
            dep_key = stripped.split("=", 1)[0].strip().strip("\"'")
            if dep_key:
                dep_names.add(dep_key)
            m_pkg = re.search(r'\bpackage\s*=\s*["\']([^"\']+)["\']', stripped)
            if m_pkg:
                dep_names.add(m_pkg.group(1))

    is_virtual_workspace = has_workspace and not has_package
    crate_dir = PurePosixPath(relpath).parent.as_posix()
    if crate_dir == ".":
        crate_dir = ""

    uses_anchor = "anchor-lang" in dep_names or "anchor_lang" in dep_names
    uses_solana_program = bool(
        dep_names
        & {
            "solana-program",
            "solana_program",
            "solana-program-entrypoint",
            "solana_program_entrypoint",
        }
    )
    uses_token_2022 = any(
        d.startswith(("spl-token-2022", "spl_token_2022", "pinocchio-token-2022", "token-2022"))
        or "token_2022" in d
        for d in dep_names
    )
    is_cli_or_client = bool(dep_names & _CLI_CLIENT_DEPS) or (
        is_bin_crate and not has_cdylib and not uses_anchor
    )

    if is_virtual_workspace:
        crate_kind = "workspace_root"
        is_program_crate = False
    elif is_cli_or_client and not has_cdylib and not uses_anchor:
        crate_kind = "cli_client"
        is_program_crate = False
    elif has_cdylib or uses_anchor or bool(
        dep_names & {"solana-program-entrypoint", "solana_program_entrypoint"}
    ):
        crate_kind = "program"
        is_program_crate = True
    else:
        crate_kind = "library"
        is_program_crate = False

    return CargoSummary(
        file=relpath,
        has_release_overflow_checks=has_overflow_checks,
        has_release_section=has_release_section,
        uses_anchor=uses_anchor,
        uses_solana_program=uses_solana_program,
        uses_token_2022=uses_token_2022,
        release_line=release_line,
        package_name=package_name,
        crate_dir=crate_dir,
        is_workspace_root=has_workspace,
        is_virtual_workspace=is_virtual_workspace,
        has_cdylib=has_cdylib,
        is_bin_crate=is_bin_crate,
        is_cli_or_client_crate=is_cli_or_client,
        is_program_crate=is_program_crate,
        crate_kind=crate_kind,
    )


def _match_enclosing_crate(
    relpath: str, summaries: List[CargoSummary]
) -> Optional[CargoSummary]:
    """Return the most-specific non-virtual CargoSummary owning relpath."""
    best: Optional[CargoSummary] = None
    best_len = -1
    for summary in summaries:
        if summary.is_virtual_workspace:
            continue
        cdir = summary.crate_dir
        if cdir == "":
            if best_len < 0:
                best = summary
                best_len = 0
        elif relpath == cdir or relpath.startswith(cdir + "/"):
            if len(cdir) > best_len:
                best = summary
                best_len = len(cdir)
    return best


def _propagate_workspace_profiles(
    summaries: List[CargoSummary],
    ancestor_workspace: Optional[CargoSummary] = None,
) -> None:
    """Propagate [profile.release] from workspace root Cargo.toml to member crate manifests."""
    ws_roots = [s for s in summaries if s.is_workspace_root]
    for summary in summaries:
        if summary.is_virtual_workspace:
            continue
        if summary.has_release_overflow_checks:
            continue
        best_ws: Optional[CargoSummary] = None
        best_len = -1
        for ws in ws_roots:
            if ws.file == summary.file:
                continue
            wdir = ws.crate_dir
            if wdir == "" or summary.crate_dir == wdir or summary.crate_dir.startswith(wdir + "/"):
                if len(wdir) > best_len:
                    best_ws = ws
                    best_len = len(wdir)
        source_ws = best_ws or ancestor_workspace
        if source_ws is None:
            continue
        if source_ws.has_release_overflow_checks:
            summary.has_release_overflow_checks = True
            summary.has_release_section = True
            summary.inherited_release_profile = True
        elif source_ws.has_release_section and not summary.has_release_section:
            summary.has_release_section = True
            summary.inherited_release_profile = True


def parse_program_ir(
    rust_files: Dict[str, str],
    cargo_manifests: Optional[Dict[str, str]] = None,
) -> ProgramIR:
    """Parse all Rust source files and Cargo manifests into a Solana ProgramIR."""
    ir = ProgramIR()
    cargo_manifests = cargo_manifests or {}
    for cpath, ctext in sorted(cargo_manifests.items()):
        summary = parse_cargo_toml(cpath, ctext)
        ir.cargo_summaries.append(summary)
        if summary.uses_anchor:
            ir.uses_anchor = True

    ancestor_text = getattr(cargo_manifests, "ancestor_workspace_manifest", None)
    ancestor_summary = (
        parse_cargo_toml("__workspace__/Cargo.toml", ancestor_text)
        if isinstance(ancestor_text, str) and ancestor_text
        else None
    )
    _propagate_workspace_profiles(ir.cargo_summaries, ancestor_summary)

    for relpath, source in sorted(rust_files.items()):
        masked = strip_rust_test_blocks(mask_rust_code(source))
        ir.files[relpath] = source
        ir.masked_files[relpath] = masked
        if (
            "anchor_lang" in masked
            or re.search(r"#\[\s*(?:[A-Za-z0-9_]+::)*program\s*\]", masked)
            or re.search(r"#\[\s*derive\s*\([^)]*\bAccounts\b", masked)
        ):
            ir.uses_anchor = True

        # Find #[program] module ranges (including `pub mod` and `pub(crate) mod`)
        program_ranges: List[Tuple[int, int]] = []
        for m in re.finditer(
            r"\b(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+[A-Za-z_][A-Za-z0-9_]*\s*\{",
            masked,
        ):
            attrs, _ = _leading_attributes(masked, m.start())
            if any(re.search(r"#\[\s*(?:[A-Za-z0-9_]+::)*program\s*\]", a) for a in attrs):
                open_idx = masked.find("{", m.start())
                close_idx = _find_matching(masked, open_idx, "{", "}")
                if close_idx != -1:
                    program_ranges.append((open_idx, close_idx))

        # Parse structs (#[derive(Accounts)] and #[account])
        for m in re.finditer(
            r"\b(?:pub(?:\s*\([^)]*\))?\s+)?struct\s+([A-Za-z_][A-Za-z0-9_]*)\b[^{;]*\{",
            masked,
        ):
            sname = m.group(1)
            open_idx = m.end() - 1
            close_idx = _find_matching(masked, open_idx, "{", "}")
            if close_idx == -1:
                continue
            attrs, attr_start = _leading_attributes(masked, m.start())
            attr_blob = "\n".join(attrs)
            start_line = _line_of_offset(source, attr_start)
            end_line = _line_of_offset(source, close_idx)
            if re.search(r"derive\s*\([^)]*\bAccounts\b", attr_blob):
                fields = _parse_accounts_fields(source, masked, open_idx, close_idx)
                ir.accounts_structs[sname] = AccountsStruct(
                    name=sname,
                    file=relpath,
                    start_line=start_line,
                    end_line=end_line,
                    fields=fields,
                )
            elif any(
                re.match(r"^#\[\s*(?:[A-Za-z0-9_]+::)*account(?:\s*\(.*\))?\s*\]$", a.strip(), re.DOTALL)
                for a in attrs
            ):
                fields = _parse_state_fields(source, masked, open_idx, close_idx)
                ir.state_structs[sname] = StateStruct(
                    name=sname,
                    file=relpath,
                    start_line=start_line,
                    end_line=end_line,
                    fields=fields,
                    is_zero_copy="zero_copy" in attr_blob,
                )

        # Parse #[error_code] enums
        for m in re.finditer(
            r"\b(?:pub(?:\s*\([^)]*\))?\s+)?enum\s+([A-Za-z_][A-Za-z0-9_]*)\b[^{;]*\{",
            masked,
        ):
            ename = m.group(1)
            open_idx = m.end() - 1
            close_idx = _find_matching(masked, open_idx, "{", "}")
            if close_idx == -1:
                continue
            attrs, _ = _leading_attributes(masked, m.start())
            if any("error_code" in a for a in attrs):
                body = masked[open_idx + 1 : close_idx]
                variants = re.findall(r"\b([A-Z][A-Za-z0-9_]*)\b", body)
                ir.error_enums.append(
                    ErrorEnum(
                        name=ename,
                        file=relpath,
                        line=_line_of_offset(source, m.start()),
                        variants=variants,
                    )
                )

        # Parse functions (instructions + helpers), supporting nested generics and qualifiers
        for m in re.finditer(
            r"\b(?:pub(?:\s*\([^)]*\))?\s+)?(?:default\s+)?(?:const\s+)?(?:async\s+)?(?:unsafe\s+)?(?:extern\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\b",
            masked,
        ):
            fname = m.group(1)
            cursor = m.end()
            while cursor < len(masked) and masked[cursor].isspace():
                cursor += 1
            if cursor < len(masked) and masked[cursor] == "<":
                gt_idx = _find_matching(masked, cursor, "<", ">")
                if gt_idx == -1:
                    continue
                cursor = gt_idx + 1
                while cursor < len(masked) and masked[cursor].isspace():
                    cursor += 1
            if cursor >= len(masked) or masked[cursor] != "(":
                continue
            paren_open = cursor
            paren_close = _find_matching(masked, paren_open, "(", ")")
            if paren_close == -1:
                continue
            # Scan to body '{' (skip trait method declarations ending in ';', respecting ()/[])
            scan = paren_close + 1
            brace_open = -1
            p_depth = 0
            b_depth = 0
            while scan < len(masked):
                c = masked[scan]
                if c == "(":
                    p_depth += 1
                elif c == ")":
                    p_depth = max(0, p_depth - 1)
                elif c == "[":
                    b_depth += 1
                elif c == "]":
                    b_depth = max(0, b_depth - 1)
                elif p_depth == 0 and b_depth == 0:
                    if c == "{":
                        brace_open = scan
                        break
                    if c == ";":
                        break
                scan += 1
            if brace_open == -1:
                continue
            brace_close = _find_matching(masked, brace_open, "{", "}")
            if brace_close == -1:
                continue

            params_raw = " ".join(source[paren_open + 1 : paren_close].split())
            ret_raw = " ".join(source[paren_close + 1 : brace_open].split())
            if ret_raw.startswith("->"):
                ret_raw = ret_raw[2:].strip()
            body_raw = source[brace_open : brace_close + 1]
            body_masked = masked[brace_open : brace_close + 1]
            start_line = _line_of_offset(source, m.start())
            body_start_line = _line_of_offset(source, brace_open)
            end_line = _line_of_offset(source, brace_close)

            in_program_mod = any(lo < m.start() < hi for lo, hi in program_ranges)
            ctx_match = re.search(
                r"Context\s*<\s*(?:'[A-Za-z_][A-Za-z0-9_]*\s*,\s*)*(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)",
                params_raw,
            )
            context_struct = ctx_match.group(1) if ctx_match else None
            is_instruction = in_program_mod or context_struct is not None
            is_pure_math = (not is_instruction) and _looks_like_pure_math(
                params_raw, ret_raw, body_masked
            )

            fn_item = FunctionItem(
                name=fname,
                file=relpath,
                start_line=start_line,
                end_line=end_line,
                params=params_raw,
                return_type=ret_raw,
                body=body_raw,
                masked_body=body_masked,
                is_instruction=is_instruction,
                context_struct=context_struct,
                is_pure_math=is_pure_math,
                body_start_line=body_start_line,
            )
            ir.functions.append(fn_item)
            if is_instruction:
                ir.instructions.append(fn_item)

    # Classify crates and files (on-chain program vs library vs CLI/client)
    if ir.cargo_summaries:
        crate_has_program_code: Dict[str, bool] = {}
        file_to_crate: Dict[str, Optional[CargoSummary]] = {}
        for relpath, masked in ir.masked_files.items():
            crate = _match_enclosing_crate(relpath, ir.cargo_summaries)
            file_to_crate[relpath] = crate
            if crate is not None and _ONCHAIN_PROGRAM_CODE_RE.search(masked):
                crate_has_program_code[crate.file] = True

        for summary in ir.cargo_summaries:
            if summary.is_virtual_workspace:
                continue
            if not summary.is_cli_or_client_crate and crate_has_program_code.get(summary.file):
                summary.is_program_crate = True
                summary.crate_kind = "program"

        for relpath in sorted(ir.files):
            crate = file_to_crate.get(relpath)
            kind = crate.crate_kind if crate is not None else "unknown"
            ir.file_crate_kinds[relpath] = kind
            if kind == "program":
                ir.program_files.append(relpath)
            elif kind == "library":
                ir.library_files.append(relpath)
    else:
        for relpath in sorted(ir.files):
            ir.file_crate_kinds[relpath] = "unknown"

    return ir
