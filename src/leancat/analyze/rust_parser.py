"""Zero-dependency, comment-aware Rust & Anchor structural parser for Solana Program IR."""
from __future__ import annotations

import re
from dataclasses import dataclass, field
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

        # Raw string r#"..."# or br#"..."#
        if ch == "r" or (ch == "b" and nxt == "r"):
            j = i + (2 if ch == "b" else 1)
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
                if end_idx != -1 and end_idx - i <= 6 and "\n" not in source[i:end_idx]:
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
    cleaned = " ".join(raw_type.split())
    # Unwrap arbitrary nesting of Option<...> and Box<...> (including path-qualified wrappers)
    while True:
        wm = re.match(r"^(?:[A-Za-z0-9_]+::)*(?:Option|Box)\s*<(.+)>$", cleaned)
        if not wm:
            break
        lt_idx = cleaned.find("<")
        if _find_matching(cleaned, lt_idx, "<", ">") != len(cleaned) - 1:
            break
        cleaned = wm.group(1).strip()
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
            inner_raw = parts[-1]
            m_inner = re.match(r"^(?:[A-Za-z0-9_]+::)*([A-Za-z_][A-Za-z0-9_]*)(?:<.*>)?$", inner_raw)
            inner = m_inner.group(1) if m_inner else inner_raw
    return base, inner


def _parse_accounts_fields(
    source: str, masked: str, body_start: int, body_end: int
) -> List[AccountField]:
    fields: List[AccountField] = []
    pos = body_start + 1
    while pos < body_end:
        while pos < body_end and masked[pos].isspace():
            pos += 1
        if pos >= body_end:
            break
        raw_attrs: List[str] = []
        masked_attrs: List[str] = []
        attr_start = pos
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
        raw_type = " ".join(source[type_start:t_end].split())
        wrapper, inner = _classify_account_type(raw_type)

        # Check preceding 4 lines in original source for /// CHECK: comment
        lines = source.splitlines()
        check_window_start = max(0, _line_of_offset(source, attr_start) - 5)
        check_window = "\n".join(lines[check_window_start:fline])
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
    return fields


def _parse_state_fields(source: str, masked: str, body_start: int, body_end: int) -> List[StateField]:
    fields: List[StateField] = []
    segment = masked[body_start + 1 : body_end]
    for m in re.finditer(
        r"(?:pub(?:\s*\([^)]*\))?\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^,\n}]+)",
        segment,
    ):
        abs_pos = body_start + 1 + m.start()
        fields.append(
            StateField(
                name=m.group(1),
                raw_type=" ".join(source[body_start + 1 + m.start(2) : body_start + 1 + m.end(2)].split()),
                line=_line_of_offset(source, abs_pos),
            )
        )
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


def parse_cargo_toml(relpath: str, content: str) -> CargoSummary:
    lines = content.splitlines()
    in_release = False
    has_release_section = False
    has_overflow_checks = False
    release_line = 1
    for idx, line in enumerate(lines, 1):
        stripped = line.split("#", 1)[0].strip()
        if stripped.startswith("[") and stripped.endswith("]"):
            section = stripped[1:-1].strip()
            in_release = section == "profile.release"
            if in_release:
                has_release_section = True
                release_line = idx
        elif in_release and re.match(r"overflow-checks\s*=\s*true\b", stripped):
            has_overflow_checks = True
    return CargoSummary(
        file=relpath,
        has_release_overflow_checks=has_overflow_checks,
        has_release_section=has_release_section,
        uses_anchor="anchor-lang" in content or "anchor_lang" in content,
        uses_solana_program="solana-program" in content or "solana_program" in content,
        uses_token_2022="spl-token-2022" in content or "token_2022" in content,
        release_line=release_line,
    )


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

    for relpath, source in sorted(rust_files.items()):
        masked = mask_rust_code(source)
        ir.files[relpath] = source
        ir.masked_files[relpath] = masked
        if "anchor_lang" in source or "#[program]" in masked or "#[derive(Accounts)]" in masked:
            ir.uses_anchor = True

        # Find #[program] module ranges
        program_ranges: List[Tuple[int, int]] = []
        for m in re.finditer(r"\bmod\s+[A-Za-z_][A-Za-z0-9_]*\s*\{", masked):
            attrs, _ = _leading_attributes(masked, m.start())
            if any(re.search(r"#\[\s*program\s*\]", a) for a in attrs):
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
            elif any(re.match(r"^#\[\s*account(?:\s*\(.*\))?\s*\]$", a.strip(), re.DOTALL) for a in attrs):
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
            r"\b(?:pub(?:\s*\([^)]*\))?\s+)?enum\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{",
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

        # Parse functions (instructions + helpers)
        for m in re.finditer(
            r"\b(?:pub(?:\s*\([^)]*\))?\s+)?(?:async\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>]*>)?\s*\(",
            masked,
        ):
            fname = m.group(1)
            paren_open = m.end() - 1
            paren_close = _find_matching(masked, paren_open, "(", ")")
            if paren_close == -1:
                continue
            # Scan to body '{' (skip trait method declarations ending in ';')
            scan = paren_close + 1
            brace_open = -1
            while scan < len(masked):
                if masked[scan] == "{":
                    brace_open = scan
                    break
                if masked[scan] == ";":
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

    return ir
