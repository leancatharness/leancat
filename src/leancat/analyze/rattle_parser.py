"""Zero-dependency, comment-aware structural parser for Solana Rattle (`.rt`) programs and AnTT manifests."""
from __future__ import annotations

import hashlib
import json
import re
import shutil
from dataclasses import dataclass, field
from pathlib import PurePosixPath
from typing import Any, Dict, List, Optional, Sequence, Tuple

_HEX64_RE = re.compile(r"^[a-fA-F0-9]{64}$")

_STANDARD_AXIOMS = frozenset({
    "propext",
    "quot.sound",
    "classical.choice",
    "core",
    "none",
})

_ELEM_BYTE_SIZES: Dict[str, int] = {
    "u8": 1,
    "i8": 1,
    "bool": 1,
    "u16": 2,
    "i16": 2,
    "u32": 4,
    "i32": 4,
    "f32": 4,
    "u64": 8,
    "i64": 8,
    "f64": 8,
    "usize": 8,
    "isize": 8,
    "u128": 16,
    "i128": 16,
    "pubkey": 32,
}

_SOL_CALL_HINTS = (
    "sol_invoke",
    "sol_invoke_signed",
    "sol_invoke_c",
    "sol_invoke_signed_c",
    "sol_set_return_data",
    "sol_get_return_data",
    "sol_create_program_address",
    "sol_try_find_program_address",
    "sol_memcpy",
    "sol_memmove",
    "sol_memset",
    "sol_log",
    "sol_get_clock_sysvar",
    "sol_get_rent_sysvar",
    "invoke_signed",
    "invoke",
    "transfer_checked",
    "transfer",
    "cpi",
)


@dataclass
class RattleContract:
    """Native formal specification clause (`requires`, `ensures`, or `invariant`)."""

    kind: str  # "requires" | "ensures" | "invariant"
    name: Optional[str]
    expr: str
    file: str
    line: int
    raw: str
    fn_name: Optional[str] = None


@dataclass
class RattleFn:
    """Parsed Rattle function (supporting both `lean-rattle` kernel and `rattlec` contract dialects)."""

    name: str
    params: List[Tuple[str, str]]
    return_type: str
    attrs: List[str]
    is_pub: bool
    is_entrypoint: bool
    is_total: bool
    contracts: List[RattleContract]
    extern_calls: List[str]
    unsafe_blocks: List[Tuple[int, str]]
    sentinel_returns: List[Tuple[int, str]]
    domain_guards: List[Tuple[int, str]]
    loops: List[Tuple[int, str, bool]]  # (line, header_snippet, is_bounded)
    stack_arrays: List[Tuple[int, str, str, int, int]]  # (line, raw_snippet, elem_type, count, byte_size)
    body: str
    file: str
    line: int
    end_line: int
    masked_body: str = ""
    raw_params: str = ""
    body_start_line: int = 0
    is_unsafe: bool = False
    is_extern: bool = False
    extern_abi: str = ""
    return_exprs: List[Tuple[int, str]] = field(default_factory=list)


@dataclass
class RattleExternDecl:
    """Declared `extern` ABI block item or `extern` function signature."""

    abi: str
    name: str
    signature: str
    file: str
    line: int
    raw: str = ""


@dataclass
class RattleImport:
    """Module import statement (`use sol::{...};`)."""

    path: str
    symbols: List[str] = field(default_factory=list)
    is_sol: bool = False
    file: str = ""
    line: int = 0
    raw: str = ""


@dataclass
class RattleEscape:
    """Proof soundness escape hatch (`admit`, `sorry`, `postulate`, `--allow-holes`, `:with-axioms`, etc.)."""

    kind: str  # admit | sorry | postulate | allow_holes | allow_axioms | with_axioms | custom_axiom | holes
    file: str
    line: int
    snippet: str


@dataclass
class RattleReceipt:
    """Parsed AnTT / Rattle verification receipt (`.verdict`, `.axioms`, `.antt`, or `antt-project.json`)."""

    file: str
    verdict: str  # verified | with_axioms | failed | unverified | admitted | unknown
    axioms: List[str]
    source_hashes: Dict[str, str]
    has_holes: bool
    has_custom_axioms: bool
    raw: str
    kind: str = "verdict"  # verdict | axioms | antt | project
    parse_error: Optional[str] = None
    flags: List[str] = field(default_factory=list)
    holes_count: int = 0
    verified_functions: List[str] = field(default_factory=list)


@dataclass
class RattleProgram:
    """Parsed representation of a single `.rt` source file."""

    name: str
    file: str
    dialect: str = "lean-rattle"  # "lean-rattle" | "rattlec" | "hybrid"
    inner_attrs: List[str] = field(default_factory=list)
    imports: List[RattleImport] = field(default_factory=list)
    externs: List[RattleExternDecl] = field(default_factory=list)
    functions: List[RattleFn] = field(default_factory=list)
    contracts: List[RattleContract] = field(default_factory=list)
    escapes: List[RattleEscape] = field(default_factory=list)
    structs: List[str] = field(default_factory=list)
    consts: Dict[str, int] = field(default_factory=dict)
    source: str = ""
    masked_source: str = ""
    sha256: str = ""
    parse_errors: List[str] = field(default_factory=list)

    @property
    def requires_list(self) -> List[RattleContract]:
        return [c for c in self.contracts if c.kind == "requires"]

    @property
    def ensures_list(self) -> List[RattleContract]:
        return [c for c in self.contracts if c.kind == "ensures"]

    @property
    def invariants_list(self) -> List[RattleContract]:
        return [c for c in self.contracts if c.kind == "invariant"]


@dataclass
class RattleIR:
    """Structured Intermediate Representation for a Solana Rattle workspace."""

    files: Dict[str, str] = field(default_factory=dict)
    manifests: Dict[str, str] = field(default_factory=dict)
    programs: List[RattleProgram] = field(default_factory=list)
    receipts: List[RattleReceipt] = field(default_factory=list)
    escapes: List[RattleEscape] = field(default_factory=list)
    source_hashes: Dict[str, str] = field(default_factory=dict)
    project_manifest: Dict[str, Any] = field(default_factory=dict)
    manifest_errors: Dict[str, str] = field(default_factory=dict)
    toolchain: Dict[str, Any] = field(default_factory=dict)

    def summary_dict(self) -> Dict[str, Any]:
        all_fns = [fn for p in self.programs for fn in p.functions]
        all_contracts = [c for p in self.programs for c in p.contracts]
        all_externs = [e for p in self.programs for e in p.externs]
        unsafe_count = sum(
            len(fn.unsafe_blocks) + (1 if fn.is_unsafe else 0) for fn in all_fns
        )
        dialects = sorted({p.dialect for p in self.programs})
        return {
            "rattle_file_count": len(self.files),
            "files": sorted(self.files.keys()),
            "program_count": len(self.programs),
            "function_count": len(all_fns),
            "functions": [
                {
                    "name": fn.name,
                    "file": fn.file,
                    "line": fn.line,
                    "end_line": fn.end_line,
                    "is_pub": fn.is_pub,
                    "is_entrypoint": fn.is_entrypoint,
                    "is_total": fn.is_total,
                    "contracts": len(fn.contracts),
                    "extern_calls": len(fn.extern_calls),
                    "unsafe_blocks": len(fn.unsafe_blocks),
                }
                for fn in all_fns[:40]
            ],
            "contract_count": len(all_contracts),
            "contracts": len(all_contracts),
            "requires_count": sum(1 for c in all_contracts if c.kind == "requires"),
            "ensures_count": sum(1 for c in all_contracts if c.kind == "ensures"),
            "invariant_count": sum(1 for c in all_contracts if c.kind == "invariant"),
            "extern_count": len(all_externs),
            "externs": len(all_externs),
            "unsafe_blocks": unsafe_count,
            "receipt_count": len(self.receipts),
            "receipts": [
                {
                    "file": r.file,
                    "kind": r.kind,
                    "verdict": r.verdict,
                    "has_holes": r.has_holes,
                    "has_custom_axioms": r.has_custom_axioms,
                    "source_hashes": dict(r.source_hashes),
                }
                for r in self.receipts[:20]
            ],
            "escape_count": len(self.escapes),
            "dialects": dialects,
            "languages": ["rattle"],
            "toolchain": dict(self.toolchain),
        }


def check_rattle_toolchain() -> Dict[str, Any]:
    """Read-only probe for local Solana Rattle / AnTT toolchain binaries.

    Never executes subprocesses or untrusted code.
    """
    rattlec_path = shutil.which("rattlec")
    rattler_path = shutil.which("rattler")
    antt_path = shutil.which("antt")
    return {
        "rattlec_installed": rattlec_path is not None,
        "rattlec_path": rattlec_path,
        "rattler_installed": rattler_path is not None,
        "rattler_path": rattler_path,
        "antt_installed": antt_path is not None,
        "antt_path": antt_path,
    }


def _safe_sha256(content: str) -> str:
    """Compute SHA-256 hex digest safely even when `content` contains lone surrogates."""
    try:
        raw = content.encode("utf-8")
    except UnicodeEncodeError:
        try:
            raw = content.encode("utf-8", errors="surrogateescape")
        except UnicodeEncodeError:
            raw = content.encode("utf-8", errors="replace")
    return hashlib.sha256(raw).hexdigest()


def mask_rattle_code(source: str) -> str:
    """Replace Rattle comments (`//`, nested `/* */`) and string/char literals with spaces while preserving newlines."""
    out: List[str] = []
    n = len(source)
    i = 0
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        # Line comment `//`
        if ch == "/" and nxt == "/":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Nested block comment `/* ... */`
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

        # Raw string r#"..."#, br#"..."#, cr#"..."#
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
                        out.extend([" "] * len(end_seq))
                        i += len(end_seq)
                        break
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
                continue

        # Normal double-quoted string literal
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

        # Character literal (avoid lifetimes like `'a` or `'info`)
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


def _line_of(text: str, offset: int) -> int:
    return text.count("\n", 0, max(0, offset)) + 1


def _line_snippet(source: str, line_no: int) -> str:
    lines = source.splitlines()
    if 1 <= line_no <= len(lines):
        return lines[line_no - 1].strip()
    return ""


def _find_matching(text: str, open_idx: int, open_ch: str, close_ch: str) -> int:
    """Iterative balanced delimiter matcher on already-masked text."""
    if open_idx < 0 or open_idx >= len(text) or text[open_idx] != open_ch:
        return -1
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


def _split_top_level(text: str, sep: str = ",") -> List[str]:
    """Split `text` by `sep` at nesting depth 0 across `()[]{}` and `<>`."""
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    angle = 0
    in_str = False
    escaped = False
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if in_str:
            cur.append(ch)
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
            cur.append(ch)
        elif ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "<" and depth == 0:
            # Distinguish generic `<T>` from `<=`
            if i + 1 < n and text[i + 1] != "=":
                angle += 1
            cur.append(ch)
        elif ch == ">" and depth == 0 and angle > 0:
            # Avoid consuming `->`
            if not (i > 0 and text[i - 1] == "-"):
                angle = max(0, angle - 1)
            cur.append(ch)
        elif ch == sep and depth == 0 and angle == 0:
            item = "".join(cur).strip()
            if item:
                parts.append(item)
            cur = []
        else:
            cur.append(ch)
        i += 1
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _parse_params(raw_params: str) -> List[Tuple[str, str]]:
    """Parse `name: Type` parameter list into `[(name, type_str), ...]`."""
    params: List[Tuple[str, str]] = []
    for item in _split_top_level(raw_params, ","):
        s = item.strip()
        if not s:
            continue
        if s in ("self", "&self", "&mut self", "mut self"):
            params.append(("self", s))
            continue
        # Split on first top-level `:` (not `::`)
        colon_idx = -1
        depth = 0
        for idx, ch in enumerate(s):
            if ch in "([{<":
                depth += 1
            elif ch in ")]}>":
                depth = max(0, depth - 1)
            elif ch == ":" and depth == 0:
                if idx + 1 < len(s) and s[idx + 1] == ":":
                    continue
                if idx > 0 and s[idx - 1] == ":":
                    continue
                colon_idx = idx
                break
        if colon_idx != -1:
            pname = s[:colon_idx].strip()
            pname = re.sub(r"^mut\s+", "", pname).strip()
            ptype = s[colon_idx + 1 :].strip()
            params.append((pname, ptype))
        else:
            params.append((s, ""))
    return params


def _parse_int_literal(text: str) -> Optional[int]:
    """Parse a positive/non-negative decimal or hex integer literal with optional `_` and type suffix."""
    s = text.strip().replace("_", "")
    s = re.sub(r"(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)$", "", s)
    if not s:
        return None
    try:
        if s.startswith(("0x", "0X")):
            return int(s, 16)
        if s.isdigit():
            return int(s, 10)
    except ValueError:
        return None
    return None


def _extract_attr_name(attr_inner: str) -> str:
    s = attr_inner.strip()
    m = re.match(r"^([A-Za-z_][A-Za-z0-9_:]*)", s)
    return m.group(1) if m else s


def _parse_use_symbols(path_text: str) -> List[str]:
    """Extract imported symbol names from `sol::{AccountInfo, Pubkey, invoke}` or `sol::cpi::invoke`."""
    s = path_text.strip().rstrip(";").strip()
    b_open = s.find("{")
    b_close = s.rfind("}")
    if b_open != -1 and b_close > b_open:
        prefix = s[:b_open].strip().rstrip(":")
        inner = s[b_open + 1 : b_close]
        syms: List[str] = []
        for item in _split_top_level(inner, ","):
            tok = item.strip()
            if not tok:
                continue
            if " as " in tok:
                tok = tok.split(" as ", 1)[1].strip()
            if tok == "self" and prefix:
                syms.append(prefix.split("::")[-1])
            else:
                syms.append(tok.split("::")[-1])
        return syms
    if " as " in s:
        return [s.split(" as ", 1)[1].strip()]
    return [s.split("::")[-1]] if s else []


def _parse_contract_clauses_in_span(
    source: str,
    masked: str,
    start: int,
    end: int,
    relpath: str,
    fn_name: Optional[str],
    allow_statements: bool = False,
) -> Tuple[List[RattleContract], int]:
    """Scan a span `[start, end)` for `requires`/`ensures`/`invariant` clauses.

    When `allow_statements` is False, stops at the first non-contract token (used between
    a function signature and its body `{`). Returns `(contracts, stop_pos)`.
    """
    contracts: List[RattleContract] = []
    pos = start
    n = min(end, len(masked))
    kw_re = re.compile(r"\b(requires|ensures|invariant)\b")

    if not allow_statements:
        while pos < n:
            while pos < n and masked[pos].isspace():
                pos += 1
            if pos >= n:
                break
            m = re.match(r"(requires|ensures|invariant)\b", masked[pos:])
            if not m:
                break
            kind = m.group(1)
            clause_start = pos
            line_no = _line_of(source, clause_start)
            cur = pos + len(kind)
            while cur < n and masked[cur].isspace():
                cur += 1
            cname: Optional[str] = None
            # Optional `[name]` label
            if cur < n and masked[cur] == "[":
                c_end = _find_matching(masked, cur, "[", "]")
                if c_end != -1 and c_end < n:
                    cname = source[cur + 1 : c_end].strip() or None
                    cur = c_end + 1
                    while cur < n and masked[cur].isspace():
                        cur += 1
            # Optional `name:` label
            elif cur < n:
                lm = re.match(r"([A-Za-z_][A-Za-z0-9_]*)\s*:", masked[cur:n])
                if lm:
                    cname = lm.group(1)
                    cur += lm.end()
                    while cur < n and masked[cur].isspace():
                        cur += 1

            if cur < n and masked[cur] in "{(":
                open_ch = masked[cur]
                close_ch = "}" if open_ch == "{" else ")"
                close_idx = _find_matching(masked, cur, open_ch, close_ch)
                if close_idx == -1 or close_idx >= n:
                    break
                expr = source[cur + 1 : close_idx].strip()
                raw = source[clause_start : close_idx + 1].strip()
                contracts.append(
                    RattleContract(
                        kind=kind,
                        name=cname,
                        expr=expr,
                        file=relpath,
                        line=line_no,
                        raw=raw,
                        fn_name=fn_name,
                    )
                )
                pos = close_idx + 1
                while pos < n and masked[pos] in " \t\r\n;,":
                    pos += 1
            else:
                break
        return contracts, pos

    # Inside a function body: find `requires [name] { ... }` / `ensures [name] { ... }` / `invariant [name] { ... }`
    # Only match brace-delimited or labeled contract clauses (never `require!(...)` runtime calls).
    search_pos = start
    while search_pos < n:
        m = kw_re.search(masked, search_pos, n)
        if not m:
            break
        kind = m.group(1)
        clause_start = m.start()
        # Reject field access like `.requires` or macro `requires!`
        if clause_start > 0 and masked[clause_start - 1] in ".:":
            search_pos = m.end()
            continue
        cur = m.end()
        if cur < n and masked[cur] == "!":
            search_pos = m.end()
            continue
        while cur < n and masked[cur].isspace():
            cur += 1
        cname = None
        if cur < n and masked[cur] == "[":
            c_end = _find_matching(masked, cur, "[", "]")
            if c_end != -1 and c_end < n:
                cname = source[cur + 1 : c_end].strip() or None
                cur = c_end + 1
                while cur < n and masked[cur].isspace():
                    cur += 1
        elif cur < n:
            lm = re.match(r"([A-Za-z_][A-Za-z0-9_]*)\s*:", masked[cur:n])
            if lm:
                cname = lm.group(1)
                cur += lm.end()
                while cur < n and masked[cur].isspace():
                    cur += 1

        if cur < n and masked[cur] == "{":
            close_idx = _find_matching(masked, cur, "{", "}")
            if close_idx != -1 and close_idx < n:
                expr = source[cur + 1 : close_idx].strip()
                raw = source[clause_start : close_idx + 1].strip()
                contracts.append(
                    RattleContract(
                        kind=kind,
                        name=cname,
                        expr=expr,
                        file=relpath,
                        line=_line_of(source, clause_start),
                        raw=raw,
                        fn_name=fn_name,
                    )
                )
                search_pos = close_idx + 1
                continue
        search_pos = m.end()
    return contracts, n


def _extract_attr_contracts(
    raw_attrs: Sequence[Tuple[int, str]],
    relpath: str,
    fn_name: str,
) -> List[RattleContract]:
    """Parse attribute-form contracts `#[requires(...)]`, `#[ensures(...)]`, `#[invariant(...)]`."""
    out: List[RattleContract] = []
    for line_no, raw_attr in raw_attrs:
        inner = raw_attr.strip()
        if inner.startswith("#[") and inner.endswith("]"):
            inner = inner[2:-1].strip()
        m = re.match(r"^(requires|ensures|invariant)\s*\((.*)\)\s*$", inner, re.DOTALL)
        if m:
            kind = m.group(1)
            expr = m.group(2).strip()
            out.append(
                RattleContract(
                    kind=kind,
                    name=None,
                    expr=expr,
                    file=relpath,
                    line=line_no,
                    raw=raw_attr.strip(),
                    fn_name=fn_name,
                )
            )
    return out


def _extract_fn_internals(
    fn: RattleFn,
    source: str,
    masked_body: str,
    body_offset: int,
    extern_names: Sequence[str],
    sol_imports: Sequence[str],
    consts: Dict[str, int],
) -> None:
    """Populate `extern_calls`, `unsafe_blocks`, `sentinel_returns`, `domain_guards`, `loops`, `stack_arrays`, `return_exprs`."""
    raw_body = fn.body
    n = len(masked_body)

    # 1. Unsafe blocks (`unsafe { ... }`)
    for um in re.finditer(r"\bunsafe\s*\{", masked_body):
        b_open = um.end() - 1
        b_close = _find_matching(masked_body, b_open, "{", "}")
        line_no = _line_of(source, body_offset + um.start())
        snippet = (
            raw_body[um.start() : b_close + 1].strip()
            if b_close != -1
            else raw_body[um.start() : um.start() + 120].strip()
        )
        fn.unsafe_blocks.append((line_no, snippet))

    # 2. Extern / Solana syscall calls
    called_externs: List[str] = []
    seen_ext: set = set()
    ext_name_set = set(extern_names)
    sol_sym_set = set(sol_imports)
    # Match `sol::path::call(...)` or `ident(...)`
    for cm in re.finditer(r"((?:[A-Za-z_][A-Za-z0-9_]*::)*[A-Za-z_][A-Za-z0-9_]*)\s*\(", masked_body):
        callee = cm.group(1)
        base = callee.split("::")[-1]
        is_ext = (
            callee.startswith("sol::")
            or base.startswith("sol_")
            or base in ext_name_set
            or (base in sol_sym_set and base not in ("Ok", "Err", "Some", "None"))
            or (callee.startswith("cpi::"))
        )
        if is_ext and callee not in seen_ext:
            seen_ext.add(callee)
            called_externs.append(callee)
    fn.extern_calls = called_externs

    # 3. Sentinel returns (`return [0; N]`, `return [0u64; N]`, `return [0, 0, ...]`) and all explicit returns
    for rm in re.finditer(r"\breturn\b", masked_body):
        # Scan until top-level `;` or `}`
        start_expr = rm.end()
        depth = 0
        end_expr = start_expr
        while end_expr < n:
            ch = masked_body[end_expr]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                if depth == 0:
                    break
                depth -= 1
            elif ch == ";" and depth == 0:
                break
            end_expr += 1
        ret_expr = raw_body[start_expr:end_expr].strip()
        rline = _line_of(source, body_offset + rm.start())
        if ret_expr:
            fn.return_exprs.append((rline, ret_expr))
            if _is_zero_sentinel_array(ret_expr):
                fn.sentinel_returns.append((rline, ret_expr))

    # Also capture trailing expression of function body (no explicit `return`)
    tail_expr = _extract_trailing_expr(raw_body, masked_body)
    if tail_expr is not None:
        tline, tstr = tail_expr
        fn.return_exprs.append((body_offset_line(source, body_offset, tline), tstr))
        if _is_zero_sentinel_array(tstr):
            fn.sentinel_returns.append((body_offset_line(source, body_offset, tline), tstr))

    # 4. Domain guards: early-return `if <cond> { return ...; }` and `require!(...)` / `assert!(...)` / `require(...)`
    for im in re.finditer(r"\bif\b", masked_body):
        # Avoid matching `else if` as nested? Actually `if` inside `else if` still guards its own block.
        cond_start = im.end()
        # Find the `{` opening the `then` block at depth 0
        depth = 0
        brace_idx = -1
        for k in range(cond_start, n):
            c = masked_body[k]
            if c in "([":
                depth += 1
            elif c in ")]":
                depth = max(0, depth - 1)
            elif c == "{" and depth == 0:
                brace_idx = k
                break
            elif c in ";}" and depth == 0:
                break
        if brace_idx == -1:
            continue
        close_idx = _find_matching(masked_body, brace_idx, "{", "}")
        if close_idx == -1:
            continue
        cond_text = raw_body[cond_start:brace_idx].strip()
        then_masked = masked_body[brace_idx + 1 : close_idx]
        # Check whether `then` block exits early (`return`, `revert`, `panic!`, `Err(`) and has no `else`
        after = masked_body[close_idx + 1 :].lstrip()
        has_else = bool(re.match(r"^else\b", after))
        is_early_exit = bool(
            re.search(r"\b(?:return|revert|abort|panic!|unreachable!)\b", then_masked)
        )
        if is_early_exit and not has_else and cond_text:
            gline = _line_of(source, body_offset + im.start())
            fn.domain_guards.append((gline, cond_text))

    for am in re.finditer(r"\b(?:require|assert|ensure|check)!?\s*\(", masked_body):
        open_p = am.end() - 1
        close_p = _find_matching(masked_body, open_p, "(", ")")
        if close_p != -1:
            inner = raw_body[open_p + 1 : close_p].strip()
            # Take first arg before error code comma (e.g. `require!(cond, ErrCode)`)
            args = _split_top_level(inner, ",")
            if args:
                gline = _line_of(source, body_offset + am.start())
                fn.domain_guards.append((gline, f"ASSERT:{args[0].strip()}"))

    # 5. Loops (`loop { ... }`, `while <cond> { ... }`, `for <var> in <iter> { ... }`)
    for lm in re.finditer(r"\b(loop|while|for)\b", masked_body):
        kind = lm.group(1)
        # Skip `for` inside `impl ... for ...`
        if kind == "for":
            prev_slice = masked_body[max(0, lm.start() - 40) : lm.start()]
            if re.search(r"\bimpl\b", prev_slice):
                continue
        hdr_start = lm.start()
        depth = 0
        brace_idx = -1
        for k in range(lm.end(), n):
            c = masked_body[k]
            if c in "([":
                depth += 1
            elif c in ")]":
                depth = max(0, depth - 1)
            elif c == "{" and depth == 0:
                brace_idx = k
                break
            elif c == ";" and depth == 0:
                break
        if brace_idx == -1:
            continue
        close_idx = _find_matching(masked_body, brace_idx, "{", "}")
        header = raw_body[hdr_start:brace_idx].strip()
        loop_body = masked_body[brace_idx + 1 : close_idx] if close_idx != -1 else ""
        lline = _line_of(source, body_offset + hdr_start)
        is_bounded = _is_loop_bounded(kind, header, loop_body, consts)
        fn.loops.append((lline, header, is_bounded))

    # 6. Stack arrays: `[T; N]` in types/locals OR `[val; N]` repeat expressions
    seen_arr_lines: set = set()
    # Pattern A: explicit typed array `[elem_type; count]`
    for arm in re.finditer(
        r"\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*;\s*([0-9][0-9_]*|[A-Za-z_][A-Za-z0-9_]*)\s*\]",
        masked_body,
    ):
        etype = arm.group(1)
        count_tok = arm.group(2)
        count = _parse_int_literal(count_tok)
        if count is None:
            count = consts.get(count_tok)
        if count is None or count <= 0:
            continue
        elem_size = _ELEM_BYTE_SIZES.get(etype.lower())
        if elem_size is None:
            continue
        aline = _line_of(source, body_offset + arm.start())
        key = (aline, etype, count)
        if key not in seen_arr_lines:
            seen_arr_lines.add(key)
            fn.stack_arrays.append((aline, arm.group(0), etype, count, count * elem_size))

    # Pattern B: array repeat literal `[0u64; 512]` or `[0; 4096]`
    for arm in re.finditer(
        r"\[\s*([0-9][0-9_]*)(u8|i8|u16|i16|u32|i32|u64|i64|u128|i128|usize|isize)?\s*;\s*([0-9][0-9_]*|[A-Za-z_][A-Za-z0-9_]*)\s*\]",
        masked_body,
    ):
        suffix = arm.group(2) or ""
        count_tok = arm.group(3)
        count = _parse_int_literal(count_tok)
        if count is None:
            count = consts.get(count_tok)
        if count is None or count <= 0:
            continue
        # If there was already an explicit type annotation on the same line (e.g. `let buf: [u8; 4096] = [0; 4096]`),
        # avoid double-counting with wrong default element size.
        aline = _line_of(source, body_offset + arm.start())
        if any(a[0] == aline and a[3] == count for a in fn.stack_arrays):
            continue
        if suffix:
            etype = suffix
            elem_size = _ELEM_BYTE_SIZES.get(etype.lower(), 8)
        else:
            # Check if line has an explicit `: [T; N]` type hint
            line_txt = _line_snippet(source, aline)
            tm = re.search(r":\s*\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*;", line_txt)
            if tm and tm.group(1).lower() in _ELEM_BYTE_SIZES:
                etype = tm.group(1)
                elem_size = _ELEM_BYTE_SIZES[etype.lower()]
            else:
                etype = "u64"
                elem_size = 8
        key = (aline, etype, count)
        if key not in seen_arr_lines:
            seen_arr_lines.add(key)
            fn.stack_arrays.append((aline, arm.group(0), etype, count, count * elem_size))


def body_offset_line(source: str, body_offset: int, rel_offset: int) -> int:
    return _line_of(source, body_offset + rel_offset)


def _is_zero_sentinel_array(expr: str) -> bool:
    """Return True for zeroed fixed-array sentinels like `[0; 2]`, `[0u64; 4]`, or `[0, 0]`."""
    s = expr.strip()
    if re.fullmatch(r"\[\s*0(?:u8|u16|u32|u64|u128|usize)?\s*;\s*[1-9]\d*\s*\]", s):
        return True
    if s.startswith("[") and s.endswith("]"):
        items = _split_top_level(s[1:-1], ",")
        if len(items) >= 2 and all(
            re.fullmatch(r"0(?:u8|u16|u32|u64|u128|usize)?", it.strip()) for it in items
        ):
            return True
    return False


def _extract_trailing_expr(raw_body: str, masked_body: str) -> Optional[Tuple[int, str]]:
    """Return `(relative_offset, expr)` for a Rust/Rattle function's trailing expression (if any)."""
    trimmed = masked_body.rstrip()
    if not trimmed or trimmed.endswith((";", "}")):
        return None
    # Walk backwards from end at depth 0 until `;` or `}` or start
    depth = 0
    idx = len(trimmed) - 1
    while idx >= 0:
        c = trimmed[idx]
        if c in ")]}":
            depth += 1
        elif c in "([{":
            depth = max(0, depth - 1)
        elif depth == 0 and c in ";":
            break
        elif depth == 0 and c == "}" and idx < len(trimmed) - 1:
            break
        idx -= 1
    start = idx + 1
    while start < len(trimmed) and trimmed[start].isspace():
        start += 1
    expr = raw_body[start : len(trimmed)].strip()
    if not expr:
        return None
    return start, expr


def _is_loop_bounded(kind: str, header: str, loop_body: str, consts: Dict[str, int]) -> bool:
    """Return True if a loop has a clear compile-time/static iteration bound."""
    if kind == "for":
        # `for i in 0..N` or `for i in 0..=N` where N is a small constant or const
        m = re.search(r"\bin\s+([0-9_]+)\s*\.\.=?\s*([0-9_]+|[A-Za-z_][A-Za-z0-9_]*)", header)
        if m:
            hi_tok = m.group(2)
            hi = _parse_int_literal(hi_tok)
            if hi is None:
                hi = consts.get(hi_tok)
            if hi is not None and hi <= 4096:
                return True
        # Fixed small array iteration like `for x in arr` is still often bounded if array is small,
        # but `for x in 0..n` with unbounded runtime `n` is not statically bounded.
        return False
    if kind == "while":
        # `while i < CONST` or `while i <= CONST` with `i += 1` / `i = i + 1` in body
        m = re.match(
            r"^while\s+\(?\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:<|<=)\s*([0-9_]+|[A-Za-z_][A-Za-z0-9_]*)\s*\)?$",
            header.strip(),
        )
        if m:
            var, hi_tok = m.group(1), m.group(2)
            hi = _parse_int_literal(hi_tok)
            if hi is None:
                hi = consts.get(hi_tok)
            if hi is not None and hi <= 4096:
                if re.search(rf"\b{re.escape(var)}\s*(?:\+=\s*[1-9]|=\s*{re.escape(var)}\s*\+\s*[1-9])", loop_body):
                    return True
        return False
    # `loop { ... }` is unbounded unless it explicitly checks a constant step counter with `break`
    return False


def _scan_rt_escapes(relpath: str, source: str, masked: str) -> List[RattleEscape]:
    """Scan comment-masked `.rt` source for AnTT soundness escape hatches."""
    escapes: List[RattleEscape] = []
    seen: set = set()
    patterns: Tuple[Tuple[str, re.Pattern[str]], ...] = (
        ("admit", re.compile(r"\badmit\b(?:\s*!|\s*\(|\s*\{|\s*;|\s|$)")),
        ("sorry", re.compile(r"\bsorry\b(?:\s*!|\s*\(|\s*;|\s|$)")),
        ("postulate", re.compile(r"\bpostulate\b")),
        ("allow_holes", re.compile(r"--allow-holes|\ballow\s*\(\s*holes\s*\)")),
        ("allow_axioms", re.compile(r"--allow-axioms|\ballow\s*\(\s*axioms\s*\)")),
        ("with_axioms", re.compile(r":with[-_]axioms\b")),
    )
    for kind, pat in patterns:
        for m in pat.finditer(masked):
            # Avoid matching `admit` as a struct field `.admit` or parameter `admit: bool`
            if kind in ("admit", "sorry", "postulate"):
                if m.start() > 0 and masked[m.start() - 1] == ".":
                    continue
            line_no = _line_of(source, m.start())
            key = (kind, line_no)
            if key in seen:
                continue
            seen.add(key)
            escapes.append(
                RattleEscape(
                    kind=kind,
                    file=relpath,
                    line=line_no,
                    snippet=_line_snippet(source, line_no),
                )
            )
    return escapes


def _parse_single_rattle_program(relpath: str, source: str) -> RattleProgram:
    """Parse a single `.rt` file into a `RattleProgram`."""
    stem = PurePosixPath(relpath).stem or "rattle_program"
    masked = mask_rattle_code(source)
    prog = RattleProgram(
        name=stem,
        file=relpath,
        source=source,
        masked_source=masked,
        sha256=_safe_sha256(source),
    )

    # 1. Inner attributes `#![...]`
    for m in re.finditer(r"#!\[([^\[\]]*)\]", masked):
        attr_val = source[m.start() + 3 : m.end() - 1].strip()
        if attr_val:
            prog.inner_attrs.append(attr_val)

    # 2. Integer `const NAME: T = VAL;` declarations
    for m in re.finditer(
        r"\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*[A-Za-z0-9_]+\s*=\s*([0-9][0-9_]*|0x[0-9a-fA-F_]+)\s*;",
        masked,
    ):
        val = _parse_int_literal(m.group(2))
        if val is not None:
            prog.consts[m.group(1)] = val

    # 3. `struct Name` declarations
    for m in re.finditer(r"\bstruct\s+([A-Za-z_][A-Za-z0-9_]*)\b", masked):
        sname = m.group(1)
        if sname not in prog.structs:
            prog.structs.append(sname)

    # 4. `use ...;` imports
    for m in re.finditer(r"\buse\s+([^;{}]+(?:\{[^{}]*\})?)\s*;", masked):
        raw_use = source[m.start() : m.end()].strip()
        path_txt = source[m.start(1) : m.end(1)].strip()
        syms = _parse_use_symbols(path_txt)
        is_sol = bool(re.match(r"^(?:sol|solana_[A-Za-z0-9_]*|sbf)\b", path_txt))
        prog.imports.append(
            RattleImport(
                path=path_txt,
                symbols=syms,
                is_sol=is_sol,
                file=relpath,
                line=_line_of(source, m.start()),
                raw=raw_use,
            )
        )

    # 5. `extern ["ABI"] { ... }` blocks (keep track of spans so inner decls aren't double-parsed as body fns)
    extern_block_spans: List[Tuple[int, int]] = []
    for em in re.finditer(r"\bextern\b", masked):
        # Skip `extern` followed directly by `fn` (handled as function modifier below)
        after = masked[em.end() :]
        if re.match(r"^\s*(?:\"[^\"]*\"\s*)?fn\b", after):
            continue
        # Look for optional ABI string literal in original source, then `{`
        cur = em.end()
        while cur < len(source) and source[cur].isspace():
            cur += 1
        abi = ""
        if cur < len(source) and source[cur] == '"':
            q_end = source.find('"', cur + 1)
            if q_end != -1:
                abi = source[cur + 1 : q_end]
                cur = q_end + 1
        while cur < len(masked) and masked[cur].isspace():
            cur += 1
        if cur < len(masked) and masked[cur] == "{":
            b_close = _find_matching(masked, cur, "{", "}")
            if b_close == -1:
                prog.parse_errors.append(
                    f"line {_line_of(source, em.start())}: unterminated extern block"
                )
                continue
            extern_block_spans.append((em.start(), b_close + 1))
            block_masked = masked[cur + 1 : b_close]
            block_raw = source[cur + 1 : b_close]
            found_inner = False
            for fm in re.finditer(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", block_masked):
                found_inner = True
                f_open = fm.end() - 1
                f_close = _find_matching(block_masked, f_open, "(", ")")
                semi = block_masked.find(";", f_close if f_close != -1 else fm.end())
                sig_end = semi + 1 if semi != -1 else (f_close + 1 if f_close != -1 else fm.end())
                sig_raw = block_raw[fm.start() : sig_end].strip()
                prog.externs.append(
                    RattleExternDecl(
                        abi=abi or "C",
                        name=fm.group(1),
                        signature=sig_raw,
                        file=relpath,
                        line=_line_of(source, cur + 1 + fm.start()),
                        raw=sig_raw,
                    )
                )
            if not found_inner:
                prog.externs.append(
                    RattleExternDecl(
                        abi=abi or "C",
                        name=f"extern_{abi or 'C'}",
                        signature=source[em.start() : b_close + 1].strip()[:120],
                        file=relpath,
                        line=_line_of(source, em.start()),
                        raw=source[em.start() : b_close + 1].strip(),
                    )
                )

    def _in_extern_block(offset: int) -> bool:
        return any(s <= offset < e for s, e in extern_block_spans)

    # Collect outer attributes `#[...]` with their end offsets so we can attach them to functions
    outer_attrs: List[Tuple[int, int, int, str]] = []  # (start, end, line, raw)
    idx = 0
    n = len(masked)
    while idx < n:
        if masked[idx] == "#" and idx + 1 < n and masked[idx + 1] == "[":
            a_end = _find_matching(masked, idx + 1, "[", "]")
            if a_end != -1:
                outer_attrs.append(
                    (idx, a_end + 1, _line_of(source, idx), source[idx : a_end + 1])
                )
                idx = a_end + 1
                continue
        idx += 1

    # 6. Top-level & module functions (`[pub] [unsafe] [extern ["ABI"]] fn name(...) [-> Ret] [requires/ensures...] { ... }`)
    fn_spans: List[Tuple[int, int]] = []
    fn_hdr_re = re.compile(
        r"\b(?:(pub)(?:\s*\([^)]*\))?\s+)?(?:(unsafe)\s+)?(?:(extern)(?:\s+\"[^\"]*\"|\s+)?\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>{};]*>)?\s*\("
    )
    # Note: because string literals are masked to spaces in `masked`, `extern "C" fn` becomes `extern     fn` in `masked`.
    extern_names = [e.name for e in prog.externs]
    sol_syms = [sym for imp in prog.imports if imp.is_sol for sym in imp.symbols]

    for fm in fn_hdr_re.finditer(masked):
        if _in_extern_block(fm.start()):
            continue
        # Skip nested helper functions inside already-parsed function bodies only? No, let's check if inside a fn body
        if any(s < fm.start() < e for s, e in fn_spans):
            continue

        is_pub = fm.group(1) is not None
        is_unsafe = fm.group(2) is not None
        is_extern_fn = fm.group(3) is not None
        fn_name = fm.group(4)
        fn_line = _line_of(source, fm.start())

        # Extract ABI if `extern "..." fn`
        extern_abi = ""
        if is_extern_fn:
            hdr_orig = source[fm.start() : fm.end()]
            abim = re.search(r'extern\s+"([^"]*)"', hdr_orig)
            extern_abi = abim.group(1) if abim else "C"

        open_p = fm.end() - 1
        close_p = _find_matching(masked, open_p, "(", ")")
        if close_p == -1:
            prog.parse_errors.append(f"line {fn_line}: unterminated parameter list in fn `{fn_name}`")
            continue

        raw_params = source[open_p + 1 : close_p].strip()
        params = _parse_params(raw_params)

        # Scan after `)` for optional `-> ReturnType`, optional `where ...`, optional contract clauses, and `{`
        cur = close_p + 1
        while cur < n and masked[cur].isspace():
            cur += 1

        return_type = ""
        if cur + 1 < n and masked[cur : cur + 2] == "->":
            cur += 2
            while cur < n and masked[cur].isspace():
                cur += 1
            ret_start = cur
            depth = 0
            angle = 0
            while cur < n:
                ch = masked[cur]
                if ch in "([":
                    depth += 1
                elif ch in ")]":
                    depth = max(0, depth - 1)
                elif ch == "<":
                    angle += 1
                elif ch == ">":
                    angle = max(0, angle - 1)
                elif depth == 0 and angle == 0:
                    if ch in "{;":
                        break
                    if re.match(r"^(?:where|requires|ensures|invariant)\b", masked[cur:]):
                        break
                cur += 1
            return_type = source[ret_start:cur].strip()

        # Skip optional `where ...` clause before contracts or `{`
        while cur < n and masked[cur].isspace():
            cur += 1
        if re.match(r"^where\b", masked[cur:]):
            depth = 0
            while cur < n:
                ch = masked[cur]
                if ch in "([<":
                    depth += 1
                elif ch in ")]>":
                    depth = max(0, depth - 1)
                elif depth == 0 and (
                    ch in "{;" or re.match(r"^(?:requires|ensures|invariant)\b", masked[cur:])
                ):
                    break
                cur += 1

        # Signature-attached contracts (`requires { ... }`, `ensures [name] { ... }`, `invariant { ... }`)
        sig_contracts, cur = _parse_contract_clauses_in_span(
            source, masked, cur, n, relpath, fn_name, allow_statements=False
        )

        while cur < n and masked[cur].isspace():
            cur += 1
        if cur >= n or masked[cur] != "{":
            # Declaration-only `fn foo(...);` (e.g. trait or extern prototype)
            if is_extern_fn:
                prog.externs.append(
                    RattleExternDecl(
                        abi=extern_abi or "C",
                        name=fn_name,
                        signature=source[fm.start() : min(n, cur + 1)].strip(),
                        file=relpath,
                        line=fn_line,
                        raw=source[fm.start() : min(n, cur + 1)].strip(),
                    )
                )
            continue

        body_open = cur
        body_close = _find_matching(masked, body_open, "{", "}")
        if body_close == -1:
            prog.parse_errors.append(f"line {fn_line}: unterminated body in fn `{fn_name}`")
            continue

        fn_spans.append((fm.start(), body_close + 1))

        # Attach immediately preceding outer attributes (`#[entrypoint]`, `#[total]`, `#[requires(...)]`, etc.)
        attached_raw_attrs: List[Tuple[int, str]] = []
        cursor_before = fm.start()
        for a_start, a_end, a_line, a_raw in reversed(outer_attrs):
            if a_end <= cursor_before and masked[a_end:cursor_before].strip() == "":
                attached_raw_attrs.append((a_line, a_raw))
                cursor_before = a_start
            elif a_end <= cursor_before:
                break
        attached_raw_attrs.reverse()

        attr_names = [
            _extract_attr_name(raw[2:-1] if raw.startswith("#[") and raw.endswith("]") else raw)
            for _, raw in attached_raw_attrs
        ]
        attr_contracts = _extract_attr_contracts(attached_raw_attrs, relpath, fn_name)

        # Body-interior contract clauses
        body_contracts, _ = _parse_contract_clauses_in_span(
            source, masked, body_open + 1, body_close, relpath, fn_name, allow_statements=True
        )

        all_fn_contracts = attr_contracts + sig_contracts + body_contracts
        is_entrypoint = (
            any(a == "entrypoint" or a.endswith("::entrypoint") for a in attr_names)
            or fn_name == "entrypoint"
            or (is_extern_fn and fn_name in ("entrypoint", "process_instruction"))
        )
        is_total = any(a == "total" or a.endswith("::total") for a in attr_names)

        fn_body = source[body_open + 1 : body_close]
        fn_masked_body = masked[body_open + 1 : body_close]
        fn_end_line = _line_of(source, body_close)
        body_start_line = _line_of(source, body_open + 1)

        rfn = RattleFn(
            name=fn_name,
            params=params,
            return_type=return_type,
            attrs=attr_names,
            is_pub=is_pub,
            is_entrypoint=is_entrypoint,
            is_total=is_total,
            contracts=all_fn_contracts,
            extern_calls=[],
            unsafe_blocks=[],
            sentinel_returns=[],
            domain_guards=[],
            loops=[],
            stack_arrays=[],
            body=fn_body,
            file=relpath,
            line=fn_line,
            end_line=fn_end_line,
            masked_body=fn_masked_body,
            raw_params=raw_params,
            body_start_line=body_start_line,
            is_unsafe=is_unsafe,
            is_extern=is_extern_fn,
            extern_abi=extern_abi,
        )
        _extract_fn_internals(
            rfn,
            source,
            fn_masked_body,
            body_open + 1,
            extern_names,
            sol_syms,
            prog.consts,
        )
        prog.functions.append(rfn)
        prog.contracts.extend(all_fn_contracts)
        if is_extern_fn:
            prog.externs.append(
                RattleExternDecl(
                    abi=extern_abi or "C",
                    name=fn_name,
                    signature=source[fm.start() : body_open].strip(),
                    file=relpath,
                    line=fn_line,
                    raw=source[fm.start() : body_open].strip(),
                )
            )

    # 7. Top-level standalone `invariant [name] { ... }` outside functions
    for im in re.finditer(r"\binvariant\b", masked):
        if any(s <= im.start() < e for s, e in fn_spans):
            continue
        top_contracts, _ = _parse_contract_clauses_in_span(
            source, masked, im.start(), n, relpath, None, allow_statements=False
        )
        for tc in top_contracts:
            if not any(c.line == tc.line and c.expr == tc.expr for c in prog.contracts):
                prog.contracts.append(tc)

    # 8. Soundness escapes in `.rt`
    prog.escapes = _scan_rt_escapes(relpath, source, masked)

    # 9. Classify dialect
    has_rattlec_features = bool(
        prog.inner_attrs
        or prog.imports
        or prog.externs
        or prog.contracts
        or any(fn.is_entrypoint or fn.is_total or fn.unsafe_blocks for fn in prog.functions)
    )
    has_lean_rattle_kernel = any(
        fn.name == "run"
        and any("[u64;" in ptype.replace(" ", "") for _, ptype in fn.params)
        and "[u64;" in fn.return_type.replace(" ", "")
        for fn in prog.functions
    )
    if has_rattlec_features and has_lean_rattle_kernel:
        prog.dialect = "hybrid"
    elif has_rattlec_features:
        prog.dialect = "rattlec"
    else:
        prog.dialect = "lean-rattle"

    return prog


def _normalize_verdict(raw_verdict: Any) -> str:
    if not isinstance(raw_verdict, str):
        return "unknown"
    v = raw_verdict.strip().lstrip(":").lower().replace("-", "_")
    if v in ("verified", "ok", "proved", "proven", "pass", "passed", "clean", "valid"):
        return "verified"
    if v in ("with_axioms", "axiomatic", "assumed"):
        return "with_axioms"
    if v in ("admitted", "holes", "with_holes", "incomplete"):
        return "admitted"
    if v in ("failed", "error", "refuted", "counterexample", "rejected"):
        return "failed"
    if v in ("unverified", "pending", "none", "skipped"):
        return "unverified"
    return v or "unknown"


def _infer_sibling_rt_key(manifest_path: str) -> str:
    p = PurePosixPath(manifest_path)
    parent = "" if str(p.parent) in ("", ".") else f"{p.parent}/"
    return f"{parent}{p.stem}.rt"


def _filter_custom_axioms(raw_axioms: Sequence[Any]) -> List[str]:
    out: List[str] = []
    for item in raw_axioms:
        if not isinstance(item, str):
            continue
        s = item.strip()
        if not s:
            continue
        if s.lower() in _STANDARD_AXIOMS:
            continue
        if s not in out:
            out.append(s)
    return out


def _parse_manifest(
    relpath: str,
    content: str,
) -> Tuple[Optional[RattleReceipt], List[RattleEscape], Optional[Dict[str, Any]], Optional[str]]:
    """Parse `.verdict`, `.axioms`, `.antt`, or `antt-project.json` safely."""
    p = PurePosixPath(relpath)
    name_low = p.name.lower()
    suffix = p.suffix.lower()
    kind = (
        "project"
        if name_low == "antt-project.json"
        else ("axioms" if suffix == ".axioms" else ("antt" if suffix == ".antt" else "verdict"))
    )

    escapes: List[RattleEscape] = []
    stripped = content.lstrip()

    # Try JSON if file is `.json` or begins with `{`
    if suffix == ".json" or stripped.startswith("{"):
        try:
            data = json.loads(content)
        except (json.JSONDecodeError, ValueError, RecursionError) as exc:
            err = f"Invalid JSON in `{relpath}`: {exc}"
            receipt = RattleReceipt(
                file=relpath,
                verdict="failed",
                axioms=[],
                source_hashes={},
                has_holes=False,
                has_custom_axioms=False,
                raw=content,
                kind=kind,
                parse_error=err,
            )
            return receipt, escapes, None, err

        if not isinstance(data, dict):
            err = f"Root JSON value in `{relpath}` must be an object"
            receipt = RattleReceipt(
                file=relpath,
                verdict="failed",
                axioms=[],
                source_hashes={},
                has_holes=False,
                has_custom_axioms=False,
                raw=content,
                kind=kind,
                parse_error=err,
            )
            return receipt, escapes, None, err

        project_dict: Optional[Dict[str, Any]] = data if kind == "project" else None

        verdict = _normalize_verdict(
            data.get("verdict") or data.get("status") or data.get("result") or ""
        )

        # Axioms
        raw_axioms_val = data.get("axioms")
        if raw_axioms_val is None:
            raw_axioms_val = data.get("custom_axioms")
        axioms_list: List[str] = []
        if isinstance(raw_axioms_val, list):
            axioms_list = _filter_custom_axioms(raw_axioms_val)
        elif isinstance(raw_axioms_val, dict):
            axioms_list = _filter_custom_axioms(list(raw_axioms_val.keys()))
        elif isinstance(raw_axioms_val, int) and raw_axioms_val > 0:
            axioms_list = [f"custom_axiom_{i + 1}" for i in range(min(raw_axioms_val, 16))]

        # Holes
        holes_val = data.get("holes", data.get("hole_count", data.get("admits", 0)))
        holes_count = 0
        if isinstance(holes_val, bool):
            holes_count = 1 if holes_val else 0
        elif isinstance(holes_val, int):
            holes_count = max(0, holes_val)
        elif isinstance(holes_val, list):
            holes_count = len(holes_val)

        allow_holes = bool(data.get("allow_holes") or data.get("allow-holes"))
        allow_axioms = bool(data.get("allow_axioms") or data.get("allow-axioms"))

        flags: List[str] = []
        for fk in ("flags", "compiler_flags", "args", "options"):
            fv = data.get(fk)
            if isinstance(fv, list):
                for item in fv:
                    if isinstance(item, str):
                        flags.append(item)
            elif isinstance(fv, str):
                flags.extend(fv.split())
        if "--allow-holes" in flags:
            allow_holes = True
        if "--allow-axioms" in flags:
            allow_axioms = True

        has_holes = holes_count > 0 or allow_holes or verdict == "admitted"
        has_custom_axioms = bool(axioms_list) or allow_axioms or verdict == "with_axioms"

        # Source hashes
        source_hashes: Dict[str, str] = {}
        for map_key in ("source_hashes", "sources", "hashes", "files"):
            mapping = data.get(map_key)
            if isinstance(mapping, dict):
                for sk, sv in mapping.items():
                    if not isinstance(sk, str):
                        continue
                    if isinstance(sv, str):
                        source_hashes[sk] = sv.strip().lower()
                    elif isinstance(sv, dict):
                        hv = sv.get("sha256") or sv.get("hash") or sv.get("digest")
                        if isinstance(hv, str):
                            source_hashes[sk] = hv.strip().lower()
        single_hash = data.get("sha256") or data.get("source_sha256") or data.get("hash") or data.get("digest")
        if isinstance(single_hash, str) and single_hash.strip():
            src_key = data.get("source") or data.get("file") or data.get("path")
            if isinstance(src_key, str) and src_key.strip():
                source_hashes[src_key.strip()] = single_hash.strip().lower()
            else:
                source_hashes[_infer_sibling_rt_key(relpath)] = single_hash.strip().lower()

        verified_fns: List[str] = []
        vf = data.get("verified_functions") or data.get("functions")
        if isinstance(vf, list):
            verified_fns = [str(x) for x in vf if isinstance(x, str)]

        # Record escapes from JSON fields
        if allow_holes:
            escapes.append(RattleEscape("allow_holes", relpath, 1, "--allow-holes / allow_holes: true"))
        if allow_axioms:
            escapes.append(RattleEscape("allow_axioms", relpath, 1, "--allow-axioms / allow_axioms: true"))
        if verdict == "with_axioms":
            escapes.append(RattleEscape("with_axioms", relpath, 1, f"verdict: {data.get('verdict', ':with-axioms')}"))
        if holes_count > 0:
            escapes.append(RattleEscape("holes", relpath, 1, f"holes: {holes_count}"))
        if axioms_list:
            escapes.append(RattleEscape("custom_axiom", relpath, 1, f"axioms: {', '.join(axioms_list[:6])}"))

        # Check explicit `postulate`/`admit`/`sorry` strings inside axiom names
        for ax in axioms_list:
            low = ax.lower()
            if "sorry" in low:
                escapes.append(RattleEscape("sorry", relpath, 1, f"axiom `{ax}`"))
            elif "admit" in low:
                escapes.append(RattleEscape("admit", relpath, 1, f"axiom `{ax}`"))
            elif "postulate" in low:
                escapes.append(RattleEscape("postulate", relpath, 1, f"axiom `{ax}`"))

        receipt = RattleReceipt(
            file=relpath,
            verdict=verdict,
            axioms=axioms_list,
            source_hashes=source_hashes,
            has_holes=has_holes,
            has_custom_axioms=has_custom_axioms,
            raw=content,
            kind=kind,
            flags=flags,
            holes_count=holes_count,
            verified_functions=verified_fns,
        )
        return receipt, escapes, project_dict, None

    # Line / S-expression / key-value text format (`.verdict`, `.axioms`, `.antt`)
    verdict = "unknown"
    axioms_list = []
    source_hashes = {}
    flags = []
    holes_count = 0
    allow_holes = False
    allow_axioms = False
    default_source_ref: Optional[str] = None
    seen_esc: set = set()

    for line_no, raw_line in enumerate(content.splitlines(), 1):
        # Strip `;` or `//` comments (outside double quotes)
        line = _strip_manifest_comment(raw_line).strip()
        if not line:
            continue

        # Flags
        if "--allow-holes" in line:
            allow_holes = True
            flags.append("--allow-holes")
            if ("allow_holes", line_no) not in seen_esc:
                seen_esc.add(("allow_holes", line_no))
                escapes.append(RattleEscape("allow_holes", relpath, line_no, raw_line.strip()))
        if "--allow-axioms" in line:
            allow_axioms = True
            flags.append("--allow-axioms")
            if ("allow_axioms", line_no) not in seen_esc:
                seen_esc.add(("allow_axioms", line_no))
                escapes.append(RattleEscape("allow_axioms", relpath, line_no, raw_line.strip()))

        # Verdict keywords (`:verified`, `:with-axioms`, `verdict: verified`, `(verdict :verified)`)
        vm = re.search(
            r"(?:(?:verdict|status|result)\s*[:=]\s*|\(\s*(?:verdict|status)\s+)?(:?[A-Za-z][A-Za-z0-9_-]*)",
            line,
            re.IGNORECASE,
        )
        if re.search(r":with[-_]axioms\b", line, re.IGNORECASE):
            verdict = "with_axioms"
            if ("with_axioms", line_no) not in seen_esc:
                seen_esc.add(("with_axioms", line_no))
                escapes.append(RattleEscape("with_axioms", relpath, line_no, raw_line.strip()))
        elif re.search(r":verified\b", line, re.IGNORECASE):
            if verdict == "unknown":
                verdict = "verified"
        elif re.search(r":(?:admitted|with[-_]holes)\b", line, re.IGNORECASE):
            verdict = "admitted"
        elif re.search(r":(?:failed|refuted|unverified)\b", line, re.IGNORECASE):
            verdict = _normalize_verdict(re.search(r":(failed|refuted|unverified)\b", line, re.IGNORECASE).group(1))
        elif vm and re.match(r"^(?:\(\s*)?(?:verdict|status|result)\b", line, re.IGNORECASE):
            verdict = _normalize_verdict(vm.group(1))

        # Source file hint (`source: src/main.rt` / `file: main.rt`)
        sm = re.match(r"^(?:source|file)\s*[:=]\s*\"?([^\s\"]+\.rt)\"?$", line, re.IGNORECASE)
        if sm:
            default_source_ref = sm.group(1)

        # Holes count (`holes: 0`, `holes = 2`, `(holes 1)`)
        hm = re.search(r"\bholes?\s*[:=\s]\s*(\d+)\b", line, re.IGNORECASE)
        if hm:
            hc = int(hm.group(1))
            holes_count = max(holes_count, hc)
            if hc > 0 and ("holes", line_no) not in seen_esc:
                seen_esc.add(("holes", line_no))
                escapes.append(RattleEscape("holes", relpath, line_no, raw_line.strip()))

        # Axioms lines (`axioms: []`, `axioms: [foo, bar]`, `axiom foo`, `(axiom foo)`)
        axm = re.match(r"^(?:\(\s*)?axioms?\s*[:=]\s*(.+?)\)?$", line, re.IGNORECASE)
        if axm:
            rhs = axm.group(1).strip().strip("[]()")
            if rhs and rhs.lower() not in ("0", "none", "empty", "false"):
                for tok in re.split(r"[\s,]+", rhs):
                    t = tok.strip('"\'')
                    if t and not t.isdigit() and t.lower() not in _STANDARD_AXIOMS:
                        if t not in axioms_list:
                            axioms_list.append(t)
        else:
            ax_decl = re.match(r"^(?:\(\s*)?axiom\s+([A-Za-z_][A-Za-z0-9_.-]*)", line)
            if ax_decl:
                aname = ax_decl.group(1)
                if aname.lower() not in _STANDARD_AXIOMS and aname not in axioms_list:
                    axioms_list.append(aname)

        # Escape keywords in `.antt` / `.verdict` / `.axioms` (`admit`, `sorry`, `postulate`)
        for ekind in ("admit", "sorry", "postulate"):
            if re.search(rf"\b{ekind}\b", line):
                # Ignore `admits: 0` or `admit: false`
                if re.search(rf"\b{ekind}s?\s*[:=]\s*(?:0|false|none)\b", line, re.IGNORECASE):
                    continue
                if (ekind, line_no) not in seen_esc:
                    seen_esc.add((ekind, line_no))
                    escapes.append(RattleEscape(ekind, relpath, line_no, raw_line.strip()))

        # Source SHA-256 digests:
        # 1) `<64-hex>  <path.rt>`
        m_sum = re.match(r"^([a-fA-F0-9]{64})\s+([^\s]+)$", line)
        if m_sum:
            source_hashes[m_sum.group(2).strip('"\'')] = m_sum.group(1).lower()
            continue
        # 2) `<path.rt>: <64-hex>` or `<path.rt> = <64-hex>`
        m_kv = re.match(r'^"?([^\s":=]+\.rt)"?\s*[:=]\s*"?([a-fA-F0-9]{64})"?$', line)
        if m_kv:
            source_hashes[m_kv.group(1)] = m_kv.group(2).lower()
            continue
        # 3) `(sha256 "src/main.rt" "<64-hex>")` or `sha256 src/main.rt <64-hex>`
        m_sexp = re.search(
            r'(?:sha256|source_sha256|digest)\s+"?([^\s")]+\.rt)"?\s+"?([a-fA-F0-9]{64})"?',
            line,
            re.IGNORECASE,
        )
        if m_sexp:
            source_hashes[m_sexp.group(1)] = m_sexp.group(2).lower()
            continue
        # 4) `sha256: <64-hex>` or `source_sha256 = <64-hex>`
        m_single = re.search(
            r'(?:sha256|source_sha256|digest)\s*[:=\s]\s*"?([a-fA-F0-9]{64})"?',
            line,
            re.IGNORECASE,
        )
        if m_single:
            target = default_source_ref or _infer_sibling_rt_key(relpath)
            source_hashes[target] = m_single.group(1).lower()

    if axioms_list:
        escapes.append(RattleEscape("custom_axiom", relpath, 1, f"axioms: {', '.join(axioms_list[:6])}"))

    has_holes = (
        holes_count > 0
        or allow_holes
        or verdict == "admitted"
        or any(e.kind in ("admit", "sorry", "holes") for e in escapes)
    )
    has_custom_axioms = (
        bool(axioms_list)
        or allow_axioms
        or verdict == "with_axioms"
        or any(e.kind in ("postulate", "with_axioms", "allow_axioms", "custom_axiom") for e in escapes)
    )

    receipt = RattleReceipt(
        file=relpath,
        verdict=verdict,
        axioms=axioms_list,
        source_hashes=source_hashes,
        has_holes=has_holes,
        has_custom_axioms=has_custom_axioms,
        raw=content,
        kind=kind,
        flags=flags,
        holes_count=holes_count,
    )
    return receipt, escapes, None, None


def _strip_manifest_comment(line: str) -> str:
    """Strip `;` or `//` comments from text manifests outside double-quoted strings."""
    out: List[str] = []
    in_str = False
    escaped = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_str:
            out.append(ch)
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
            out.append(ch)
            i += 1
            continue
        if ch == ";" or (ch == "/" and i + 1 < n and line[i + 1] == "/"):
            break
        out.append(ch)
        i += 1
    return "".join(out)


def parse_rattle_ir(
    rattle_files: Dict[str, str],
    rattle_manifests: Optional[Dict[str, str]] = None,
) -> RattleIR:
    """Parse Solana Rattle `.rt` sources and AnTT manifests into `RattleIR`."""
    manifests = dict(rattle_manifests or {})
    ir = RattleIR(
        files=dict(rattle_files),
        manifests=manifests,
        toolchain=check_rattle_toolchain(),
    )

    for relpath, source in sorted(rattle_files.items()):
        prog = _parse_single_rattle_program(relpath, source)
        ir.programs.append(prog)
        ir.source_hashes[relpath] = prog.sha256
        ir.escapes.extend(prog.escapes)

    for relpath, content in sorted(manifests.items()):
        receipt, m_escapes, proj_dict, err = _parse_manifest(relpath, content)
        if proj_dict is not None and not ir.project_manifest:
            ir.project_manifest = proj_dict
        if err is not None:
            ir.manifest_errors[relpath] = err
        if receipt is not None:
            ir.receipts.append(receipt)
        ir.escapes.extend(m_escapes)

    return ir
