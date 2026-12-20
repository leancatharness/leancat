"""Cross-language Lean 4 equivalence engine across Rattle (.rt), Rootbit (.root), and Rust (.rs)."""
from __future__ import annotations

import errno
import math
import os
import re
import shutil
import stat
import subprocess
import tempfile
import unicodedata
from pathlib import Path, PurePosixPath
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat.common import (
    MAX_AUDIT_FILE_BYTES,
    SKIP_DIRS,
    digest,
    read_regular_file_nosymlink,
    safe_parse_int,
    sanitized_lean_env,
)
from leancat.verify import (
    ALLOWED_AXIOMS,
    audit_lean_source_safety,
    find_lean_command,
    parse_axiom_output,
)

EQUIV_FORMAT = "leancat.equiv.v1"
SUPPORTED_EQUIV_LANGUAGES = frozenset({"rattle", "rootbit", "rust"})

_U64_MAX = 18446744073709551615
_CONTROL_CHAR_RE = re.compile(r"[\x00-\x1f\x7f]")
_URL_SCHEME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*://")
_EXT_TO_LANG: Dict[str, str] = {
    ".rt": "rattle",
    ".root": "rootbit",
    ".rs": "rust",
}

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
    "native_decide", "csimp", "run_cmd", "U64_MAX", "inDomain", "leftModel", "rightModel",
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

__all__ = [
    "EQUIV_FORMAT",
    "SUPPORTED_EQUIV_LANGUAGES",
    "extract_comparable_kernel",
    "synthesize_equivalence_lean",
    "run_equivalence_check",
]


# ---------------------------------------------------------------------------
# Safe Sanitization & Path Jail Helpers
# ---------------------------------------------------------------------------


def _sanitize_ident(raw: Any, default: str = "kernel") -> str:
    """Convert an arbitrary identifier into a safe, reserved-word-free Lean 4 identifier."""
    text = str(raw or "").strip()
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", text)
    cleaned = re.sub(r"_+", "_", cleaned).strip("_")
    if not cleaned:
        cleaned = default
    if cleaned[0].isdigit():
        cleaned = f"eq_{cleaned}"
    low = cleaned.lower()
    if cleaned in _LEAN4_RESERVED or any(tok in low for tok in _FORBIDDEN_SUBSTRINGS):
        cleaned = f"eq_{re.sub(r'[^A-Za-z0-9]', '', cleaned) or default}"
        for tok in _FORBIDDEN_SUBSTRINGS:
            if tok in cleaned.lower():
                cleaned = f"eq_{default}"
                break
    return cleaned


def _nonneg_int(val: Any, name: str) -> int:
    if isinstance(val, bool):
        raise ValueError(f"invalid boolean for {name}: {val!r}")
    out = safe_parse_int(val)
    if out is None:
        raise ValueError(f"invalid or oversized integer for {name}: {val!r}")
    if out < 0:
        raise ValueError(f"invalid negative integer for {name}: {out}")
    return out


def _has_unsafe_filename_chars(name: str) -> bool:
    """Return True if a path/filename contains ASCII control chars, newlines, or Unicode Cc/Cf (bidi)."""
    return bool(_CONTROL_CHAR_RE.search(name)) or any(
        unicodedata.category(ch) in ("Cc", "Cf") for ch in name
    )


def _sanitize_lean_comment(value: Any) -> str:
    """Sanitize untrusted text for safe single-line Lean `--` comment interpolation."""
    text = str(value or "")
    cleaned = "".join(
        ""
        if (
            ch in "\r\n"
            or ord(ch) < 0x20
            or ord(ch) == 0x7F
            or unicodedata.category(ch) in ("Cc", "Cf")
        )
        else ch
        for ch in text
    )
    while "/-" in cleaned or "-/" in cleaned:
        cleaned = cleaned.replace("/-", "_").replace("-/", "_")
    return cleaned.strip()


def _is_macos_system_symlink(path: Path) -> bool:
    if not path.is_symlink():
        return False
    try:
        st = os.lstat(path)
        target = os.readlink(path)
        if st.st_uid == 0 and (
            (str(path) == "/tmp" and target == "private/tmp")
            or (str(path) == "/var" and target == "private/var")
        ):
            return True
    except OSError:
        return False
    return False


def _is_within_root(path: Path, root: Path) -> bool:
    try:
        path.relative_to(root)
        return True
    except ValueError:
        return False


def _has_symlink_component_under(candidate: Path, root: Path) -> bool:
    """Return True if `candidate` or any component down to `root` is a symlink."""
    # Walk from the un-resolved path upwards so `a/sym/../b` still catches `sym` if present
    cur = Path(os.path.abspath(str(candidate)))
    stop_resolved = root.resolve(strict=False)
    # Also inspect raw parts before normalization in case of `symlink/..`
    raw_cur = candidate
    for _ in range(128):
        if raw_cur.is_symlink() and not _is_macos_system_symlink(raw_cur):
            return True
        if raw_cur.parent == raw_cur:
            break
        try:
            if raw_cur.resolve(strict=False) == stop_resolved:
                break
        except OSError:
            pass
        raw_cur = raw_cur.parent

    for _ in range(128):
        if cur.is_symlink() and not _is_macos_system_symlink(cur):
            return True
        try:
            if cur.resolve(strict=False) == stop_resolved:
                return False
        except OSError:
            pass
        parent = cur.parent
        if parent == cur:
            return False
        cur = parent
    return True


def _reject_unjailed_symlink(target: Path) -> None:
    if target.is_symlink() and not _is_macos_system_symlink(target):
        raise ValueError(f"Access denied: symlink path is not permitted: {target}")
    abs_p = Path(os.path.abspath(str(target)))
    if abs_p.is_symlink() and not _is_macos_system_symlink(abs_p):
        raise ValueError(f"Access denied: symlink path is not permitted: {target}")
    for anc in abs_p.parents:
        if anc == Path(anc.anchor):
            break
        if anc.is_symlink() and not _is_macos_system_symlink(anc):
            raise ValueError(f"Access denied: symlink ancestor is not permitted: {anc}")


def _read_regular_unjailed(file_path: Path, max_bytes: int = MAX_AUDIT_FILE_BYTES) -> bytes:
    """Read a regular local file using O_NOFOLLOW without traversing leaf symlinks."""
    _reject_unjailed_symlink(file_path)
    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(file_path, flags)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"Access denied: symlink path is not permitted: {file_path}") from exc
        raise ValueError(f"cannot read target file {file_path}: {exc}") from exc
    with os.fdopen(fd, "rb") as handle:
        st = os.fstat(handle.fileno())
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"expected a regular local file: {file_path}")
        raw = handle.read(max_bytes + 1)
    if len(raw) > max_bytes:
        raise ValueError(f"file exceeds maximum allowed size ({max_bytes} bytes): {file_path}")
    return raw


def _find_primary_source_in_dir(dir_path: Path) -> Path:
    """Pick the primary .rt, .root, or .rs file inside a target directory (symlink-safe)."""
    preferred = (
        "src/main.rt",
        "main.rt",
        "src/main.root",
        "main.root",
        "src/lib.rs",
        "src/main.rs",
        "lib.rs",
        "main.rs",
    )
    for rel in preferred:
        cand = dir_path / rel
        if cand.exists() and not cand.is_symlink() and cand.is_file():
            return cand

    found: List[Path] = []
    saw_unsafe_source = False
    for root_s, dirs, files in os.walk(dir_path, followlinks=False):
        safe_dirs: List[str] = []
        for d in sorted(dirs):
            if d in SKIP_DIRS or (Path(root_s) / d).is_symlink():
                continue
            if _has_unsafe_filename_chars(d):
                saw_unsafe_source = True
                continue
            safe_dirs.append(d)
        dirs[:] = safe_dirs
        for fname in sorted(files):
            ext = Path(fname).suffix.lower()
            if ext in _EXT_TO_LANG:
                if _has_unsafe_filename_chars(fname):
                    saw_unsafe_source = True
                    continue
                p = Path(root_s) / fname
                if not p.is_symlink():
                    found.append(p)
    if not found:
        if saw_unsafe_source:
            raise ValueError(
                f"refusing source file with control characters or newlines in directory: {dir_path}"
            )
        raise ValueError(
            f"no supported source file (.rt, .root, .rs) found in directory: {dir_path}"
        )
    return found[0]


def _load_target_source(
    raw_target: str,
    *,
    allowed_root: Optional[Path] = None,
) -> Tuple[str, str, str, str]:
    """Safely load a target file or directory, returning `(source, language, display_filename, sha256)`."""
    if not isinstance(raw_target, str) or not raw_target.strip():
        raise ValueError("Target path must be a non-empty string.")
    if _has_unsafe_filename_chars(raw_target):
        raise ValueError("Target path contains invalid control characters, bidi controls, or NUL bytes.")
    cleaned = raw_target.strip()
    if _URL_SCHEME_RE.match(cleaned) or cleaned.startswith("git@"):
        raise ValueError("Remote URL targets are not supported for equivalence checks.")

    raw_path = Path(cleaned).expanduser()

    if allowed_root is not None:
        jail_root = Path(allowed_root).resolve(strict=True)
        if not jail_root.is_dir():
            raise ValueError(f"Configured allowed_root is not a directory: {allowed_root}")

        if raw_path.is_absolute():
            candidate = raw_path
        else:
            candidate = jail_root / raw_path

        # Reject symlink components BEFORE resolving so symlink escapes are always blocked
        if _has_symlink_component_under(candidate, jail_root):
            raise ValueError(f"Access denied: symlink path is not permitted: {cleaned!r}")

        probed = candidate.resolve(strict=False)
        if not _is_within_root(probed, jail_root):
            raise ValueError(
                f"Access denied: path {cleaned!r} escapes configured workspace root."
            )
        try:
            resolved = candidate.resolve(strict=True)
        except OSError as exc:
            raise ValueError(f"Target path does not exist: {cleaned!r}") from exc
        if not _is_within_root(resolved, jail_root):
            raise ValueError(
                f"Access denied: path {cleaned!r} escapes configured workspace root."
            )

        if resolved.is_dir():
            resolved = _find_primary_source_in_dir(resolved)
            if _has_symlink_component_under(resolved, jail_root):
                raise ValueError(f"Access denied: symlink path is not permitted: {resolved}")
            if not _is_within_root(resolved.resolve(strict=True), jail_root):
                raise ValueError(f"Access denied: resolved file escapes workspace root: {cleaned!r}")

        ext = resolved.suffix.lower()
        if ext not in _EXT_TO_LANG:
            raise ValueError(
                f"Unsupported file extension {ext!r} for {cleaned!r}; expected .rt, .root, or .rs."
            )
        rel_posix = PurePosixPath(*resolved.relative_to(jail_root).parts).as_posix()
        raw_bytes = read_regular_file_nosymlink(jail_root, rel_posix, max_bytes=MAX_AUDIT_FILE_BYTES)
        if len(raw_bytes) > MAX_AUDIT_FILE_BYTES:
            raise ValueError(f"file exceeds maximum allowed size: {rel_posix}")
        source = raw_bytes.decode("utf-8", errors="replace")
        return source, _EXT_TO_LANG[ext], rel_posix, digest(raw_bytes)

    # Unjailed CLI mode (still rejects symlinks via O_NOFOLLOW)
    candidate = raw_path if raw_path.is_absolute() else (Path.cwd() / raw_path)
    _reject_unjailed_symlink(candidate)
    if not candidate.exists():
        raise ValueError(f"Target path does not exist: {cleaned!r}")
    if candidate.is_dir():
        candidate = _find_primary_source_in_dir(candidate)
        _reject_unjailed_symlink(candidate)
    if _has_unsafe_filename_chars(candidate.name):
        raise ValueError("Target filename contains invalid control characters or newlines.")
    ext = candidate.suffix.lower()
    if ext not in _EXT_TO_LANG:
        raise ValueError(
            f"Unsupported file extension {ext!r} for {cleaned!r}; expected .rt, .root, or .rs."
        )
    raw_bytes = _read_regular_unjailed(candidate, max_bytes=MAX_AUDIT_FILE_BYTES)
    source = raw_bytes.decode("utf-8", errors="replace")
    return source, _EXT_TO_LANG[ext], candidate.name, digest(raw_bytes)


# ---------------------------------------------------------------------------
# Source Preprocessing & Language-Agnostic Kernel Extraction
# ---------------------------------------------------------------------------


def _normalize_language(language: str, filename: str = "") -> str:
    lang = str(language or "").strip().lower().lstrip(".")
    if lang in {"rt", "rattle"}:
        return "rattle"
    if lang in {"root", "rootbit"}:
        return "rootbit"
    if lang in {"rs", "rust"}:
        return "rust"
    ext = Path(filename or "").suffix.lower()
    if ext in _EXT_TO_LANG:
        return _EXT_TO_LANG[ext]
    raise ValueError(f"unsupported language {language!r}; expected 'rattle', 'rootbit', or 'rust'")


def _strip_comments(source: str, language: str) -> str:
    """Strip line and block comments cleanly without breaking line structure."""
    if language == "rootbit":
        out_lines: List[str] = []
        for line in source.splitlines():
            # Strip // or # comments
            idx = len(line)
            for marker in ("//", "#"):
                pos = line.find(marker)
                if pos != -1 and pos < idx:
                    idx = pos
            out_lines.append(line[:idx])
        return "\n".join(out_lines)

    # Rust / Rattle: strip /* ... */ (nested) and // ...
    res: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                res.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                res.append("  ")
                i += 2
            elif ch == "\n":
                res.append("\n")
                i += 1
            else:
                res.append(" ")
                i += 1
            continue
        if in_str:
            res.append(ch)
            if ch == "\\" and i + 1 < n:
                res.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            res.append(ch)
            i += 1
        elif ch == "/" and nxt == "/":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "*":
            block_depth = 1
            res.append("  ")
            i += 2
        else:
            res.append(ch)
            i += 1
    return "".join(res)


def _extract_brace_block(text: str, open_idx: int) -> str:
    depth = 0
    i = open_idx
    n = len(text)
    while i < n:
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return text[open_idx + 1 : i]
        i += 1
    return text[open_idx + 1 :]


def _isolate_fn_slice(source: str, language: str, fn_name: Optional[str]) -> Tuple[str, str]:
    """Return `(slice_text, resolved_fn_name)` focusing on `fn_name` if specified."""
    if not fn_name:
        if language == "rootbit":
            m = re.search(r"^\s*program\s+([A-Za-z_][A-Za-z0-9_]*)", source, re.MULTILINE)
            return source, (m.group(1) if m else "program")
        m = re.search(r"\b(?:pub\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(", source)
        return source, (m.group(1) if m else "kernel")

    target = fn_name.strip()
    # Check opcode slice selector like `op0`, `op_0`, `op1`, `op2`, `op3`
    op_m = re.fullmatch(r"op_?(\d+)", target, re.IGNORECASE)
    op_num = safe_parse_int(op_m.group(1)) if op_m else None
    if op_num is not None:
        if language == "rattle":
            # Keep preamble guards + the matching `if op == N { ... }` branch (or final fallback for op == 3)
            lines = source.splitlines()
            preamble: List[str] = []
            matched_branch: List[str] = []
            branch_re = re.compile(rf"\bif\s+op\s*==\s*{op_num}\b")
            any_op_re = re.compile(r"\bif\s+op\s*==\s*\d+\b")
            saw_any_op = False
            for ln in lines:
                if branch_re.search(ln):
                    matched_branch.append(ln)
                    saw_any_op = True
                elif any_op_re.search(ln):
                    saw_any_op = True
                elif not saw_any_op:
                    preamble.append(ln)
            if not matched_branch and saw_any_op:
                # Fallback tail expression after last `if op == ...`
                for ln in reversed(lines):
                    s = ln.strip()
                    if s and s != "}" and not any_op_re.search(s):
                        matched_branch.append(ln)
                        break
            if matched_branch:
                return "\n".join(preamble + matched_branch), f"op{op_num}"
        elif language == "rootbit":
            lines = source.splitlines()
            preamble_rb: List[str] = []
            branch_rb: List[str] = []
            in_target = False
            depth = 0
            found_op_re = re.compile(rf"^\s*if\s+op\s*==\s*{op_num}\b")
            for ln in lines:
                s = ln.strip()
                if not in_target:
                    if found_op_re.match(s):
                        in_target = True
                        depth = 1
                        branch_rb.append(ln)
                    elif not re.match(r"^\s*if\s+op\b", s) and not branch_rb:
                        preamble_rb.append(ln)
                else:
                    if re.match(r"^\s*if\b", s):
                        depth += 1
                    elif s == "else" and depth == 1:
                        break
                    elif s == "end":
                        depth -= 1
                        if depth <= 0:
                            break
                    branch_rb.append(ln)
            if branch_rb:
                return "\n".join(preamble_rb + branch_rb), f"op{op_num}"

    if language == "rootbit":
        # Look for `fn <target>(...)` ... `end`
        fn_re = re.compile(rf"^\s*fn\s+{re.escape(target)}\b")
        lines = source.splitlines()
        for idx, ln in enumerate(lines):
            if fn_re.match(ln):
                block = [ln]
                if "=" in ln and not ln.strip().endswith("="):
                    return ln, target
                depth = 1
                for sub in lines[idx + 1 :]:
                    s = sub.strip()
                    block.append(sub)
                    if re.match(r"^\s*if\b", s):
                        depth += 1
                    elif s == "end":
                        depth -= 1
                        if depth <= 0:
                            break
                return "\n".join(block), target
        return source, target

    # Rust / Rattle: locate `fn <target>(...) { ... }`
    pat = re.compile(rf"\b(?:pub\s+)?fn\s+{re.escape(target)}\s*(?:<[^>]*>)?\s*\(")
    m = pat.search(source)
    if m:
        brace_pos = source.find("{", m.end())
        if brace_pos != -1:
            sig = source[m.start() : brace_pos]
            body = _extract_brace_block(source, brace_pos)
            # Also collect top-level `const` declarations from the file
            consts = re.findall(
                r"^\s*(?:pub\s+)?const\s+[A-Za-z_][A-Za-z0-9_]*\s*:\s*[^=]+=\s*[^;]+;",
                source,
                re.MULTILINE,
            )
            prefix = "\n".join(consts) + "\n" if consts else ""
            return f"{prefix}{sig} {{\n{body}\n}}", target

    return source, target


def _normalize_numeric_literals(text: str) -> str:
    """Strip underscores in integer literals (e.g., `10_000` -> `10000`, `10_000u64` -> `10000`)."""
    def _repl(m: re.Match[str]) -> str:
        digits = m.group(1).replace("_", "")
        return digits
    return re.sub(r"\b(\d[\d_]*)(?:u8|u16|u32|u64|u128|usize|i64|i128)?\b", _repl, text)


def _extract_constants(text: str) -> Dict[str, int]:
    """Extract constant integer bindings (`const NAME: u64 = 30;`, `let fee_bps = 30;`)."""
    consts: Dict[str, int] = {}
    for m in re.finditer(
        r"\b(?:const|let(?:\s+mut)?|var)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*:\s*[A-Za-z0-9_<>]+)?\s*=\s*(\d+)\b",
        text,
    ):
        name = m.group(1)
        # Skip loop counters or mutable accumulators initialized to 0/1 unless clearly constant-named
        val = safe_parse_int(m.group(2))
        if val is None:
            continue
        if name.isupper() or name in {
            "fee_bps", "bps", "scale", "denom", "denominator", "fee_num", "fee_den",
            "fee_rate", "rate_bps", "max_bps", "precision", "offset", "virtual_offset",
            "min_val", "max_val", "lo", "hi", "low", "high",
        }:
            consts[name] = val
    return consts


def _substitute_constants(text: str, consts: Dict[str, int]) -> str:
    if not consts:
        return text
    out = text
    for k, v in sorted(consts.items(), key=lambda kv: -len(kv[0])):
        out = re.sub(rf"\b{re.escape(k)}\b", str(v), out)
    return out


def _strip_rust_wrappers(expr: str) -> str:
    """Normalize Rust casts and checked arithmetic methods into plain algebraic expressions."""
    s = expr
    # Remove `as u128`, `as u64`, `as usize`
    s = re.sub(r"\bas\s+(?:u8|u16|u32|u64|u128|usize|i64|i128)\b", "", s)
    # Remove `.try_into().ok()`, `.unwrap()`, `.ok()?`, `?`
    s = re.sub(r"\.try_into\s*\(\s*\)(?:\.ok\s*\(\s*\)|\.unwrap\s*\(\s*\))?", "", s)
    s = re.sub(r"\.(?:ok|unwrap)\s*\(\s*\)", "", s)
    # Normalize `.checked_mul(X)?` / `.saturating_mul(X)` -> `* (X)` (iteratively for nested chains)
    for _ in range(4):
        s_new = re.sub(r"\.(?:checked_mul|saturating_mul|wrapping_mul)\s*\(([^()]+)\)\??", r" * (\1)", s)
        s_new = re.sub(r"\.(?:checked_div)\s*\(([^()]+)\)\??", r" / (\1)", s_new)
        s_new = re.sub(r"\.(?:checked_add|saturating_add|wrapping_add)\s*\(([^()]+)\)\??", r" + (\1)", s_new)
        s_new = re.sub(r"\.(?:checked_sub|saturating_sub|wrapping_sub)\s*\(([^()]+)\)\??", r" - (\1)", s_new)
        if s_new == s:
            break
        s = s_new
    s = s.replace("?", "")
    # Unwrap trivial single-atom parens like `(1)`, `(d)`, or `(d - 1)`
    for _ in range(4):
        s_new = re.sub(r"\(\s*([A-Za-z_][A-Za-z0-9_.]*|\d+)\s*\)", r"\1", s)
        s_new = re.sub(r"\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*-\s*1\s*\)", r"\1 - 1", s_new)
        if s_new == s:
            break
        s = s_new
    return s


def _extract_domain_bounds(text: str) -> Dict[str, Any]:
    """Extract explicit positivity and finite numeric bounds from requires/guards."""
    # Positive guards: `x > 0`, `x >= 1`, `x != 0`, `if x == 0 { return ... }`
    requires_positive = bool(
        re.search(
            r"\b(?:require\s+[A-Za-z_][A-Za-z0-9_.]*\s*(?:>\s*0|>=\s*1|!=\s*0)"
            r"|if\s+[^;{\n]*\b[A-Za-z_][A-Za-z0-9_.]*\s*==\s*0\b"
            r"|requires\s*\{[^}]*(?:>\s*0|>=\s*1|!=\s*0)"
            r"|[A-Za-z_][A-Za-z0-9_.]*\s*>\s*0\b"
            r"|[A-Za-z_][A-Za-z0-9_.]*\s*>=\s*1\b)",
            text,
        )
    )

    # Explicit upper caps from guards: `x <= N`, `if x > N { return ... }`, `type T = u64 lo..hi`
    upper_caps: List[int] = []
    lower_caps: List[int] = []

    for m in re.finditer(r"\btype\s+[A-Za-z_][A-Za-z0-9_]*\s*=\s*u(?:8|64)\s+(\d+)\s*\.\.\s*(\d+)\b", text):
        lo_v = safe_parse_int(m.group(1))
        hi_v = safe_parse_int(m.group(2))
        if lo_v is not None and hi_v is not None:
            lower_caps.append(lo_v)
            upper_caps.append(hi_v)

    for m in re.finditer(r"\b(?:require|requires\s*\{[^}]*)\s*[A-Za-z_][A-Za-z0-9_.]*\s*<=\s*(\d+)\b", text):
        v = safe_parse_int(m.group(1))
        if v is not None and v >= 2:
            upper_caps.append(v)
    for m in re.finditer(r"\b(?:require|requires\s*\{[^}]*)\s*[A-Za-z_][A-Za-z0-9_.]*\s*>=\s*(\d+)\b", text):
        v = safe_parse_int(m.group(1))
        if v is not None:
            lower_caps.append(v)

    # Rattle/Rust rejection guards: `if x > 10000 { return ... }` or `if x < 1 { return ... }`
    for m in re.finditer(r"\bif\s+[^{}\n]*\b[A-Za-z_][A-Za-z0-9_.]*\s*>\s*(\d+)\b[^{}\n]*\{\s*return\b", text):
        v = safe_parse_int(m.group(1))
        if v is not None and v >= 2:
            upper_caps.append(v)
    for m in re.finditer(r"\bif\s+[^{}\n]*\b[A-Za-z_][A-Za-z0-9_.]*\s*<\s*(\d+)\b[^{}\n]*\{\s*return\b", text):
        v = safe_parse_int(m.group(1))
        if v is not None:
            lower_caps.append(v)

    # Rust `require_lte!(x, N)` / `require_gte!(x, N)` / `(lo..=hi).contains`
    for m in re.finditer(r"\(\s*(\d+)\s*\.\.=\s*(\d+)\s*\)\.contains\b", text):
        lo_v = safe_parse_int(m.group(1))
        hi_v = safe_parse_int(m.group(2))
        if lo_v is not None and hi_v is not None:
            lower_caps.append(lo_v)
            upper_caps.append(hi_v)
    for m in re.finditer(r"\brequire_lte!\s*\(\s*[^,]+,\s*(\d+)\b", text):
        v = safe_parse_int(m.group(1))
        if v is not None:
            upper_caps.append(v)
    for m in re.finditer(r"\brequire_gte!\s*\(\s*[^,]+,\s*(\d+)\b", text):
        v = safe_parse_int(m.group(1))
        if v is not None:
            lower_caps.append(v)

    # Also plain `x <= N` inside `requires { ... }` blocks (multi-clause)
    for req_blk in re.findall(r"\brequires\s*\{([^}]*)\}", text):
        for m in re.finditer(r"\b[A-Za-z_][A-Za-z0-9_.]*\s*<=\s*(\d+)\b", req_blk):
            v = safe_parse_int(m.group(1))
            if v is not None and v >= 2:
                upper_caps.append(v)
        for m in re.finditer(r"\b[A-Za-z_][A-Za-z0-9_.]*\s*>=\s*(\d+)\b", req_blk):
            v = safe_parse_int(m.group(1))
            if v is not None:
                lower_caps.append(v)
        if re.search(r">\s*0\b|>=\s*1\b|!=\s*0\b", req_blk):
            requires_positive = True

    min_input = max(lower_caps) if lower_caps else (1 if requires_positive else 0)
    # Use the smallest explicit finite upper bound if present (filtering out opcode caps like op <= 10)
    non_op_uppers = [u for u in upper_caps if u >= 16]
    max_input = min(non_op_uppers) if non_op_uppers else None

    return {
        "requires_positive": requires_positive,
        "min_input": min_input,
        "max_input": max_input,
        "explicit_bounds": bool(non_op_uppers or lower_caps),
    }


def extract_comparable_kernel(
    source: str,
    language: str,
    filename: str,
    fn_name: Optional[str] = None,
) -> Dict[str, Any]:
    """Extract a canonical numeric/state kernel IR from a Rattle, Rootbit, or Rust source.

    Returns a JSON-serializable dict describing:
    - `family`: operation family (`bps_fee`, `muldiv`, `amm_swap_out`, `balance_transfer`,
      `clamped_range`, `pro_rata_share`, `div_mul_order`, `arithmetic_binary`, or `unknown`)
    - `params`: exact integer/string parameters (fee_num, scale, rounding, bounds, etc.)
    - `rounding`: `"floor"` | `"ceil"` | `"strict"` | `"exact"`
    - `domain`: extracted input domain bounds (`requires_positive`, `min_input`, `max_input`, `explicit_bounds`)
    - `expression`: normalized matched formula string
    """
    lang = _normalize_language(language, filename)
    stripped = _strip_comments(source or "", lang)
    sliced, resolved_fn = _isolate_fn_slice(stripped, lang, fn_name)
    norm = _normalize_numeric_literals(sliced)
    consts = _extract_constants(norm)
    sub = _substitute_constants(norm, consts)
    expr_text = _strip_rust_wrappers(sub)
    compact = re.sub(r"\s+", " ", expr_text).strip()
    domain = _extract_domain_bounds(sub)

    base: Dict[str, Any] = {
        "filename": str(filename),
        "language": lang,
        "fn_name": resolved_fn,
        "domain": domain,
    }

    # 1. Div-before-mul vs Mul-before-div explicit pattern: `(a / b) * c`
    m_dbm = re.search(
        r"\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*/\s*([A-Za-z_][A-Za-z0-9_.]*|\d+)\s*\)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*|\d+)",
        compact,
    )
    if m_dbm:
        # Exclude remainder check `x - (x / y) * y` (which is modulo)
        start = max(0, m_dbm.start() - 12)
        prefix = compact[start : m_dbm.start()]
        if not re.search(r"-\s*$", prefix):
            return {
                **base,
                "family": "div_mul_order",
                "rounding": "floor",
                "params": {"order": "div_before_mul"},
                "expression": m_dbm.group(0),
            }

    # 2. Constant-product AMM swap output:
    # 2a. Fee-adjusted Uniswap-v2 formula (any factor order in numerator & denominator):
    #     e.g. `(y * (dx * 997)) / (x * 1000 + dx * 997)`, `(dx * 997 * ry) / (rx * 1000 + dx * 997)`,
    #          `(997 * dx * ry) / (1000 * rx + 997 * dx)`, `((dx * 9970) * ry) / (rx * 10000 + dx * 9970)`
    _ID = r"[A-Za-z_][A-Za-z0-9_.]*"
    _TERM = rf"\(?\s*(?:{_ID}\s*\*\s*(\d+)|(\d+)\s*\*\s*{_ID})\s*\)?"
    _NUM_PAT = (
        rf"\(?\s*(?:"
        rf"\(?\s*{_ID}\s*\*\s*{_ID}\s*\)?\s*\*\s*(\d+)"
        rf"|\(?\s*{_ID}\s*\*\s*(\d+)\s*\)?\s*\*\s*{_ID}"
        rf"|\(?\s*(\d+)\s*\*\s*{_ID}\s*\)?\s*\*\s*{_ID}"
        rf"|{_ID}\s*\*\s*\(\s*{_ID}\s*\*\s*(\d+)\s*\)"
        rf"|{_ID}\s*\*\s*\(\s*(\d+)\s*\*\s*{_ID}\s*\)"
        rf")\s*\)?"
    )
    m_amm_fee = re.search(
        rf"{_NUM_PAT}\s*/\s*\(\s*{_TERM}\s*\+\s*{_TERM}\s*\)",
        compact,
    )
    if m_amm_fee:
        num_ints = [v for g in m_amm_fee.groups()[:5] if g is not None for v in (safe_parse_int(g),) if v is not None]
        den1_ints = [v for g in m_amm_fee.groups()[5:7] if g is not None for v in (safe_parse_int(g),) if v is not None]
        den2_ints = [v for g in m_amm_fee.groups()[7:9] if g is not None for v in (safe_parse_int(g),) if v is not None]
        if num_ints and den1_ints and den2_ints:
            keep_cand = num_ints[0]
            d1, d2 = den1_ints[0], den2_ints[0]
            scale_cand = d2 if d1 == keep_cand else (d1 if d2 == keep_cand else 0)
            if scale_cand > keep_cand > 0:
                return {
                    **base,
                    "family": "amm_swap_out",
                    "rounding": "floor",
                    "params": {
                        "keep_num": keep_cand,
                        "fee_num": scale_cand - keep_cand,
                        "scale": scale_cand,
                    },
                    "expression": m_amm_fee.group(0),
                }

    # Also match `let dx_fee = dx * 997; (y * dx_fee) / (x * 1000 + dx_fee)` (either add order)
    for m_keep in re.finditer(rf"\b({_ID})\s*=\s*(?:{_ID}\s*\*\s*(\d+)|(\d+)\s*\*\s*{_ID})\b", compact):
        alias = m_keep.group(1)
        keep_val = safe_parse_int(m_keep.group(2) if m_keep.group(2) is not None else m_keep.group(3))
        if keep_val is None:
            continue
        m_den = re.search(
            rf"/\s*\(\s*(?:{_TERM}\s*\+\s*{re.escape(alias)}|{re.escape(alias)}\s*\+\s*{_TERM})\s*\)",
            compact,
        )
        if m_den:
            s_vals = [v for g in m_den.groups() if g is not None for v in (safe_parse_int(g),) if v is not None]
            if s_vals and s_vals[0] > keep_val > 0:
                scale_val = s_vals[0]
                return {
                    **base,
                    "family": "amm_swap_out",
                    "rounding": "floor",
                    "params": {
                        "keep_num": keep_val,
                        "fee_num": scale_val - keep_val,
                        "scale": scale_val,
                    },
                    "expression": f"(y * (dx * {keep_val})) / (x * {scale_val} + dx * {keep_val})",
                }

    # 2b. No-fee constant-product swap output: `x * y / (z + x)` or `y * e / (x + e)` or `muldiv(y, e, x + e)`
    m_amm_nofee_ceil = re.search(
        r"(?:\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\+\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\+\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\)\s*-\s*1\s*\)\s*/\s*\(\s*\3\s*\+\s*\4\s*\)"
        r"|muldiv_up\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\+\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\))",
        compact,
    )
    if m_amm_nofee_ceil:
        return {
            **base,
            "family": "amm_swap_out",
            "rounding": "ceil",
            "params": {"keep_num": 1000, "fee_num": 0, "scale": 1000},
            "expression": m_amm_nofee_ceil.group(0),
        }

    m_amm_nofee = re.search(
        r"(?:\(?\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\)?\s*/\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\+\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\)"
        r"|muldiv\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\+\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\))",
        compact,
    )
    if m_amm_nofee:
        g = m_amm_nofee.groups()
        a_v, b_v, c_v, d_v = (g[0], g[1], g[2], g[3]) if g[0] is not None else (g[4], g[5], g[6], g[7])
        # Constant-product swap has one of the numerator factors appearing in the denominator sum (e.g. `x * y / (z + x)` or `y * e / (x + e)`)
        if a_v in {c_v, d_v} or b_v in {c_v, d_v}:
            return {
                **base,
                "family": "amm_swap_out",
                "rounding": "floor",
                "params": {"keep_num": 1000, "fee_num": 0, "scale": 1000},
                "expression": m_amm_nofee.group(0),
            }

    # 3. Pro-rata vault shares: `(deposit * (total_supply + offset)) / (total_assets + offset)`
    m_share_off = re.search(
        r"\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\+\s*(\d+)\s*\)\s*\)\s*/\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\+\s*(\d+)\s*\)",
        compact,
    )
    if m_share_off:
        off1 = safe_parse_int(m_share_off.group(1))
        off2 = safe_parse_int(m_share_off.group(2))
        if off1 is not None and off1 == off2:
            return {
                **base,
                "family": "pro_rata_share",
                "rounding": "floor",
                "params": {"virtual_offset": off1},
                "expression": m_share_off.group(0),
            }
    if re.search(r"\b(?:total_supply|total_assets|shares|minted)\b", compact, re.IGNORECASE):
        m_sh_ceil = re.search(
            r"(?:muldiv_up\s*\([^)]+\)|\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*[A-Za-z_][A-Za-z0-9_.]*\s*\+\s*[A-Za-z_][A-Za-z0-9_.]*\s*-\s*1\s*\)\s*/\s*[A-Za-z_][A-Za-z0-9_.]*|\.div_ceil\s*\()",
            compact,
        )
        if m_sh_ceil:
            return {
                **base,
                "family": "pro_rata_share",
                "rounding": "ceil",
                "params": {"virtual_offset": 0},
                "expression": m_sh_ceil.group(0),
            }
        m_sh_floor = re.search(
            r"(?:muldiv\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*\)|\(?\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*[A-Za-z_][A-Za-z0-9_.]*\s*\)?\s*/\s*[A-Za-z_][A-Za-z0-9_.]*)",
            compact,
        )
        if m_sh_floor:
            return {
                **base,
                "family": "pro_rata_share",
                "rounding": "floor",
                "params": {"virtual_offset": 0},
                "expression": m_sh_floor.group(0),
            }

    # 4. BPS / Scaled Fee Arithmetic:
    # 4a. Net-after-fee: `x * (SCALE - FEE) / SCALE` or `x - (x * FEE) / SCALE` or `x - (x * FEE + SCALE - 1) / SCALE`
    m_net_sub_ceil = re.search(
        r"([A-Za-z_][A-Za-z0-9_.]*)\s*-\s*\(\s*\1\s*\*\s*(\d+)\s*\+\s*(\d+)\s*\)\s*/\s*(\d+)",
        compact,
    )
    if m_net_sub_ceil:
        fee_num = safe_parse_int(m_net_sub_ceil.group(2))
        add_term = safe_parse_int(m_net_sub_ceil.group(3))
        scale = safe_parse_int(m_net_sub_ceil.group(4))
        if (
            fee_num is not None
            and add_term is not None
            and scale is not None
            and add_term == scale - 1
            and 0 < fee_num < scale
        ):
            return {
                **base,
                "family": "bps_fee",
                "rounding": "ceil",
                "params": {"mode": "net_after_fee", "fee_num": fee_num, "scale": scale, "variable_rate": False},
                "expression": m_net_sub_ceil.group(0),
            }

    m_net_sub_floor = re.search(
        r"([A-Za-z_][A-Za-z0-9_.]*)\s*-\s*\(?\s*\1\s*\*\s*(\d+)\s*\)?\s*/\s*(\d+)",
        compact,
    )
    if m_net_sub_floor:
        fee_num = safe_parse_int(m_net_sub_floor.group(2))
        scale = safe_parse_int(m_net_sub_floor.group(3))
        if fee_num is not None and scale is not None and 0 < fee_num < scale:
            return {
                **base,
                "family": "bps_fee",
                "rounding": "floor",
                "params": {"mode": "net_after_fee", "fee_num": fee_num, "scale": scale, "variable_rate": False},
                "expression": m_net_sub_floor.group(0),
            }

    # `x * (10000 - y) / 10000` (variable rate net-after-fee, e.g. risk.rt op 3)
    m_net_var = re.search(
        r"([A-Za-z_][A-Za-z0-9_.]*)\s*\*\s*\(\s*(\d+)\s*-\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\)\s*/\s*(\d+)",
        compact,
    )
    if m_net_var:
        s1 = safe_parse_int(m_net_var.group(2))
        s2 = safe_parse_int(m_net_var.group(4))
        if s1 is not None and s1 == s2:
            return {
                **base,
                "family": "bps_fee",
                "rounding": "floor",
                "params": {"mode": "net_after_fee", "fee_num": None, "scale": s1, "variable_rate": True},
                "expression": m_net_var.group(0),
            }

    # 4b. Fixed-rate fee (ceil): `(x * NUM + SCALE - 1) / SCALE` or `muldiv_up(x, NUM, SCALE)` or `(x * NUM).div_ceil(SCALE)`
    m_fee_ceil = re.search(
        r"\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*(\d+)\s*\+\s*(\d+)\s*\)\s*/\s*(\d+)",
        compact,
    )
    if m_fee_ceil:
        fee_num = safe_parse_int(m_fee_ceil.group(1))
        add_term = safe_parse_int(m_fee_ceil.group(2))
        scale = safe_parse_int(m_fee_ceil.group(3))
        if (
            fee_num is not None
            and add_term is not None
            and scale is not None
            and add_term == scale - 1
            and scale >= 10
            and fee_num < scale
        ):
            return {
                **base,
                "family": "bps_fee",
                "rounding": "ceil",
                "params": {"mode": "fee_only", "fee_num": fee_num, "scale": scale, "variable_rate": False},
                "expression": m_fee_ceil.group(0),
            }

    m_fee_ceil_fn = re.search(
        r"(?:muldiv_up\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*(\d+)\s*,\s*(\d+)\s*\)"
        r"|\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*(\d+)\s*\)\.div_ceil\s*\(\s*(\d+)\s*\))",
        compact,
    )
    if m_fee_ceil_fn:
        g = m_fee_ceil_fn.groups()
        fee_num = safe_parse_int(g[0] if g[0] is not None else g[2])
        scale = safe_parse_int(g[1] if g[1] is not None else g[3])
        if fee_num is not None and scale is not None and scale >= 10 and fee_num < scale:
            return {
                **base,
                "family": "bps_fee",
                "rounding": "ceil",
                "params": {"mode": "fee_only", "fee_num": fee_num, "scale": scale, "variable_rate": False},
                "expression": m_fee_ceil_fn.group(0),
            }

    # 4c. Fixed-rate fee (floor): `x * NUM / SCALE` or `muldiv(x, NUM, SCALE)`
    m_fee_floor = re.search(
        r"(?:\(?\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*(\d+)\s*\)?\s*/\s*(\d+)"
        r"|muldiv\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*(\d+)\s*,\s*(\d+)\s*\))",
        compact,
    )
    if m_fee_floor:
        g = m_fee_floor.groups()
        fee_num = safe_parse_int(g[0] if g[0] is not None else g[2])
        scale = safe_parse_int(g[1] if g[1] is not None else g[3])
        if fee_num is not None and scale is not None and scale >= 10 and 0 < fee_num < scale:
            return {
                **base,
                "family": "bps_fee",
                "rounding": "floor",
                "params": {"mode": "fee_only", "fee_num": fee_num, "scale": scale, "variable_rate": False},
                "expression": m_fee_floor.group(0),
            }

    # 4d. Variable-rate fee with fixed scale: `(x * y + SCALE - 1) / SCALE` or `x * y / SCALE` (e.g. `pricing.rt` op 1: `x*y/10000`)
    m_vfee_ceil = re.search(
        r"(?:\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*[A-Za-z_][A-Za-z0-9_.]*\s*\+\s*(\d+)\s*\)\s*/\s*(\d+)"
        r"|muldiv_up\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*(\d+)\s*\)"
        r"|\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*[A-Za-z_][A-Za-z0-9_.]*\s*\)\.div_ceil\s*\(\s*(\d+)\s*\))",
        compact,
    )
    if m_vfee_ceil:
        g = m_vfee_ceil.groups()
        scale = 0
        if g[0] is not None and g[1] is not None:
            v0 = safe_parse_int(g[0])
            v1 = safe_parse_int(g[1])
            if v0 is not None and v1 is not None and v0 == v1 - 1:
                scale = v1
        elif g[2] is not None:
            scale = safe_parse_int(g[2]) or 0
        elif g[3] is not None:
            scale = safe_parse_int(g[3]) or 0
        if scale >= 10:
            return {
                **base,
                "family": "bps_fee",
                "rounding": "ceil",
                "params": {"mode": "fee_only", "fee_num": None, "scale": scale, "variable_rate": True},
                "expression": m_vfee_ceil.group(0),
            }

    m_vfee_floor = re.search(
        r"(?:\(?\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*[A-Za-z_][A-Za-z0-9_.]*\s*\)?\s*/\s*(\d+)"
        r"|muldiv\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*(\d+)\s*\))",
        compact,
    )
    if m_vfee_floor:
        g = m_vfee_floor.groups()
        scale = safe_parse_int(g[0] if g[0] is not None else g[1]) or 0
        if scale >= 10:
            return {
                **base,
                "family": "bps_fee",
                "rounding": "floor",
                "params": {"mode": "fee_only", "fee_num": None, "scale": scale, "variable_rate": True},
                "expression": m_vfee_floor.group(0),
            }

    # 5. Generic MulDiv (`muldiv_strict`, `muldiv_ceil`, `muldiv_floor`)
    m_md_strict = re.search(
        r"muldiv_strict\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*([A-Za-z_][A-Za-z0-9_.]*)\s*,\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\)",
        compact,
    )
    if m_md_strict or re.search(r"muldiv_up\s*\([^)]+\)\s*-\s*1\b", compact):
        return {
            **base,
            "family": "muldiv",
            "rounding": "strict",
            "params": {"mode": "muldiv_strict"},
            "expression": m_md_strict.group(0) if m_md_strict else "muldiv_strict(a, b, d)",
        }

    m_md_ceil = re.search(
        r"(?:\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\+\s*([A-Za-z_][A-Za-z0-9_.]*)\s*-\s*1\s*\)\s*/\s*\3"
        r"|\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\+\s*\(\s*([A-Za-z_][A-Za-z0-9_.]*)\s*-\s*1\s*\)\s*\)\s*/\s*\6"
        r"|muldiv_up\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*\)"
        r"|\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\*\s*[A-Za-z_][A-Za-z0-9_.]*\s*\)\.div_ceil\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*\))",
        compact,
    )
    if m_md_ceil:
        return {
            **base,
            "family": "muldiv",
            "rounding": "ceil",
            "params": {"mode": "muldiv_ceil"},
            "expression": m_md_ceil.group(0),
        }

    m_md_floor = re.search(
        r"(?:\(?\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\*\s*([A-Za-z_][A-Za-z0-9_.]*)\s*\)?\s*/\s*([A-Za-z_][A-Za-z0-9_.]*)"
        r"|muldiv\s*\(\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*,\s*[A-Za-z_][A-Za-z0-9_.]*\s*\))",
        compact,
    )
    if m_md_floor:
        return {
            **base,
            "family": "muldiv",
            "rounding": "floor",
            "params": {"mode": "muldiv_floor"},
            "expression": m_md_floor.group(0),
        }

    # 6. Balance transfer conservation kernel: `src - amt` and `dst + amt`
    has_sub_bal = bool(re.search(r"\b(?:src|from|source|sender)[A-Za-z0-9_.]*\s*-\s*[A-Za-z_][A-Za-z0-9_.]*", compact, re.IGNORECASE))
    has_add_bal = bool(re.search(r"\b(?:dst|to|dest|destination|recipient)[A-Za-z0-9_.]*\s*\+\s*[A-Za-z_][A-Za-z0-9_.]*", compact, re.IGNORECASE))
    if has_sub_bal and has_add_bal:
        guards_underflow = bool(
            re.search(
                r"\b(?:amount|amt)\s*<=\s*(?:src|from|source|sender)"
                r"|(?:src|from|source|sender)[A-Za-z0-9_.]*\s*>=\s*(?:amount|amt)"
                r"|checked_sub\b",
                sub,
                re.IGNORECASE,
            )
        )
        return {
            **base,
            "family": "balance_transfer",
            "rounding": "exact",
            "params": {
                "guards_underflow": guards_underflow,
                "requires_positive": domain["requires_positive"],
            },
            "expression": "(src - amt, dst + amt)",
        }

    # 7. Clamped / bounded range kernel (`type T = u64 lo..hi`, `.clamp(lo, hi)`, `lo <= x <= hi`)
    m_clamp = re.search(r"\.clamp\s*\(\s*(\d+)\s*,\s*(\d+)\s*\)", compact)
    if m_clamp:
        lo_v = safe_parse_int(m_clamp.group(1))
        hi_v = safe_parse_int(m_clamp.group(2))
        if lo_v is not None and hi_v is not None:
            return {
                **base,
                "family": "clamped_range",
                "rounding": "exact",
                "params": {"low": lo_v, "high": hi_v, "mode": "clamp"},
                "expression": m_clamp.group(0),
            }
    m_rt = re.search(r"\btype\s+[A-Za-z_][A-Za-z0-9_]*\s*=\s*u(?:8|64)\s+(\d+)\s*\.\.\s*(\d+)\b", compact)
    if m_rt:
        lo_v = safe_parse_int(m_rt.group(1))
        hi_v = safe_parse_int(m_rt.group(2))
        if lo_v is not None and hi_v is not None:
            return {
                **base,
                "family": "clamped_range",
                "rounding": "exact",
                "params": {"low": lo_v, "high": hi_v, "mode": "guard"},
                "expression": m_rt.group(0),
            }
    if domain["explicit_bounds"] and domain["max_input"] is not None:
        lo_v = safe_parse_int(domain["min_input"])
        hi_v = safe_parse_int(domain["max_input"])
        if lo_v is not None and hi_v is not None:
            return {
                **base,
                "family": "clamped_range",
                "rounding": "exact",
                "params": {"low": lo_v, "high": hi_v, "mode": "guard"},
                "expression": f"{lo_v} <= x <= {hi_v}",
            }

    # 8. Simple binary arithmetic fallback (`x + y`, `x * y`, `x / y`, `x % y`, `min`, `max`, `abs_diff`)
    m_arith = re.search(
        r"\b([A-Za-z_][A-Za-z0-9_]*)\s*([+\-*/%])\s*([A-Za-z_][A-Za-z0-9_]*)\b",
        compact,
    )
    if m_arith:
        op_map = {"+": "add", "-": "sub", "*": "mul", "/": "div_floor", "%": "mod"}
        return {
            **base,
            "family": "arithmetic_binary",
            "rounding": "floor" if m_arith.group(2) == "/" else "exact",
            "params": {"op": op_map[m_arith.group(2)]},
            "expression": m_arith.group(0),
        }

    return {
        **base,
        "family": "unknown",
        "rounding": "exact",
        "params": {},
        "expression": "",
    }


# ---------------------------------------------------------------------------
# Concrete Witness Searchers & Lean 4 Equivalence Synthesizer
# ---------------------------------------------------------------------------


def _bps_eval(x: int, rate: int, scale: int, mode: str, rounding: str) -> int:
    if rounding == "ceil":
        fee = (x * rate + scale - 1) // scale
    else:
        fee = (x * rate) // scale
    if mode == "net_after_fee":
        return max(0, x - fee)
    return fee


def _amm_eval(x: int, y: int, dx: int, keep_num: int, scale: int, rounding: str) -> int:
    if keep_num == scale:
        num = y * dx
        den = x + dx
    else:
        num = y * (dx * keep_num)
        den = x * scale + dx * keep_num
    if den == 0:
        return 0
    if rounding == "ceil":
        return (num + den - 1) // den
    return num // den


def _muldiv_eval(a: int, b: int, d: int, rounding: str) -> int:
    if d == 0:
        return 0
    if rounding == "ceil":
        return (a * b + d - 1) // d
    if rounding == "strict":
        return max(0, (a * b + d - 1) // d - 1)
    return (a * b) // d


def _share_eval(dep: int, sup: int, assets: int, offset: int, rounding: str) -> int:
    den = assets + offset
    if den == 0:
        return 0
    num = dep * (sup + offset)
    if rounding == "ceil":
        return (num + den - 1) // den
    return num // den


def _shared_finite_bounds(
    left_dom: Dict[str, Any], right_dom: Dict[str, Any]
) -> Tuple[int, Optional[int], bool, Optional[int]]:
    """Compare explicit finite domain caps between left and right.

    Returns `(lo, hi, bounds_conflict, conflict_witness)` where `bounds_conflict` is True
    only when BOTH sides declare explicit finite bounds that disagree on acceptance.
    """
    l_exp = bool(left_dom.get("explicit_bounds", False))
    r_exp = bool(right_dom.get("explicit_bounds", False))
    l_min = _nonneg_int(left_dom.get("min_input", 0), "left.min_input")
    r_min = _nonneg_int(right_dom.get("min_input", 0), "right.min_input")
    l_max = _nonneg_int(left_dom["max_input"], "left.max_input") if left_dom.get("max_input") is not None else None
    r_max = _nonneg_int(right_dom["max_input"], "right.max_input") if right_dom.get("max_input") is not None else None

    if l_exp and r_exp:
        if l_max is not None and r_max is not None and l_max != r_max:
            w = min(l_max, r_max) + 1
            return min(l_min, r_min), max(l_max, r_max), True, w
        if l_min != r_min:
            w = min(l_min, r_min)
            return min(l_min, r_min), max(l_max or 10000, r_max or 10000), True, w

    # Compatible shared domain
    lo = max(l_min, r_min, 1 if (left_dom.get("requires_positive") or right_dom.get("requires_positive")) else 0)
    hi_candidates = [v for v in (l_max, r_max) if v is not None]
    hi = min(hi_candidates) if hi_candidates else None
    if hi is not None and lo > hi:
        return lo, hi, True, lo
    return lo, hi, False, None


def _thm(ns: str, short_name: str, status: str, summary: str) -> Dict[str, str]:
    return {
        "theorem": f"{ns}.{short_name}",
        "status": status,
        "summary": summary,
    }


def _are_comparable_families(lfam: str, rfam: str) -> Optional[str]:
    if lfam == "unknown" or rfam == "unknown":
        return None
    if lfam == rfam:
        return lfam
    pair = {lfam, rfam}
    if pair == {"div_mul_order", "muldiv"}:
        return "div_mul_order"
    return None


def synthesize_equivalence_lean(
    left_kernel: Dict[str, Any],
    right_kernel: Dict[str, Any],
) -> Tuple[str, List[Dict[str, str]], Dict[str, Any]]:
    """Synthesize a self-contained Lean 4 equivalence or divergence proof module (`LeanCat.Equiv`).

    Returns `(lean_source, theorem_specs, meta)`.
    - When formulas, parameters, rounding, and explicit bounds agree:
      proves `domain_nonempty` (existential) and `kernels_equivalent` (universal) -> `EQUIVALENT_NO_SORRY`.
    - When rounding, parameters, formula order, or explicit bounds diverge:
      proves `kernels_divergence_counterexample` (existential witness) -> `DIVERGENCE_PROVED`.
    - Raises `ValueError` if kernels are from incompatible families (`INCOMPARABLE`).
    """
    lfam = str(left_kernel.get("family") or "unknown")
    rfam = str(right_kernel.get("family") or "unknown")
    family = _are_comparable_families(lfam, rfam)
    if family is None:
        raise ValueError(
            f"cannot compare incompatible kernel families: left={lfam!r}, right={rfam!r}"
        )

    ns = "LeanCat.Equiv"
    lp = dict(left_kernel.get("params") or {})
    rp = dict(right_kernel.get("params") or {})
    l_round = str(left_kernel.get("rounding") or "floor")
    r_round = str(right_kernel.get("rounding") or "floor")
    l_dom = dict(left_kernel.get("domain") or {})
    r_dom = dict(right_kernel.get("domain") or {})
    l_lang = _sanitize_ident(left_kernel.get("language") or "left", "left")
    r_lang = _sanitize_ident(right_kernel.get("language") or "right", "right")

    # ------------------------------------------------------------------
    # Family 1: bps_fee
    # ------------------------------------------------------------------
    if family == "bps_fee":
        l_scale = _nonneg_int(lp.get("scale", 10000), "left.scale")
        r_scale = _nonneg_int(rp.get("scale", 10000), "right.scale")
        if l_scale == 0 or r_scale == 0:
            raise ValueError("fee scale must be positive")
        l_mode = str(lp.get("mode") or "fee_only")
        r_mode = str(rp.get("mode") or "fee_only")
        l_var = bool(lp.get("variable_rate", False))
        r_var = bool(rp.get("variable_rate", False))
        l_num = _nonneg_int(lp["fee_num"], "left.fee_num") if (not l_var and lp.get("fee_num") is not None) else None
        r_num = _nonneg_int(rp["fee_num"], "right.fee_num") if (not r_var and rp.get("fee_num") is not None) else None

        lo, hi, bounds_conflict, conflict_w = _shared_finite_bounds(l_dom, r_dom)

        # Case 1a: Explicit domain-bound conflict (Option-guarded model)
        if bounds_conflict and conflict_w is not None and l_var == r_var:
            l_lo = _nonneg_int(l_dom.get("min_input", 0), "left.min_input")
            r_lo = _nonneg_int(r_dom.get("min_input", 0), "right.min_input")
            l_hi = _nonneg_int(l_dom.get("max_input", 10000), "left.max_input")
            r_hi = _nonneg_int(r_dom.get("max_input", 10000), "right.max_input")
            ln = l_num if l_num is not None else 30
            rn = r_num if r_num is not None else 30
            l_expr = f"({ 'x * ' + str(ln) + ' + ' + str(l_scale - 1) if l_round == 'ceil' else 'x * ' + str(ln) }) / {l_scale}"
            r_expr = f"({ 'x * ' + str(rn) + ' + ' + str(r_scale - 1) if r_round == 'ceil' else 'x * ' + str(rn) }) / {r_scale}"
            if l_mode == "net_after_fee":
                l_expr = f"x - ({l_expr})"
            if r_mode == "net_after_fee":
                r_expr = f"x - ({r_expr})"
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence check ({l_lang} vs {r_lang}): bps_fee guard bounds",
                f"abbrev inDomain (x : Nat) : Prop := {min(l_lo, r_lo)} ≤ x ∧ x ≤ {max(l_hi, r_hi)}",
                f"def leftModel (x : Nat) : Option Nat := if {l_lo} ≤ x ∧ x ≤ {l_hi} then some ({l_expr}) else none",
                f"def rightModel (x : Nat) : Option Nat := if {r_lo} ≤ x ∧ x ≤ {r_hi} then some ({r_expr}) else none",
                "",
                "theorem kernels_divergence_counterexample :",
                "    ∃ x : Nat, inDomain x ∧ leftModel x ≠ rightModel x := by",
                f"  refine ⟨{conflict_w}, by decide, by decide⟩",
                "",
                "#print axioms kernels_divergence_counterexample",
                f"end {ns}",
            ]
            thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Domain bound divergence proved at x = {conflict_w}: left [{l_lo}, {l_hi}] vs right [{r_lo}, {r_hi}]")]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "DIVERGENCE_PROVED",
                "equivalent": False,
                "divergence_reasons": [f"explicit input bounds differ: [{l_lo}, {l_hi}] vs [{r_lo}, {r_hi}]"],
                "witness": {"x": conflict_w},
            }
            return "\n".join(lines), thms, meta

        # Case 1b: Both variable-rate (takes x, rate)
        if l_var and r_var:
            def _var_body(mode: str, rounding: str, scale: int) -> str:
                if mode == "net_after_fee" and rounding == "floor":
                    return f"(x * ({scale} - r)) / {scale}"
                if rounding == "ceil":
                    core = f"(x * r + {scale - 1}) / {scale}"
                else:
                    core = f"(x * r) / {scale}"
                return f"x - {core}" if mode == "net_after_fee" else core

            l_body = _var_body(l_mode, l_round, l_scale)
            r_body = _var_body(r_mode, r_round, r_scale)
            dom_hi = hi if hi is not None else min(l_scale, r_scale)
            dom_lo = max(1, lo)
            rate_max = min(l_scale, r_scale)

            is_eq = (l_mode == r_mode) and (l_round == r_round) and (l_scale == r_scale)
            if is_eq:
                w_x = dom_lo
                w_r = min(1, rate_max)
                lines = [
                    f"namespace {ns}",
                    f"-- Cross-language equivalence ({l_lang} vs {r_lang}): variable-rate bps_fee",
                    f"abbrev inDomain (x r : Nat) : Prop := {dom_lo} ≤ x ∧ x ≤ {dom_hi} ∧ 1 ≤ r ∧ r ≤ {rate_max}",
                    f"def leftModel (x r : Nat) : Nat := {l_body}",
                    f"def rightModel (x r : Nat) : Nat := {r_body}",
                    "",
                    "theorem domain_nonempty : ∃ x r : Nat, inDomain x r := by",
                    f"  refine ⟨{w_x}, {w_r}, by decide⟩",
                    "",
                    "theorem kernels_equivalent (x r : Nat) (_hdom : inDomain x r) :",
                    "    leftModel x r = rightModel x r := by",
                    "  rfl",
                    "",
                    "#print axioms domain_nonempty",
                    "#print axioms kernels_equivalent",
                    f"end {ns}",
                ]
                thms = [
                    _thm(ns, "domain_nonempty", "proved", f"Domain [{dom_lo}, {dom_hi}] x [1, {rate_max}] is non-empty"),
                    _thm(ns, "kernels_equivalent", "proved", f"Variable-rate bps_fee kernels agree universally ({l_round}, scale={l_scale})"),
                ]
                meta = {
                    "namespace": ns,
                    "family": family,
                    "predicted_verdict": "EQUIVALENT_NO_SORRY",
                    "equivalent": True,
                    "divergence_reasons": [],
                    "witness": None,
                }
                return "\n".join(lines), thms, meta

            # Search concrete witness (x, r) inside domain
            witness_pair: Optional[Tuple[int, int, int, int]] = None
            for x_try in (1, 10, 100, 1000, dom_lo, min(dom_hi, 1000)):
                if not (dom_lo <= x_try <= dom_hi):
                    continue
                for r_try in (1, 25, 30, 50, 100, min(rate_max, 500)):
                    if not (1 <= r_try <= rate_max):
                        continue
                    lv = (x_try * (l_scale - r_try)) // l_scale if (l_mode == "net_after_fee" and l_round == "floor") else _bps_eval(x_try, r_try, l_scale, l_mode, l_round)
                    rv = (x_try * (r_scale - r_try)) // r_scale if (r_mode == "net_after_fee" and r_round == "floor") else _bps_eval(x_try, r_try, r_scale, r_mode, r_round)
                    if lv != rv:
                        witness_pair = (x_try, r_try, lv, rv)
                        break
                if witness_pair:
                    break
            if witness_pair is None:
                raise ValueError("unable to find finite divergence witness for variable-rate bps_fee")
            wx, wr, lv, rv = witness_pair
            reasons: List[str] = []
            if l_round != r_round:
                reasons.append(f"rounding differs: {l_round} vs {r_round}")
            if l_scale != r_scale:
                reasons.append(f"scale differs: {l_scale} vs {r_scale}")
            if l_mode != r_mode:
                reasons.append(f"fee mode differs: {l_mode} vs {r_mode}")
            lines = [
                f"namespace {ns}",
                f"-- Cross-language divergence ({l_lang} vs {r_lang}): variable-rate bps_fee",
                f"abbrev inDomain (x r : Nat) : Prop := {dom_lo} ≤ x ∧ x ≤ {dom_hi} ∧ 1 ≤ r ∧ r ≤ {rate_max}",
                f"def leftModel (x r : Nat) : Nat := {l_body}",
                f"def rightModel (x r : Nat) : Nat := {r_body}",
                "",
                "theorem kernels_divergence_counterexample :",
                "    ∃ x r : Nat, inDomain x r ∧ leftModel x r ≠ rightModel x r := by",
                f"  refine ⟨{wx}, {wr}, by decide, by decide⟩",
                "",
                "#print axioms kernels_divergence_counterexample",
                f"end {ns}",
            ]
            thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Divergence proved at (x={wx}, r={wr}): left={lv} ≠ right={rv} ({'; '.join(reasons)})")]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "DIVERGENCE_PROVED",
                "equivalent": False,
                "divergence_reasons": reasons,
                "witness": {"x": wx, "r": wr, "left_value": lv, "right_value": rv},
            }
            return "\n".join(lines), thms, meta

        # Case 1c: Fixed-rate fee (or one fixed vs one variable treated at fixed rate)
        ln = l_num if l_num is not None else (r_num if r_num is not None else 30)
        rn = r_num if r_num is not None else (l_num if l_num is not None else 30)

        def _fixed_body(mode: str, rounding: str, num: int, scale: int) -> str:
            core = f"(x * {num} + {scale - 1}) / {scale}" if rounding == "ceil" else f"(x * {num}) / {scale}"
            return f"x - {core}" if mode == "net_after_fee" else core

        l_body = _fixed_body(l_mode, l_round, ln, l_scale)
        r_body = _fixed_body(r_mode, r_round, rn, r_scale)
        dom_lo = max(1, lo)
        dom_hi = hi if hi is not None else max(l_scale, r_scale, 1000000)

        # Check exact mathematical equivalence of reduced fractions (e.g. 3/1000 == 30/10000)
        g_l = math.gcd(ln, l_scale)
        g_r = math.gcd(rn, r_scale)
        same_ratio = (ln // g_l == rn // g_r) and (l_scale // g_l == r_scale // g_r)
        is_eq = (l_mode == r_mode) and (l_round == r_round) and same_ratio

        if is_eq:
            # Synthesize proof: if identical syntactically use rfl; if scaled multiple (e.g. 3/1000 vs 30/10000) use omega!
            same_syntax = (ln == rn) and (l_scale == r_scale)
            proof_tactic = "  rfl" if same_syntax else "  unfold leftModel rightModel\n  omega"
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence ({l_lang} vs {r_lang}): bps_fee ({ln}/{l_scale} vs {rn}/{r_scale})",
                f"abbrev inDomain (x : Nat) : Prop := {dom_lo} ≤ x ∧ x ≤ {dom_hi}",
                f"def leftModel (x : Nat) : Nat := {l_body}",
                f"def rightModel (x : Nat) : Nat := {r_body}",
                "",
                "theorem domain_nonempty : ∃ x : Nat, inDomain x := by",
                f"  refine ⟨{dom_lo}, by decide⟩",
                "",
                "theorem kernels_equivalent (x : Nat) (_hdom : inDomain x) :",
                "    leftModel x = rightModel x := by",
                proof_tactic,
                "",
                "#print axioms domain_nonempty",
                "#print axioms kernels_equivalent",
                f"end {ns}",
            ]
            thms = [
                _thm(ns, "domain_nonempty", "proved", f"Domain [{dom_lo}, {dom_hi}] is non-empty"),
                _thm(ns, "kernels_equivalent", "proved", f"Fee kernels agree universally ({ln}/{l_scale} ≡ {rn}/{r_scale}, {l_round}, {l_mode})"),
            ]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "EQUIVALENT_NO_SORRY",
                "equivalent": True,
                "divergence_reasons": [],
                "witness": None,
            }
            return "\n".join(lines), thms, meta

        # Find concrete divergence witness inside [dom_lo, dom_hi]
        witness_x: Optional[Tuple[int, int, int]] = None
        candidates_x = [dom_lo, 1, 10, 100, 333, 500, 1000, 1001, 2000, 10000, dom_hi]
        for x_try in candidates_x:
            if not (dom_lo <= x_try <= dom_hi):
                continue
            lv = _bps_eval(x_try, ln, l_scale, l_mode, l_round)
            rv = _bps_eval(x_try, rn, r_scale, r_mode, r_round)
            if lv != rv:
                witness_x = (x_try, lv, rv)
                break
        if witness_x is None:
            for x_try in range(dom_lo, min(dom_hi, dom_lo + 20000) + 1):
                lv = _bps_eval(x_try, ln, l_scale, l_mode, l_round)
                rv = _bps_eval(x_try, rn, r_scale, r_mode, r_round)
                if lv != rv:
                    witness_x = (x_try, lv, rv)
                    break
        if witness_x is None:
            raise ValueError("unable to find finite divergence witness for bps_fee within domain")

        wx, lv, rv = witness_x
        reasons = []
        if not same_ratio:
            reasons.append(f"fee rate differs: {ln}/{l_scale} vs {rn}/{r_scale}")
        if l_round != r_round:
            reasons.append(f"rounding differs: {l_round} vs {r_round}")
        if l_mode != r_mode:
            reasons.append(f"mode differs: {l_mode} vs {r_mode}")

        lines = [
            f"namespace {ns}",
            f"-- Cross-language divergence ({l_lang} vs {r_lang}): bps_fee",
            f"abbrev inDomain (x : Nat) : Prop := {dom_lo} ≤ x ∧ x ≤ {dom_hi}",
            f"def leftModel (x : Nat) : Nat := {l_body}",
            f"def rightModel (x : Nat) : Nat := {r_body}",
            "",
            "theorem kernels_divergence_counterexample :",
            "    ∃ x : Nat, inDomain x ∧ leftModel x ≠ rightModel x := by",
            f"  refine ⟨{wx}, by decide, by decide⟩",
            "",
            "#print axioms kernels_divergence_counterexample",
            f"end {ns}",
        ]
        thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Fee divergence proved at x={wx}: left={lv} ≠ right={rv} ({'; '.join(reasons)})")]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "DIVERGENCE_PROVED",
            "equivalent": False,
            "divergence_reasons": reasons,
            "witness": {"x": wx, "left_value": lv, "right_value": rv},
        }
        return "\n".join(lines), thms, meta

    # ------------------------------------------------------------------
    # Family 2: muldiv (floor vs ceil vs strict)
    # ------------------------------------------------------------------
    if family == "muldiv":
        lo, hi, _, _ = _shared_finite_bounds(l_dom, r_dom)
        dom_lo = max(1, lo)
        dom_hi = hi if hi is not None else 1000000

        def _md_body(rounding: str) -> str:
            if rounding == "ceil":
                return "(a * b + d - 1) / d"
            if rounding == "strict":
                return "(a * b + d - 1) / d - 1"
            return "(a * b) / d"

        l_body = _md_body(l_round)
        r_body = _md_body(r_round)

        if l_round == r_round:
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence ({l_lang} vs {r_lang}): muldiv ({l_round})",
                f"abbrev inDomain (a b d : Nat) : Prop := {dom_lo} ≤ a ∧ a ≤ {dom_hi} ∧ {dom_lo} ≤ b ∧ b ≤ {dom_hi} ∧ {dom_lo} ≤ d ∧ d ≤ {dom_hi}",
                f"def leftModel (a b d : Nat) : Nat := {l_body}",
                f"def rightModel (a b d : Nat) : Nat := {r_body}",
                "",
                "theorem domain_nonempty : ∃ a b d : Nat, inDomain a b d := by",
                f"  refine ⟨{dom_lo}, {dom_lo}, {dom_lo}, by decide⟩",
                "",
                "theorem kernels_equivalent (a b d : Nat) (_hdom : inDomain a b d) :",
                "    leftModel a b d = rightModel a b d := by",
                "  rfl",
                "",
                "#print axioms domain_nonempty",
                "#print axioms kernels_equivalent",
                f"end {ns}",
            ]
            thms = [
                _thm(ns, "domain_nonempty", "proved", f"MulDiv domain [{dom_lo}, {dom_hi}]^3 is non-empty"),
                _thm(ns, "kernels_equivalent", "proved", f"MulDiv kernels agree universally under `{l_round}` rounding"),
            ]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "EQUIVALENT_NO_SORRY",
                "equivalent": True,
                "divergence_reasons": [],
                "witness": None,
            }
            return "\n".join(lines), thms, meta

        # Find concrete witness (a, b, d) inside domain where rounding diverges
        wa, wb, wd = dom_lo, dom_lo, min(dom_hi, max(dom_lo + 1, 2))
        lv = _muldiv_eval(wa, wb, wd, l_round)
        rv = _muldiv_eval(wa, wb, wd, r_round)
        if lv == rv:
            found_w: Optional[Tuple[int, int, int, int, int]] = None
            for a_t in (dom_lo, dom_lo + 1, dom_lo + 2, 3, 7):
                for b_t in (dom_lo, dom_lo + 1, 3, 5):
                    for d_t in (max(2, dom_lo), dom_lo + 1, 2, 3, 4, 10):
                        if all(dom_lo <= v <= dom_hi for v in (a_t, b_t, d_t)):
                            l_t = _muldiv_eval(a_t, b_t, d_t, l_round)
                            r_t = _muldiv_eval(a_t, b_t, d_t, r_round)
                            if l_t != r_t:
                                found_w = (a_t, b_t, d_t, l_t, r_t)
                                break
                    if found_w:
                        break
                if found_w:
                    break
            if found_w is None:
                raise ValueError("unable to find finite divergence witness for muldiv")
            wa, wb, wd, lv, rv = found_w

        lines = [
            f"namespace {ns}",
            f"-- Cross-language divergence ({l_lang} vs {r_lang}): muldiv ({l_round} vs {r_round})",
            f"abbrev inDomain (a b d : Nat) : Prop := {dom_lo} ≤ a ∧ a ≤ {dom_hi} ∧ {dom_lo} ≤ b ∧ b ≤ {dom_hi} ∧ {dom_lo} ≤ d ∧ d ≤ {dom_hi}",
            f"def leftModel (a b d : Nat) : Nat := {l_body}",
            f"def rightModel (a b d : Nat) : Nat := {r_body}",
            "",
            "theorem kernels_divergence_counterexample :",
            "    ∃ a b d : Nat, inDomain a b d ∧ leftModel a b d ≠ rightModel a b d := by",
            f"  refine ⟨{wa}, {wb}, {wd}, by decide, by decide⟩",
            "",
            "#print axioms kernels_divergence_counterexample",
            f"end {ns}",
        ]
        thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"MulDiv rounding divergence proved at ({wa}, {wb}, {wd}): {l_round}={lv} ≠ {r_round}={rv}")]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "DIVERGENCE_PROVED",
            "equivalent": False,
            "divergence_reasons": [f"rounding mode differs: {l_round} vs {r_round}"],
            "witness": {"a": wa, "b": wb, "d": wd, "left_value": lv, "right_value": rv},
        }
        return "\n".join(lines), thms, meta

    # ------------------------------------------------------------------
    # Family 3: div_mul_order (`(a / b) * c` vs `(a * c) / b`)
    # ------------------------------------------------------------------
    if family == "div_mul_order":
        l_div_first = lfam == "div_mul_order" and lp.get("order") == "div_before_mul"
        r_div_first = rfam == "div_mul_order" and rp.get("order") == "div_before_mul"
        l_body = "(a / b) * c" if l_div_first else "(a * c) / b"
        r_body = "(a / b) * c" if r_div_first else "(a * c) / b"

        if l_div_first == r_div_first:
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence ({l_lang} vs {r_lang}): div/mul order",
                "abbrev inDomain (a b c : Nat) : Prop := 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c",
                f"def leftModel (a b c : Nat) : Nat := {l_body}",
                f"def rightModel (a b c : Nat) : Nat := {r_body}",
                "",
                "theorem domain_nonempty : ∃ a b c : Nat, inDomain a b c := by",
                "  refine ⟨1, 1, 1, by decide⟩",
                "",
                "theorem kernels_equivalent (a b c : Nat) (_hdom : inDomain a b c) :",
                "    leftModel a b c = rightModel a b c := by",
                "  rfl",
                "",
                "#print axioms domain_nonempty",
                "#print axioms kernels_equivalent",
                f"end {ns}",
            ]
            thms = [
                _thm(ns, "domain_nonempty", "proved", "Positive domain (a, b, c >= 1) is non-empty"),
                _thm(ns, "kernels_equivalent", "proved", "Both kernels use the same multiplication/division order"),
            ]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "EQUIVALENT_NO_SORRY",
                "equivalent": True,
                "divergence_reasons": [],
                "witness": None,
            }
            return "\n".join(lines), thms, meta

        lines = [
            f"namespace {ns}",
            f"-- Cross-language divergence ({l_lang} vs {r_lang}): div-before-mul vs mul-before-div",
            "abbrev inDomain (a b c : Nat) : Prop := 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c",
            f"def leftModel (a b c : Nat) : Nat := {l_body}",
            f"def rightModel (a b c : Nat) : Nat := {r_body}",
            "",
            "theorem kernels_divergence_counterexample :",
            "    ∃ a b c : Nat, inDomain a b c ∧ leftModel a b c ≠ rightModel a b c := by",
            "  refine ⟨1, 2, 2, by decide, by decide⟩",
            "",
            "#print axioms kernels_divergence_counterexample",
            f"end {ns}",
        ]
        lv = (1 // 2) * 2 if l_div_first else (1 * 2) // 2
        rv = (1 // 2) * 2 if r_div_first else (1 * 2) // 2
        thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Order-of-operations divergence proved at (1, 2, 2): left={lv} ≠ right={rv}")]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "DIVERGENCE_PROVED",
            "equivalent": False,
            "divergence_reasons": ["division-before-multiplication truncates compared to mul-before-div"],
            "witness": {"a": 1, "b": 2, "c": 2, "left_value": lv, "right_value": rv},
        }
        return "\n".join(lines), thms, meta

    # ------------------------------------------------------------------
    # Family 4: amm_swap_out (constant-product AMM quote)
    # ------------------------------------------------------------------
    if family == "amm_swap_out":
        l_keep = _nonneg_int(lp.get("keep_num", 1000), "left.keep_num")
        l_scale = _nonneg_int(lp.get("scale", 1000), "left.scale")
        r_keep = _nonneg_int(rp.get("keep_num", 1000), "right.keep_num")
        r_scale = _nonneg_int(rp.get("scale", 1000), "right.scale")
        if l_scale == 0 or r_scale == 0:
            raise ValueError("AMM scale must be positive")

        def _amm_body(keep: int, scale: int, rounding: str) -> str:
            if keep == scale:
                if rounding == "ceil":
                    return "(y * dx + (x + dx) - 1) / (x + dx)"
                return "(y * dx) / (x + dx)"
            num = f"y * (dx * {keep})"
            den = f"x * {scale} + dx * {keep}"
            if rounding == "ceil":
                return f"({num} + ({den}) - 1) / ({den})"
            return f"({num}) / ({den})"

        l_body = _amm_body(l_keep, l_scale, l_round)
        r_body = _amm_body(r_keep, r_scale, r_round)

        gl = math.gcd(l_keep, l_scale)
        gr = math.gcd(r_keep, r_scale)
        same_keep_ratio = (l_keep // gl == r_keep // gr) and (l_scale // gl == r_scale // gr)
        is_eq = same_keep_ratio and (l_round == r_round)

        if is_eq:
            same_syntax = (l_keep == r_keep) and (l_scale == r_scale)
            if same_syntax:
                proof_lines = ["  rfl"]
            else:
                # Reduced fractions match, e.g., 997/1000 vs 9970/10000: scale factor cancels via Nat.mul_div_mul_right
                k_red = l_keep // gl
                s_red = l_scale // gl
                proof_lines = ["  unfold leftModel rightModel"]
                if gl > 1:
                    proof_lines.extend([
                        f"  have h1 : y * (dx * {l_keep}) = (y * (dx * {k_red})) * {gl} := by",
                        f"    rw [show ({l_keep} : Nat) = {k_red} * {gl} from rfl, ← Nat.mul_assoc dx, ← Nat.mul_assoc y]",
                        f"  have h2 : x * {l_scale} + dx * {l_keep} = (x * {s_red} + dx * {k_red}) * {gl} := by",
                        f"    rw [show ({l_scale} : Nat) = {s_red} * {gl} from rfl, show ({l_keep} : Nat) = {k_red} * {gl} from rfl, ← Nat.mul_assoc x, ← Nat.mul_assoc dx, ← Nat.add_mul]",
                        f"  rw [h1, h2, Nat.mul_div_mul_right _ _ (by decide : 0 < {gl})]",
                    ])
                if gr > 1:
                    proof_lines.extend([
                        f"  have h3 : y * (dx * {r_keep}) = (y * (dx * {k_red})) * {gr} := by",
                        f"    rw [show ({r_keep} : Nat) = {k_red} * {gr} from rfl, ← Nat.mul_assoc dx, ← Nat.mul_assoc y]",
                        f"  have h4 : x * {r_scale} + dx * {r_keep} = (x * {s_red} + dx * {k_red}) * {gr} := by",
                        f"    rw [show ({r_scale} : Nat) = {s_red} * {gr} from rfl, show ({r_keep} : Nat) = {k_red} * {gr} from rfl, ← Nat.mul_assoc x, ← Nat.mul_assoc dx, ← Nat.add_mul]",
                        f"  rw [h3, h4, Nat.mul_div_mul_right _ _ (by decide : 0 < {gr})]",
                    ])
                # Fallback if rounding == ceil and different scales: check via exact reduced comparison
                if l_round == "ceil":
                    # Different scale denominators with ceil (`(N*k + D*k - 1)/(D*k)` vs `(N + D - 1)/D`) are STILL mathematically equal:
                    # let's keep `same_syntax` check simple: if ceil & different scale, test concrete difference or prove via omega
                    proof_lines = ["  unfold leftModel rightModel", "  omega"]
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence ({l_lang} vs {r_lang}): AMM swap quote",
                "abbrev inDomain (x y dx : Nat) : Prop := 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ dx",
                f"def leftModel (x y dx : Nat) : Nat := {l_body}",
                f"def rightModel (x y dx : Nat) : Nat := {r_body}",
                "",
                "theorem domain_nonempty : ∃ x y dx : Nat, inDomain x y dx := by",
                "  refine ⟨1000, 1000, 100, by decide⟩",
                "",
                "theorem kernels_equivalent (x y dx : Nat) (_hdom : inDomain x y dx) :",
                "    leftModel x y dx = rightModel x y dx := by",
                *proof_lines,
                "",
                "#print axioms domain_nonempty",
                "#print axioms kernels_equivalent",
                f"end {ns}",
            ]
            thms = [
                _thm(ns, "domain_nonempty", "proved", "Positive reserve/input AMM domain is non-empty"),
                _thm(ns, "kernels_equivalent", "proved", f"AMM swap quote kernels agree universally (keep={l_keep}/{l_scale}, {l_round})"),
            ]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "EQUIVALENT_NO_SORRY",
                "equivalent": True,
                "divergence_reasons": [],
                "witness": None,
            }
            return "\n".join(lines), thms, meta

        # Search concrete AMM witness
        w_amm: Optional[Tuple[int, int, int, int, int]] = None
        for x_t, y_t, dx_t in (
            (1000, 1000, 100),
            (10000, 10000, 1000),
            (100000, 100000, 10000),
            (10, 10, 3),
            (100, 100, 10),
        ):
            lv = _amm_eval(x_t, y_t, dx_t, l_keep, l_scale, l_round)
            rv = _amm_eval(x_t, y_t, dx_t, r_keep, r_scale, r_round)
            if lv != rv:
                w_amm = (x_t, y_t, dx_t, lv, rv)
                break
        if w_amm is None:
            raise ValueError("unable to find finite divergence witness for amm_swap_out")
        wx, wy, wdx, lv, rv = w_amm
        reasons = []
        if not same_keep_ratio:
            reasons.append(f"AMM fee differs: keep {l_keep}/{l_scale} vs {r_keep}/{r_scale}")
        if l_round != r_round:
            reasons.append(f"rounding differs: {l_round} vs {r_round}")
        lines = [
            f"namespace {ns}",
            f"-- Cross-language divergence ({l_lang} vs {r_lang}): AMM swap quote",
            "abbrev inDomain (x y dx : Nat) : Prop := 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ dx",
            f"def leftModel (x y dx : Nat) : Nat := {l_body}",
            f"def rightModel (x y dx : Nat) : Nat := {r_body}",
            "",
            "theorem kernels_divergence_counterexample :",
            "    ∃ x y dx : Nat, inDomain x y dx ∧ leftModel x y dx ≠ rightModel x y dx := by",
            f"  refine ⟨{wx}, {wy}, {wdx}, by decide, by decide⟩",
            "",
            "#print axioms kernels_divergence_counterexample",
            f"end {ns}",
        ]
        thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"AMM divergence proved at (x={wx}, y={wy}, dx={wdx}): left={lv} ≠ right={rv} ({'; '.join(reasons)})")]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "DIVERGENCE_PROVED",
            "equivalent": False,
            "divergence_reasons": reasons,
            "witness": {"x": wx, "y": wy, "dx": wdx, "left_value": lv, "right_value": rv},
        }
        return "\n".join(lines), thms, meta

    # ------------------------------------------------------------------
    # Family 5: pro_rata_share (vault shares / virtual offset / rounding)
    # ------------------------------------------------------------------
    if family == "pro_rata_share":
        l_off = _nonneg_int(lp.get("virtual_offset", 0), "left.virtual_offset")
        r_off = _nonneg_int(rp.get("virtual_offset", 0), "right.virtual_offset")

        def _sh_body(off: int, rounding: str) -> str:
            num = f"dep * (sup + {off})" if off > 0 else "dep * sup"
            den = f"assets + {off}" if off > 0 else "assets"
            if rounding == "ceil":
                return f"({num} + ({den}) - 1) / ({den})"
            return f"({num}) / ({den})"

        l_body = _sh_body(l_off, l_round)
        r_body = _sh_body(r_off, r_round)

        if l_off == r_off and l_round == r_round:
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence ({l_lang} vs {r_lang}): pro_rata_share",
                "abbrev inDomain (dep sup assets : Nat) : Prop := 1 ≤ dep ∧ 1 ≤ sup ∧ 1 ≤ assets",
                f"def leftModel (dep sup assets : Nat) : Nat := {l_body}",
                f"def rightModel (dep sup assets : Nat) : Nat := {r_body}",
                "",
                "theorem domain_nonempty : ∃ dep sup assets : Nat, inDomain dep sup assets := by",
                "  refine ⟨100, 1000, 1000, by decide⟩",
                "",
                "theorem kernels_equivalent (dep sup assets : Nat) (_hdom : inDomain dep sup assets) :",
                "    leftModel dep sup assets = rightModel dep sup assets := by",
                "  rfl",
                "",
                "#print axioms domain_nonempty",
                "#print axioms kernels_equivalent",
                f"end {ns}",
            ]
            thms = [
                _thm(ns, "domain_nonempty", "proved", "Positive share domain is non-empty"),
                _thm(ns, "kernels_equivalent", "proved", f"Pro-rata share kernels agree universally (offset={l_off}, {l_round})"),
            ]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "EQUIVALENT_NO_SORRY",
                "equivalent": True,
                "divergence_reasons": [],
                "witness": None,
            }
            return "\n".join(lines), thms, meta

        w_sh: Optional[Tuple[int, int, int, int, int]] = None
        for dep_t, sup_t, ass_t in ((1000, 1, 1001), (10, 3, 4), (100, 10, 30), (1, 1, 2)):
            lv = _share_eval(dep_t, sup_t, ass_t, l_off, l_round)
            rv = _share_eval(dep_t, sup_t, ass_t, r_off, r_round)
            if lv != rv:
                w_sh = (dep_t, sup_t, ass_t, lv, rv)
                break
        if w_sh is None:
            raise ValueError("unable to find finite divergence witness for pro_rata_share")
        wd, ws, wa, lv, rv = w_sh
        reasons = []
        if l_off != r_off:
            reasons.append(f"virtual offset differs: {l_off} vs {r_off}")
        if l_round != r_round:
            reasons.append(f"rounding differs: {l_round} vs {r_round}")
        lines = [
            f"namespace {ns}",
            f"-- Cross-language divergence ({l_lang} vs {r_lang}): pro_rata_share",
            "abbrev inDomain (dep sup assets : Nat) : Prop := 1 ≤ dep ∧ 1 ≤ sup ∧ 1 ≤ assets",
            f"def leftModel (dep sup assets : Nat) : Nat := {l_body}",
            f"def rightModel (dep sup assets : Nat) : Nat := {r_body}",
            "",
            "theorem kernels_divergence_counterexample :",
            "    ∃ dep sup assets : Nat, inDomain dep sup assets ∧ leftModel dep sup assets ≠ rightModel dep sup assets := by",
            f"  refine ⟨{wd}, {ws}, {wa}, by decide, by decide⟩",
            "",
            "#print axioms kernels_divergence_counterexample",
            f"end {ns}",
        ]
        thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Share divergence proved at (dep={wd}, sup={ws}, assets={wa}): left={lv} ≠ right={rv}")]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "DIVERGENCE_PROVED",
            "equivalent": False,
            "divergence_reasons": reasons,
            "witness": {"deposit": wd, "total_supply": ws, "total_assets": wa, "left_value": lv, "right_value": rv},
        }
        return "\n".join(lines), thms, meta

    # ------------------------------------------------------------------
    # Family 6: clamped_range
    # ------------------------------------------------------------------
    if family == "clamped_range":
        l_lo = _nonneg_int(lp.get("low", 0), "left.low")
        l_hi = _nonneg_int(lp.get("high", 10000), "left.high")
        r_lo = _nonneg_int(rp.get("low", 0), "right.low")
        r_hi = _nonneg_int(rp.get("high", 10000), "right.high")
        l_mode = str(lp.get("mode") or "guard")
        r_mode = str(rp.get("mode") or "guard")

        def _range_body(lo_v: int, hi_v: int, mode: str) -> str:
            if mode == "clamp":
                return f"some (if x < {lo_v} then {lo_v} else if x > {hi_v} then {hi_v} else x)"
            return f"if {lo_v} ≤ x ∧ x ≤ {hi_v} then some x else none"

        l_body = _range_body(l_lo, l_hi, l_mode)
        r_body = _range_body(r_lo, r_hi, r_mode)

        if l_lo == r_lo and l_hi == r_hi and l_mode == r_mode and l_lo <= l_hi:
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence ({l_lang} vs {r_lang}): clamped_range [{l_lo}, {l_hi}]",
                f"abbrev inDomain (x : Nat) : Prop := x ≤ {l_hi + 100}",
                f"def leftModel (x : Nat) : Option Nat := {l_body}",
                f"def rightModel (x : Nat) : Option Nat := {r_body}",
                "",
                "theorem domain_nonempty : ∃ x : Nat, inDomain x := by",
                f"  refine ⟨{l_lo}, by decide⟩",
                "",
                "theorem kernels_equivalent (x : Nat) (_hdom : inDomain x) :",
                "    leftModel x = rightModel x := by",
                "  rfl",
                "",
                "#print axioms domain_nonempty",
                "#print axioms kernels_equivalent",
                f"end {ns}",
            ]
            thms = [
                _thm(ns, "domain_nonempty", "proved", f"Range domain around [{l_lo}, {l_hi}] is non-empty"),
                _thm(ns, "kernels_equivalent", "proved", f"Range kernels agree universally on [{l_lo}, {l_hi}] ({l_mode})"),
            ]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "EQUIVALENT_NO_SORRY",
                "equivalent": True,
                "divergence_reasons": [],
                "witness": None,
            }
            return "\n".join(lines), thms, meta

        # Witness where left and right disagree
        max_hi = max(l_hi, r_hi)
        candidates_x = [min(l_hi, r_hi) + 1, max(l_lo, r_lo), min(l_lo, r_lo), max_hi + 1, 0, 1]
        wx_found: Optional[int] = None

        def _eval_rng(x: int, lo_v: int, hi_v: int, mode: str) -> Optional[int]:
            if mode == "clamp":
                return lo_v if x < lo_v else (hi_v if x > hi_v else x)
            return x if (lo_v <= x <= hi_v) else None

        for x_t in candidates_x:
            if _eval_rng(x_t, l_lo, l_hi, l_mode) != _eval_rng(x_t, r_lo, r_hi, r_mode):
                wx_found = x_t
                break
        if wx_found is None:
            raise ValueError("unable to find finite divergence witness for clamped_range")
        reasons = []
        if (l_lo, l_hi) != (r_lo, r_hi):
            reasons.append(f"bounds differ: [{l_lo}, {l_hi}] vs [{r_lo}, {r_hi}]")
        if l_mode != r_mode:
            reasons.append(f"out-of-range behavior differs: {l_mode} vs {r_mode}")
        lines = [
            f"namespace {ns}",
            f"-- Cross-language divergence ({l_lang} vs {r_lang}): clamped_range",
            f"abbrev inDomain (x : Nat) : Prop := x ≤ {max(max_hi, wx_found) + 10}",
            f"def leftModel (x : Nat) : Option Nat := {l_body}",
            f"def rightModel (x : Nat) : Option Nat := {r_body}",
            "",
            "theorem kernels_divergence_counterexample :",
            "    ∃ x : Nat, inDomain x ∧ leftModel x ≠ rightModel x := by",
            f"  refine ⟨{wx_found}, by decide, by decide⟩",
            "",
            "#print axioms kernels_divergence_counterexample",
            f"end {ns}",
        ]
        thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Range divergence proved at x={wx_found} ({'; '.join(reasons)})")]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "DIVERGENCE_PROVED",
            "equivalent": False,
            "divergence_reasons": reasons,
            "witness": {"x": wx_found},
        }
        return "\n".join(lines), thms, meta

    # ------------------------------------------------------------------
    # Family 7: balance_transfer
    # ------------------------------------------------------------------
    if family == "balance_transfer":
        l_u = bool(lp.get("guards_underflow", True))
        r_u = bool(rp.get("guards_underflow", True))
        l_p = bool(lp.get("requires_positive", True))
        r_p = bool(rp.get("requires_positive", True))

        def _bt_body(gu: bool, rp_flag: bool) -> str:
            conds = []
            if rp_flag:
                conds.append("0 < amt")
            if gu:
                conds.append("amt ≤ src")
            if not conds:
                return "some (src - amt, dst + amt)"
            return f"if {' ∧ '.join(conds)} then some (src - amt, dst + amt) else none"

        l_body = _bt_body(l_u, l_p)
        r_body = _bt_body(r_u, r_p)

        if l_u == r_u and l_p == r_p:
            lines = [
                f"namespace {ns}",
                f"-- Cross-language equivalence ({l_lang} vs {r_lang}): balance_transfer",
                f"abbrev inDomain (src dst amt : Nat) : Prop := src ≤ {_U64_MAX} ∧ dst + amt ≤ {_U64_MAX}",
                f"def leftModel (src dst amt : Nat) : Option (Nat × Nat) := {l_body}",
                f"def rightModel (src dst amt : Nat) : Option (Nat × Nat) := {r_body}",
                "",
                "theorem domain_nonempty : ∃ src dst amt : Nat, inDomain src dst amt := by",
                "  refine ⟨100, 0, 50, by decide⟩",
                "",
                "theorem kernels_equivalent (src dst amt : Nat) (_hdom : inDomain src dst amt) :",
                "    leftModel src dst amt = rightModel src dst amt := by",
                "  rfl",
                "",
                "#print axioms domain_nonempty",
                "#print axioms kernels_equivalent",
                f"end {ns}",
            ]
            thms = [
                _thm(ns, "domain_nonempty", "proved", "Balance transfer domain is non-empty"),
                _thm(ns, "kernels_equivalent", "proved", "Balance transfer state-transition models agree universally"),
            ]
            meta = {
                "namespace": ns,
                "family": family,
                "predicted_verdict": "EQUIVALENT_NO_SORRY",
                "equivalent": True,
                "divergence_reasons": [],
                "witness": None,
            }
            return "\n".join(lines), thms, meta

        # Witness: underflow (src=10, dst=0, amt=20) or zero-amount (src=10, dst=0, amt=0)
        w_src, w_dst, w_amt = (10, 0, 20) if l_u != r_u else (10, 0, 0)
        reasons = []
        if l_u != r_u:
            reasons.append(f"underflow guard differs: left={l_u} vs right={r_u}")
        if l_p != r_p:
            reasons.append(f"positive-amount guard differs: left={l_p} vs right={r_p}")
        lines = [
            f"namespace {ns}",
            f"-- Cross-language divergence ({l_lang} vs {r_lang}): balance_transfer",
            f"abbrev inDomain (src dst amt : Nat) : Prop := src ≤ {_U64_MAX} ∧ dst + amt ≤ {_U64_MAX}",
            f"def leftModel (src dst amt : Nat) : Option (Nat × Nat) := {l_body}",
            f"def rightModel (src dst amt : Nat) : Option (Nat × Nat) := {r_body}",
            "",
            "theorem kernels_divergence_counterexample :",
            "    ∃ src dst amt : Nat, inDomain src dst amt ∧ leftModel src dst amt ≠ rightModel src dst amt := by",
            f"  refine ⟨{w_src}, {w_dst}, {w_amt}, by decide, by decide⟩",
            "",
            "#print axioms kernels_divergence_counterexample",
            f"end {ns}",
        ]
        thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Balance transfer guard divergence proved at (src={w_src}, dst={w_dst}, amt={w_amt})")]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "DIVERGENCE_PROVED",
            "equivalent": False,
            "divergence_reasons": reasons,
            "witness": {"src": w_src, "dst": w_dst, "amt": w_amt},
        }
        return "\n".join(lines), thms, meta

    # ------------------------------------------------------------------
    # Family 8: arithmetic_binary
    # ------------------------------------------------------------------
    l_op = str(lp.get("op") or "add")
    r_op = str(rp.get("op") or "add")
    op_expr = {
        "add": "x + y",
        "sub": "x - y",
        "mul": "x * y",
        "div_floor": "x / y",
        "mod": "x % y",
    }
    l_body = op_expr.get(l_op, "x + y")
    r_body = op_expr.get(r_op, "x + y")

    if l_op == r_op:
        lines = [
            f"namespace {ns}",
            f"-- Cross-language equivalence ({l_lang} vs {r_lang}): arithmetic ({l_op})",
            "abbrev inDomain (x y : Nat) : Prop := 1 ≤ x ∧ 1 ≤ y ∧ x ≤ 10000 ∧ y ≤ 10000",
            f"def leftModel (x y : Nat) : Nat := {l_body}",
            f"def rightModel (x y : Nat) : Nat := {r_body}",
            "",
            "theorem domain_nonempty : ∃ x y : Nat, inDomain x y := by",
            "  refine ⟨2, 3, by decide⟩",
            "",
            "theorem kernels_equivalent (x y : Nat) (_hdom : inDomain x y) :",
            "    leftModel x y = rightModel x y := by",
            "  rfl",
            "",
            "#print axioms domain_nonempty",
            "#print axioms kernels_equivalent",
            f"end {ns}",
        ]
        thms = [
            _thm(ns, "domain_nonempty", "proved", "Arithmetic domain is non-empty"),
            _thm(ns, "kernels_equivalent", "proved", f"Binary arithmetic kernels agree universally (`{l_op}`)"),
        ]
        meta = {
            "namespace": ns,
            "family": family,
            "predicted_verdict": "EQUIVALENT_NO_SORRY",
            "equivalent": True,
            "divergence_reasons": [],
            "witness": None,
        }
        return "\n".join(lines), thms, meta

    lines = [
        f"namespace {ns}",
        f"-- Cross-language divergence ({l_lang} vs {r_lang}): arithmetic ({l_op} vs {r_op})",
        "abbrev inDomain (x y : Nat) : Prop := 1 ≤ x ∧ 1 ≤ y ∧ x ≤ 10000 ∧ y ≤ 10000",
        f"def leftModel (x y : Nat) : Nat := {l_body}",
        f"def rightModel (x y : Nat) : Nat := {r_body}",
        "",
        "theorem kernels_divergence_counterexample :",
        "    ∃ x y : Nat, inDomain x y ∧ leftModel x y ≠ rightModel x y := by",
        "  refine ⟨7, 3, by decide, by decide⟩",
        "",
        "#print axioms kernels_divergence_counterexample",
        f"end {ns}",
    ]
    thms = [_thm(ns, "kernels_divergence_counterexample", "disproved_in_model", f"Arithmetic operation divergence proved at (7, 3): `{l_op}` vs `{r_op}`")]
    meta = {
        "namespace": ns,
        "family": family,
        "predicted_verdict": "DIVERGENCE_PROVED",
        "equivalent": False,
        "divergence_reasons": [f"arithmetic operator differs: {l_op} vs {r_op}"],
        "witness": {"x": 7, "y": 3},
    }
    return "\n".join(lines), thms, meta


# ---------------------------------------------------------------------------
# End-to-End Cross-Language Equivalence Runner
# ---------------------------------------------------------------------------


def run_equivalence_check(
    left_target: str,
    right_target: str,
    *,
    fn_name: Optional[str] = None,
    verify_lean: bool = True,
    allowed_root: Optional[Path] = None,
) -> Dict[str, Any]:
    """Compare two kernels across Rattle (.rt), Rootbit (.root), and/or Rust (.rs) in Lean 4.

    Enforces `allowed_root` jail + symlink (`O_NOFOLLOW`) protection on BOTH targets.
    """
    l_src, l_lang, l_file, l_sha = _load_target_source(left_target, allowed_root=allowed_root)
    r_src, r_lang, r_file, r_sha = _load_target_source(right_target, allowed_root=allowed_root)

    left_kernel = extract_comparable_kernel(l_src, l_lang, l_file, fn_name=fn_name)
    right_kernel = extract_comparable_kernel(r_src, r_lang, r_file, fn_name=fn_name)

    base_report: Dict[str, Any] = {
        "format": EQUIV_FORMAT,
        "left": {
            "target": str(left_target),
            "filename": l_file,
            "language": l_lang,
            "sha256": l_sha,
            "kernel": left_kernel,
        },
        "right": {
            "target": str(right_target),
            "filename": r_file,
            "language": r_lang,
            "sha256": r_sha,
            "kernel": right_kernel,
        },
        "not_claimed": [
            "full_compiler_mir_to_sbpf_lowering_equivalence",
            "solana_runtime_account_deserialization_equivalence",
            "on_chain_deployment_certification",
        ],
    }

    family = _are_comparable_families(
        str(left_kernel.get("family") or "unknown"),
        str(right_kernel.get("family") or "unknown"),
    )
    if family is None:
        base_report.update({
            "verdict": "INCOMPARABLE",
            "equivalent": None,
            "comparison": {
                "family": None,
                "compatible": False,
                "divergence_reasons": [
                    f"incompatible or unrecognized kernel families: {left_kernel.get('family')!r} vs {right_kernel.get('family')!r}"
                ],
                "witness": None,
            },
            "lean_verified": False,
            "lean_toolchain": None,
            "lean_model_sha256": None,
            "lean_source": None,
            "results": [],
        })
        return base_report

    lean_source, theorem_specs, meta = synthesize_equivalence_lean(left_kernel, right_kernel)
    safe_l_file = _sanitize_lean_comment(l_file)
    safe_r_file = _sanitize_lean_comment(r_file)
    header = "\n".join([
        "-- Auto-generated by LEAN CAT Cross-Language Equivalence Engine (leancat.equiv.v1).",
        f"-- Left: {l_lang} ({safe_l_file}) | Right: {r_lang} ({safe_r_file}) | Family: {family}",
        "",
    ])
    full_lean = header + lean_source.rstrip() + "\n"
    audit_lean_source_safety(full_lean)
    lean_sha = digest(full_lean.encode("utf-8"))

    comparison_info: Dict[str, Any] = {
        "family": family,
        "compatible": True,
        "divergence_reasons": list(meta.get("divergence_reasons") or []),
        "witness": meta.get("witness"),
    }

    if not verify_lean:
        predicted = str(meta.get("predicted_verdict") or "SYNTHESIZED_ONLY")
        base_report.update({
            "verdict": "SYNTHESIZED_EQUIVALENT" if meta.get("equivalent") else "SYNTHESIZED_DIVERGENCE",
            "predicted_verdict": predicted,
            "equivalent": bool(meta.get("equivalent")),
            "comparison": comparison_info,
            "lean_verified": False,
            "lean_toolchain": None,
            "lean_model_sha256": lean_sha,
            "lean_source": full_lean,
            "results": [
                {
                    "theorem": t["theorem"],
                    "status": "unverified",
                    "conclusion": t["summary"],
                    "axioms": [],
                }
                for t in theorem_specs
            ],
        })
        return base_report

    lean_cmd, toolchain_label = find_lean_command()
    tmp_dir = Path(tempfile.mkdtemp(prefix="leancat-equiv-"))
    try:
        lean_file = tmp_dir / "Equivalence.lean"
        lean_file.write_text(full_lean, encoding="utf-8")
        checked = subprocess.run(
            [*lean_cmd, str(lean_file)],
            capture_output=True,
            text=True,
            timeout=90,
            env=sanitized_lean_env(),
        )
        if checked.returncode != 0:
            err_lines = (checked.stderr or checked.stdout).strip().splitlines()[:8]
            raise ValueError("Lean 4 equivalence verification failed: " + " | ".join(err_lines))

        axiom_map = parse_axiom_output(checked.stdout)
        results: List[Dict[str, Any]] = []
        saw_divergence = False
        for t in theorem_specs:
            thm_name = str(t["theorem"])
            if thm_name not in axiom_map:
                raise ValueError(f"missing Lean axiom audit output for {thm_name}")
            used_axioms = axiom_map[thm_name]
            if not set(used_axioms).issubset(ALLOWED_AXIOMS):
                raise ValueError(f"unapproved axioms in {thm_name}: {used_axioms}")
            status = str(t["status"])
            if status == "disproved_in_model":
                saw_divergence = True
            results.append({
                "theorem": thm_name,
                "status": status,
                "conclusion": str(t["summary"]),
                "axioms": used_axioms,
            })

        verdict = "DIVERGENCE_PROVED" if saw_divergence else "EQUIVALENT_NO_SORRY"
        base_report.update({
            "verdict": verdict,
            "equivalent": not saw_divergence,
            "comparison": comparison_info,
            "lean_verified": True,
            "lean_toolchain": toolchain_label,
            "lean_model_sha256": lean_sha,
            "lean_source": full_lean,
            "results": results,
        })
        return base_report
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
