"""Charon + Aeneas Rust-to-Lean 4 readiness analyzer, crate exporter, and extraction bridge."""
from __future__ import annotations

import errno
import os
import re
import shutil
import stat
import subprocess
from collections import Counter
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

from leancat.analyze.rust_parser import (
    FunctionItem,
    ProgramIR,
    _find_matching,
    _leading_attributes,
    _split_top_level,
)
from leancat.common import digest
from leancat.config import scrub_secrets

_SAFE_ENV_KEYS: Tuple[str, ...] = (
    "PATH",
    "HOME",
    "USER",
    "LOGNAME",
    "LANG",
    "LC_ALL",
    "LC_CTYPE",
    "TMPDIR",
    "TEMP",
    "TMP",
    "RUSTUP_HOME",
    "CARGO_HOME",
    "ELAN_HOME",
    "TERM",
)

_RUST_KEYWORDS = frozenset({
    "as", "async", "await", "break", "const", "continue", "crate", "dyn",
    "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in",
    "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
    "self", "Self", "static", "struct", "super", "trait", "true", "type",
    "unsafe", "use", "where", "while", "abstract", "become", "box", "do",
    "final", "macro", "override", "priv", "try", "typeof", "unsized",
    "virtual", "yield",
})

_STD_DERIVES = frozenset({
    "Debug",
    "Clone",
    "Copy",
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "Default",
    "Hash",
})

# Hard language/runtime blockers that prevent direct Aeneas extraction (and are reported as incompatible)
_HARD_BLOCKER_PATTERNS: Tuple[Tuple[str, re.Pattern], ...] = (
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("raw_pointer", re.compile(r"\*(?:const|mut)\b")),
    ("async", re.compile(r"\basync\b|\.\s*await\b")),
    ("interior_mutability_or_rc", re.compile(r"\b(?:RefCell|Rc|Arc|Mutex|RwLock)\b")),
    ("dyn_trait_object", re.compile(r"\bdyn\s+[A-Za-z_]")),
    (
        "cpi",
        re.compile(
            r"\b(?:invoke_signed|invoke|CpiContext|token::transfer|token_interface::transfer|system_program::transfer)\b"
        ),
    ),
    (
        "solana_sysvar",
        re.compile(
            r"solana_program::sysvar|\b(?:Clock|Rent|EpochSchedule|SlotHashes|Instructions)::get\b"
        ),
    ),
    ("ffi_or_transmute", re.compile(r'\bextern\s+"|\btransmute\b')),
)

# Solana / Anchor / Pinocchio handler boundary markers (refactorable into pure functional core + thin shell)
_ANCHOR_CONTEXT_RE = re.compile(
    r"\bContext\s*<|\b(?:Account|Signer|Program|UncheckedAccount|InterfaceAccount|SystemAccount)\s*<"
)
_SOLANA_ACCOUNT_RE = re.compile(
    r"\b(?:AccountInfo|AccountView|next_account_info|ProgramResult|ProgramError)\b"
)
_SOLANA_MSG_RE = re.compile(r"\bmsg!\s*\(")
_ANCHOR_MACRO_RE = re.compile(
    r"\b(?:require!|require_eq!|require_neq!|require_gt!|require_gte!|require_lt!|require_lte!|"
    r"require_keys_eq!|require_keys_neq!|err!|emit!)\b"
)
_EXTERNAL_SOLANA_TYPE_RE = re.compile(
    r"\b(?:Pubkey|anchor_lang::|solana_program::|pinocchio::|borsh::|bytemuck::)\b"
)
_NUMERIC_OR_ACCOUNTING_RE = re.compile(
    r"\b(?:checked_add|checked_sub|checked_mul|checked_div|checked_rem|saturating_add|"
    r"saturating_sub|saturating_mul|try_from|u8|u16|u32|u64|u128|i64|i128|"
    r"balance|amount|shares|assets|supply|reserve|fee|limit|deposit|withdraw|stake|"
    r"reward|collateral|debt|price|rate)\b|[+\-*/]=|\.\.="
)


def _augmented_search_path() -> str:
    env_path = os.environ.get("PATH", "")
    parts = [p for p in env_path.split(os.pathsep) if p]
    home = Path.home()
    for extra in (home / ".cargo" / "bin", home / ".elan" / "bin"):
        extra_str = str(extra)
        if extra.is_dir() and extra_str not in parts:
            parts.append(extra_str)
    return os.pathsep.join(parts)


def _sanitized_subprocess_env() -> Dict[str, str]:
    """Return a strictly allowlisted environment with zero API keys or secrets."""
    env: Dict[str, str] = {}
    for key in _SAFE_ENV_KEYS:
        val = os.environ.get(key)
        if val is not None:
            env[key] = val
    search_path = _augmented_search_path()
    if search_path:
        env["PATH"] = search_path
    return env


def _which_tool(name: str, search_path: Optional[str] = None) -> Optional[str]:
    return shutil.which(name, path=search_path if search_path is not None else _augmented_search_path())


def _probe_tool(name: str, env: Dict[str, str], timeout: int = 5) -> Dict[str, Any]:
    binary = _which_tool(name, search_path=env.get("PATH", ""))
    if not binary:
        return {"available": False, "version": None, "path": None}
    version: Optional[str] = None
    try:
        proc = subprocess.run(
            [binary, "--version"],
            capture_output=True,
            text=True,
            timeout=timeout,
            env=env,
        )
        raw = (proc.stdout or proc.stderr or "").strip()
        if proc.returncode == 0 and raw:
            version = raw.splitlines()[0].strip()[:160]
    except Exception:
        version = None
    return {"available": True, "version": version, "path": binary}


def detect_aeneas_toolchain() -> Dict[str, Any]:
    """Safely probe charon, aeneas, cargo, rustc, and lake availability with sanitized env."""
    env = _sanitized_subprocess_env()
    charon = _probe_tool("charon", env)
    aeneas = _probe_tool("aeneas", env)
    cargo = _probe_tool("cargo", env)
    rustc = _probe_tool("rustc", env)
    lake = _probe_tool("lake", env)
    return {
        "charon": charon,
        "aeneas": aeneas,
        "cargo": cargo,
        "rustc": rustc,
        "lake": lake,
        "ready_for_extraction": bool(
            charon["available"] and aeneas["available"] and cargo["available"]
        ),
    }


def _has_single_arg_result(text: str) -> bool:
    """Return True if text uses Anchor-style single-argument `Result<T>` instead of `Result<T, E>`."""
    for m in re.finditer(r"\bResult\s*<", text):
        lt_idx = m.end() - 1
        gt_idx = _find_matching(text, lt_idx, "<", ">")
        if gt_idx == -1:
            continue
        inner = text[lt_idx + 1 : gt_idx].strip()
        args = _split_top_level(inner, ",", include_angles=True)
        if len(args) == 1:
            return True
    return False


def _function_masked_signature_and_attrs(ir: ProgramIR, fn: FunctionItem) -> Tuple[str, List[str]]:
    masked = ir.masked_files.get(fn.file, "")
    if not masked:
        return f"fn {fn.name}({fn.params}) -> {fn.return_type}", []
    lines = masked.splitlines()
    start_idx = max(0, fn.start_line - 1)
    body_idx = max(start_idx + 1, min(len(lines), fn.body_start_line or fn.start_line))
    sig_slice = "\n".join(lines[start_idx:body_idx])

    # Collect leading attributes immediately before start_line
    line_offset = sum(len(ln) + 1 for ln in lines[:start_idx])
    fn_match = re.search(rf"\b(?:pub(?:\s*\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+{re.escape(fn.name)}\b", masked[line_offset:])
    attrs: List[str] = []
    if fn_match is not None:
        attrs, _ = _leading_attributes(masked, line_offset + fn_match.start())
    return sig_slice, attrs


def _classify_function(ir: ProgramIR, fn: FunctionItem) -> Tuple[str, List[str], Optional[str]]:
    """Classify a Rust FunctionItem into ('ready' | 'refactorable' | 'incompatible', blockers, hint)."""
    sig_masked, attrs = _function_masked_signature_and_attrs(ir, fn)
    full_masked = f"{sig_masked}\n{fn.masked_body}"
    params_and_ret = f"{fn.params} {fn.return_type}"

    if any(re.search(r"#\[\s*test\s*\]", a) for a in attrs):
        return "incompatible", ["test_function"], None

    hard_blockers: List[str] = []
    for label, pattern in _HARD_BLOCKER_PATTERNS:
        if pattern.search(full_masked):
            hard_blockers.append(label)

    boundary_blockers: List[str] = []
    is_anchor_handler = bool(fn.is_instruction or _ANCHOR_CONTEXT_RE.search(params_and_ret))
    is_native_handler = bool(_SOLANA_ACCOUNT_RE.search(full_masked))
    if is_anchor_handler:
        boundary_blockers.append("anchor_context")
    if is_native_handler:
        boundary_blockers.append("solana_account_info")
    if _SOLANA_MSG_RE.search(full_masked):
        boundary_blockers.append("solana_msg")
    if _ANCHOR_MACRO_RE.search(fn.masked_body):
        boundary_blockers.append("anchor_macros")
    if _EXTERNAL_SOLANA_TYPE_RE.search(full_masked) or _has_single_arg_result(params_and_ret):
        boundary_blockers.append("solana_framework_type")

    all_blockers = hard_blockers + boundary_blockers

    if not all_blockers:
        return "ready", [], None

    # Anchor/native instruction handler with numeric/accounting logic and no hard language/CPI blockers
    if (
        not hard_blockers
        and (is_anchor_handler or is_native_handler)
        and _NUMERIC_OR_ACCOUNTING_RE.search(f"{params_and_ret}\n{fn.masked_body}")
    ):
        hint = (
            f"Extract numeric/accounting logic from `{fn.name}` into a pure function "
            f"`compute_{fn.name}(...)` in `src/core.rs` (no `Context`/`AccountInfo`), "
            f"leaving `{fn.name}` as a thin Solana shell for Charon + Aeneas Lean 4 extraction."
        )
        return "refactorable", all_blockers, hint

    return "incompatible", all_blockers, None


def analyze_aeneas_readiness(ir: ProgramIR) -> Dict[str, Any]:
    """Classify every Rust function in ProgramIR for Charon + Aeneas Lean 4 extraction."""
    ready_functions: List[Dict[str, Any]] = []
    refactor_candidates: List[Dict[str, Any]] = []
    incompatible_functions: List[Dict[str, Any]] = []
    blocker_counts: Counter = Counter()

    for fn in ir.functions:
        status, blockers, hint = _classify_function(ir, fn)
        for b in blockers:
            blocker_counts[b] += 1
        if status == "ready":
            ready_functions.append({
                "name": fn.name,
                "file": fn.file,
                "line": fn.start_line,
                "params": fn.params,
                "return_type": fn.return_type,
            })
        elif status == "refactorable":
            refactor_candidates.append({
                "name": fn.name,
                "file": fn.file,
                "line": fn.start_line,
                "hint": hint or "",
            })
        else:
            incompatible_functions.append({
                "name": fn.name,
                "file": fn.file,
                "line": fn.start_line,
                "blockers": blockers,
            })

    return {
        "total_functions": len(ir.functions),
        "ready_count": len(ready_functions),
        "refactorable_count": len(refactor_candidates),
        "incompatible_count": len(incompatible_functions),
        "ready_functions": ready_functions,
        "refactor_candidates": refactor_candidates,
        "incompatible_functions": incompatible_functions,
        "blockers_summary": dict(sorted(blocker_counts.items())),
    }


def _sanitize_crate_name(raw_name: str) -> str:
    cleaned = re.sub(r"[^a-z0-9_]+", "_", str(raw_name or "").strip().lower())
    cleaned = re.sub(r"_+", "_", cleaned).strip("_")
    if not cleaned:
        return "leancat_core"
    if cleaned[0].isdigit() or cleaned in _RUST_KEYWORDS:
        cleaned = f"leancat_{cleaned}"
    return cleaned[:64]


def _pascal_case(ident: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", ident) if p]
    if not parts:
        return "LeancatCore"
    out = "".join(p[:1].upper() + p[1:] for p in parts)
    if out[0].isdigit():
        out = "M" + out
    return out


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


def _reject_symlink_path(path: Path) -> None:
    """Reject symlink target or unsafe symlink ancestor directories."""
    if path.is_symlink():
        raise ValueError(f"refusing to use symlink path: {path}")
    for ancestor in path.parents:
        if ancestor == Path(ancestor.anchor):
            break
        if ancestor.is_symlink() and not _is_macos_system_symlink(ancestor):
            raise ValueError(f"refusing to traverse symlink directory: {ancestor}")


def _write_file_nosymlink(path: Path, content: str) -> str:
    """Safely write UTF-8 text rejecting symlinks via O_NOFOLLOW and return its SHA-256 hex digest."""
    _reject_symlink_path(path)
    if path.exists() and not path.is_file():
        raise ValueError(f"refusing to write non-regular file: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    _reject_symlink_path(path.parent)

    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(path, flags, 0o644)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to write through symlink: {path}") from exc
        raise
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"refusing to write non-regular file: {path}")
    except Exception:
        os.close(fd)
        raise
    raw = content.encode("utf-8")
    with os.fdopen(fd, "wb") as handle:
        handle.write(raw)
    return digest(raw)


def _find_enclosing_impl_header(source: str, masked: str, fn_offset: int) -> Optional[str]:
    """Return the enclosing inherent `impl ...` header if fn_offset sits inside an impl block."""
    for m in re.finditer(r"\bimpl\b[^{;]*\{", masked):
        open_idx = m.end() - 1
        if open_idx >= fn_offset:
            break
        close_idx = _find_matching(masked, open_idx, "{", "}")
        if close_idx != -1 and open_idx < fn_offset < close_idx:
            header = " ".join(source[m.start() : open_idx].split()).strip()
            # Only preserve inherent impls (skip `impl ExternalTrait for ...`)
            if " for " not in header:
                return header
            return None
    return None


def _extract_function_source(source: str, masked: str, fn: FunctionItem) -> Optional[str]:
    """Extract the exact Rust source span for a FunctionItem (wrapping inherent impl methods)."""
    lines = masked.splitlines(keepends=True)
    if not lines or fn.start_line < 1 or fn.start_line > len(lines):
        return None
    line_offset = sum(len(ln) for ln in lines[: fn.start_line - 1])
    pattern = re.compile(
        rf"\b(?:pub(?:\s*\([^)]*\))?\s+)?(?:const\s+)?fn\s+{re.escape(fn.name)}\s*(?:<[^>]*>)?\s*\("
    )
    m = pattern.search(masked, line_offset)
    if m is None:
        return None
    paren_open = m.end() - 1
    paren_close = _find_matching(masked, paren_open, "(", ")")
    if paren_close == -1:
        return None
    scan = paren_close + 1
    brace_open = -1
    while scan < len(masked):
        if masked[scan] == "{":
            brace_open = scan
            break
        if masked[scan] == ";":
            return None
        scan += 1
    if brace_open == -1:
        return None
    brace_close = _find_matching(masked, brace_open, "{", "}")
    if brace_close == -1:
        return None

    snippet = source[m.start() : brace_close + 1].strip()
    if not re.match(r"^pub(?:\s*\([^)]*\))?\s+", snippet):
        snippet = "pub " + snippet

    impl_header = _find_enclosing_impl_header(source, masked, m.start())
    if impl_header:
        indented = "\n".join(f"    {ln}" if ln.strip() else "" for ln in snippet.splitlines())
        return f"{impl_header} {{\n{indented}\n}}"
    return snippet


def _clean_std_derive_attr(raw_attrs: Sequence[str]) -> str:
    """Keep only standard-library derives from leading attributes."""
    derives: List[str] = []
    for attr in raw_attrs:
        m = re.match(r"#\[\s*derive\s*\((.*)\)\s*\]$", attr.strip(), re.DOTALL)
        if not m:
            continue
        for tok in _split_top_level(m.group(1), ",", include_angles=False):
            name = tok.strip().split("::")[-1]
            if name in _STD_DERIVES and name not in derives:
                derives.append(name)
    if not derives:
        return ""
    return f"#[derive({', '.join(derives)})]\n"


def _collect_pure_support_items(ir: ProgramIR) -> Dict[str, str]:
    """Collect pure, non-Anchor structs, enums, consts, and type aliases from ProgramIR."""
    items: Dict[str, str] = {}

    def _is_pure_snippet(masked_snip: str, attr_blob: str) -> bool:
        if re.search(r"derive\s*\([^)]*\bAccounts\b", attr_blob):
            return False
        if re.search(r"#\[\s*(?:account|error_code|program)\b", attr_blob):
            return False
        if _ANCHOR_CONTEXT_RE.search(masked_snip) or _SOLANA_ACCOUNT_RE.search(masked_snip):
            return False
        if _EXTERNAL_SOLANA_TYPE_RE.search(masked_snip):
            return False
        for _, pat in _HARD_BLOCKER_PATTERNS:
            if pat.search(masked_snip):
                return False
        return True

    for relpath, source in sorted(ir.files.items()):
        masked = ir.masked_files.get(relpath, "")
        # Structs and enums
        for kind in ("struct", "enum"):
            for m in re.finditer(
                rf"\b(?:pub(?:\s*\([^)]*\))?\s+)?{kind}\s+([A-Za-z_][A-Za-z0-9_]*)\b[^{{;]*\{{",
                masked,
            ):
                name = m.group(1)
                if name in items:
                    continue
                open_idx = m.end() - 1
                close_idx = _find_matching(masked, open_idx, "{", "}")
                if close_idx == -1:
                    continue
                attrs, _ = _leading_attributes(masked, m.start())
                attr_blob = "\n".join(attrs)
                masked_snip = masked[m.start() : close_idx + 1]
                if not _is_pure_snippet(masked_snip, attr_blob):
                    continue
                raw_snip = source[m.start() : close_idx + 1].strip()
                if not re.match(r"^pub(?:\s*\([^)]*\))?\s+", raw_snip):
                    raw_snip = "pub " + raw_snip
                derive_prefix = _clean_std_derive_attr(attrs)
                items[name] = f"{derive_prefix}{raw_snip}"

        # Top-level const and type items
        for m in re.finditer(
            r"(?:^|\n)[ \t]*(?:pub(?:\s*\([^)]*\))?\s+)?(?:const|type)\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^;=]+)?=\s*[^;]+;",
            masked,
        ):
            name = m.group(1)
            if name in items:
                continue
            start_pos = m.start()
            if masked[start_pos] == "\n":
                start_pos += 1
            masked_snip = masked[start_pos : m.end()]
            if not _is_pure_snippet(masked_snip, ""):
                continue
            raw_snip = source[start_pos : m.end()].strip()
            if not re.match(r"^pub(?:\s*\([^)]*\))?\s+", raw_snip):
                raw_snip = "pub " + raw_snip
            items[name] = raw_snip

    return items


def _select_referenced_items(
    support_items: Dict[str, str], fn_sources: Sequence[str]
) -> List[Tuple[str, str]]:
    """Transitively select support items referenced by exported pure Rust functions."""
    selected: Set[str] = set()
    frontier = "\n".join(fn_sources)
    changed = True
    while changed:
        changed = False
        for name, code in support_items.items():
            if name in selected:
                continue
            if re.search(rf"\b{re.escape(name)}\b", frontier):
                selected.add(name)
                frontier += "\n" + code
                changed = True
    return [(name, support_items[name]) for name in sorted(selected)]


def export_aeneas_crate(
    ir: ProgramIR,
    out_dir: Path,
    *,
    crate_name: str = "leancat_core",
) -> Dict[str, Any]:
    """Export all Aeneas-ready pure Rust functions into a standalone compilable library crate."""
    out_path = Path(out_dir)
    _reject_symlink_path(out_path)
    if out_path.exists() and not out_path.is_dir():
        raise ValueError(f"export destination exists and is not a directory: {out_path}")

    sanitized_name = _sanitize_crate_name(crate_name)
    lean_module = _pascal_case(sanitized_name)

    readiness = analyze_aeneas_readiness(ir)
    ready_keys = {
        (item["file"], item["line"], item["name"])
        for item in readiness["ready_functions"]
    }

    exported_functions: List[str] = []
    exported_fn_sources: List[str] = []
    seen_fn_names: Set[str] = set()

    for fn in ir.functions:
        if (fn.file, fn.start_line, fn.name) not in ready_keys:
            continue
        if fn.name in seen_fn_names:
            continue
        source = ir.files.get(fn.file, "")
        masked = ir.masked_files.get(fn.file, "")
        snippet = _extract_function_source(source, masked, fn)
        if snippet is None:
            continue
        seen_fn_names.add(fn.name)
        exported_functions.append(fn.name)
        exported_fn_sources.append(snippet)

    support_items = _collect_pure_support_items(ir)
    selected_support = _select_referenced_items(support_items, exported_fn_sources)

    lib_sections: List[str] = [
        f"//! Pure Rust functional core (`{sanitized_name}`) exported by LEAN CAT",
        "//! for Charon + Aeneas Rust-to-Lean 4 extraction.",
        "",
    ]
    if selected_support:
        for _, code in selected_support:
            lib_sections.append(code)
            lib_sections.append("")
    if exported_fn_sources:
        for fn_src in exported_fn_sources:
            lib_sections.append(fn_src)
            lib_sections.append("")
    else:
        lib_sections.append(
            "// No pure Aeneas-ready functions were found in the analyzed workspace."
        )
        lib_sections.append(
            "// Refactor numeric/accounting logic out of Solana handlers into pure Rust functions."
        )
        lib_sections.append("")

    cargo_toml = (
        "[package]\n"
        f'name = "{sanitized_name}"\n'
        'version = "0.1.0"\n'
        'edition = "2021"\n'
        "\n"
        "[lib]\n"
        'path = "src/lib.rs"\n'
        "\n"
        "[profile.release]\n"
        "overflow-checks = true\n"
    )

    lakefile_toml = (
        f'name = "{sanitized_name}"\n'
        'version = "0.1.0"\n'
        f'defaultTargets = ["{lean_module}"]\n'
        "\n"
        "[[lean_lib]]\n"
        f'name = "{lean_module}"\n'
    )

    fn_list_md = (
        "\n".join(f"- `{name}`" for name in exported_functions)
        if exported_functions
        else "- *(none — refactor Solana handler math into pure Rust first)*"
    )
    readme_md = (
        f"# `{sanitized_name}` — Charon + Aeneas Rust-to-Lean 4 Extraction Crate\n\n"
        "This standalone, zero-dependency Rust functional-core crate was exported by **LEAN CAT**.\n\n"
        "## Exported Pure Functions\n"
        f"{fn_list_md}\n\n"
        "## Local Compile Check\n"
        "```bash\n"
        "rustc --crate-type lib --edition 2021 src/lib.rs\n"
        "cargo check\n"
        "```\n\n"
        "## Charon + Aeneas Extraction to Lean 4\n"
        "```bash\n"
        f"charon cargo --dest-file {sanitized_name}.llbc\n"
        f"aeneas -backend lean -dest ./lean {sanitized_name}.llbc\n"
        "```\n"
    )

    out_path.mkdir(parents=True, exist_ok=True)
    _reject_symlink_path(out_path)
    src_dir = out_path / "src"
    _reject_symlink_path(src_dir)
    src_dir.mkdir(parents=True, exist_ok=True)

    file_contents = {
        "Cargo.toml": cargo_toml,
        "src/lib.rs": "\n".join(lib_sections),
        "lakefile.toml": lakefile_toml,
        "README_AENEAS.md": readme_md,
    }

    source_sha256: Dict[str, str] = {}
    for relpath, content in sorted(file_contents.items()):
        source_sha256[relpath] = _write_file_nosymlink(out_path / relpath, content)

    return {
        "out_dir": str(out_path),
        "crate_name": sanitized_name,
        "exported_functions": exported_functions,
        "files": sorted(file_contents.keys()),
        "source_sha256": source_sha256,
    }


def _read_regular_bytes_nosymlink(path: Path) -> bytes:
    if path.is_symlink():
        raise ValueError(f"refusing to read symlink file: {path}")
    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"expected a regular file: {path}")
    except Exception:
        os.close(fd)
        raise
    with os.fdopen(fd, "rb") as handle:
        return handle.read()


def _hash_lean_files(out_lean_dir: Path) -> Dict[str, str]:
    lean_hashes: Dict[str, str] = {}
    for root, dirs, files in os.walk(out_lean_dir, followlinks=False):
        root_path = Path(root)
        dirs[:] = sorted(d for d in dirs if not (root_path / d).is_symlink())
        for fname in sorted(files):
            if not fname.endswith(".lean"):
                continue
            fpath = root_path / fname
            if fpath.is_symlink():
                continue
            rel = fpath.relative_to(out_lean_dir).as_posix()
            lean_hashes[rel] = digest(_read_regular_bytes_nosymlink(fpath))
    return lean_hashes


def run_aeneas_extraction(
    crate_dir: Path,
    out_lean_dir: Path,
    *,
    timeout: int = 180,
    runner: Optional[Callable[..., Any]] = None,
) -> Dict[str, Any]:
    """Run Charon + Aeneas extraction (Rust -> LLBC -> Lean 4) with sanitized env."""
    crate_path = Path(crate_dir)
    lean_out_path = Path(out_lean_dir)

    _reject_symlink_path(crate_path)
    if not crate_path.is_dir():
        raise ValueError(f"crate_dir does not exist or is not a directory: {crate_path}")

    _reject_symlink_path(lean_out_path)
    if lean_out_path.exists() and not lean_out_path.is_dir():
        raise ValueError(f"out_lean_dir exists and is not a directory: {lean_out_path}")
    lean_out_path.mkdir(parents=True, exist_ok=True)
    _reject_symlink_path(lean_out_path)

    env = _sanitized_subprocess_env()
    exec_fn = runner or subprocess.run

    if runner is None:
        toolchain = detect_aeneas_toolchain()
        if not toolchain["charon"]["available"]:
            raise RuntimeError(
                "charon binary not found on PATH; install Charon + Aeneas to run live LLBC extraction."
            )
        if not toolchain["aeneas"]["available"]:
            raise RuntimeError(
                "aeneas binary not found on PATH; install Aeneas to run live Lean 4 extraction."
            )
        charon_cmd = str(toolchain["charon"]["path"])
        aeneas_cmd = str(toolchain["aeneas"]["path"])
        charon_version = toolchain["charon"]["version"] or "unknown"
        aeneas_version = toolchain["aeneas"]["version"] or "unknown"
    else:
        charon_cmd = "charon"
        aeneas_cmd = "aeneas"
        toolchain = detect_aeneas_toolchain()
        charon_version = toolchain["charon"]["version"] or "mocked"
        aeneas_version = toolchain["aeneas"]["version"] or "mocked"

    llbc_name = f"{_sanitize_crate_name(crate_path.name)}.llbc"
    llbc_file = lean_out_path / llbc_name
    _reject_symlink_path(llbc_file)

    charon_proc = exec_fn(
        [charon_cmd, "cargo", "--dest-file", str(llbc_file)],
        cwd=str(crate_path),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if getattr(charon_proc, "returncode", 0) != 0:
        detail = scrub_secrets((getattr(charon_proc, "stderr", "") or getattr(charon_proc, "stdout", "") or "").strip())
        raise RuntimeError(f"charon cargo failed (exit {charon_proc.returncode}): {detail}")

    aeneas_proc = exec_fn(
        [aeneas_cmd, "-backend", "lean", "-dest", str(lean_out_path), str(llbc_file)],
        cwd=str(crate_path),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if getattr(aeneas_proc, "returncode", 0) != 0:
        detail = scrub_secrets((getattr(aeneas_proc, "stderr", "") or getattr(aeneas_proc, "stdout", "") or "").strip())
        raise RuntimeError(f"aeneas extraction failed (exit {aeneas_proc.returncode}): {detail}")

    lean_files = _hash_lean_files(lean_out_path)
    return {
        "format": "leancat.aeneas-extract.v1",
        "implementation_link": "aeneas_llbc_extracted_rust",
        "llbc_file": str(llbc_file),
        "lean_files": lean_files,
        "charon_version": charon_version,
        "aeneas_version": aeneas_version,
    }
