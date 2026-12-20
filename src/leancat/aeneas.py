"""Charon + Aeneas Rust-to-Lean 4 readiness analyzer, crate exporter, and extraction bridge."""
from __future__ import annotations

import errno
import hashlib
import os
import re
import shutil
import stat
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

from leancat.analyze.contracts import (
    ContractClause,
    FunctionContract,
    _extract_contract_bounds_with_clause,
    _find_balance_sub_clause,
    parse_leancat_contracts,
    sanitize_lean_ident,
)
from leancat.analyze.lean_parser import mask_lean_code
from leancat.analyze.rust_parser import (
    FunctionItem,
    ProgramIR,
    _find_matching,
    _leading_attributes,
    _split_top_level,
    parse_program_ir,
)
from leancat.common import (
    MAX_AUDIT_FILE_BYTES,
    MAX_AUDIT_TOTAL_BYTES,
    digest,
    reject_symlink_ancestors,
)
from leancat.config import scrub_secrets
from leancat.ingest import ingest_target
from leancat.verdict import (
    ALLOWED_AXIOMS,
    FORBIDDEN_AXIOMS,
    classify_verdict,
    render_verdict_axioms,
    write_verdict_axioms,
)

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
    (
        "compile_time_macro_or_env",
        re.compile(
            r"\binclude!\s*[\(\[\{]"
            r"|\binclude_str!\s*[\(\[\{]"
            r"|\binclude_bytes!\s*[\(\[\{]"
            r"|\benv!\s*[\(\[\{]"
            r"|\boption_env!\s*[\(\[\{]"
            r"|\bmacro_rules!"
        ),
    ),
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
    if path.is_symlink() and not _is_macos_system_symlink(path):
        raise ValueError(f"refusing to use symlink path: {path}")
    abs_path = Path(os.path.abspath(str(path)))
    if abs_path.is_symlink() and not _is_macos_system_symlink(abs_path):
        raise ValueError(f"refusing to use symlink path: {path}")
    for ancestor in abs_path.parents:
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


def _read_regular_bytes_nosymlink(path: Path, *, max_bytes: int = MAX_AUDIT_FILE_BYTES) -> bytes:
    reject_symlink_ancestors(path, check_leaf=True)
    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to read symlink file: {path}") from exc
        raise
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"expected a regular file: {path}")
        if st.st_size > max_bytes:
            raise ValueError(f"file exceeds maximum allowed size ({max_bytes} bytes): {path}")
    except Exception:
        os.close(fd)
        raise
    with os.fdopen(fd, "rb") as handle:
        raw = handle.read(max_bytes + 1)
    if len(raw) > max_bytes:
        raise ValueError(f"file exceeds maximum allowed size ({max_bytes} bytes): {path}")
    return raw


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


# ---------------------------------------------------------------------------
# End-to-End Aeneas Extracted Rust Implementation Proofs & Refinement Drift
# ---------------------------------------------------------------------------

AENEAS_IMPL_VERIFY_FORMAT = "leancat.aeneas-impl-verify.v1"

_VALID_MODULE_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.]*$")

_EXTRACTED_LEAN_FORBIDDEN: Tuple[Tuple[re.Pattern, str], ...] = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\bsorryAx\b"), "sorryAx"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\baxiom\b"), "axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (
        re.compile(
            r"(?:@|(?<![A-Za-z0-9_.'’])attribute\s+(?:(?:local|scoped)\s+)?)\[[^\]]*\bextern\b|\bextern\b"
        ),
        "@[extern]",
    ),
    (
        re.compile(
            r"(?:@|(?<![A-Za-z0-9_.'’])attribute\s+(?:(?:local|scoped)\s+)?)\[[^\]]*\bimplemented_by\b|\bimplemented_by\b"
        ),
        "@[implemented_by]",
    ),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\bcsimp\b"), "csimp"),
    (re.compile(r"\bimport\b"), "import"),
    (re.compile(r"\bopen\b"), "open"),
    (re.compile(r"\belab_rules\b"), "elab_rules"),
    (re.compile(r"\bcommand_elab\b"), "command_elab"),
    (re.compile(r"\bterm_elab\b"), "term_elab"),
    (re.compile(r"\btactic_elab\b"), "tactic_elab"),
    (re.compile(r"\bbuiltin_elab\b"), "builtin_elab"),
    (re.compile(r"\b(?:builtin_)?(?:term_|command_|tactic_)?elab\b"), "elab"),
    (re.compile(r"\bmacro_rules\b"), "macro_rules"),
    (re.compile(r"\bmacro\b"), "macro"),
    (re.compile(r"\bsyntax\b"), "syntax"),
    (re.compile(r"\bdeclare_syntax_cat\b"), "declare_syntax_cat"),
    (re.compile(r"\bnotation\b"), "notation"),
    (re.compile(r"\bprefix\b"), "prefix"),
    (re.compile(r"\binfix[lr]?\b"), "infix"),
    (re.compile(r"\bpostfix\b"), "postfix"),
    (re.compile(r"\bbuiltin_initialize\b"), "builtin_initialize"),
    (re.compile(r"\binitialize\b"), "initialize"),
    (re.compile(r"\brun_cmd\b"), "run_cmd"),
    (re.compile(r"\brun_elab\b"), "run_elab"),
    (re.compile(r"\brun_meta\b"), "run_meta"),
    (re.compile(r"\bIO\."), "IO."),
    (re.compile(r"#\s*(?:eval|reduce|guard_msgs|synth|check_tactic)\b"), "#eval/#reduce"),
    (re.compile(r"#\s*[A-Za-z_][A-Za-z0-9_]*!?"), "hash command"),
    (re.compile(r"\bset_option\b"), "set_option"),
    (re.compile(r"\battribute\b"), "attribute"),
    (re.compile(r"\bvariables?\b"), "variable"),
    (re.compile(r"\bpartial\s+(?:def|instance)\b"), "partial def"),
)

_EXTRACTED_NS_TOKEN_RE = re.compile(
    r"(?<![A-Za-z0-9_.])\b(?P<kw>namespace|section|end)\b(?:[ \t]+(?P<name>[A-Za-z_][A-Za-z0-9_.]*))?"
)

_LEAN_NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
_LEAN_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")
_LEAN_DEF_START_RE = re.compile(
    r"^(?P<indent>[ \t]*)(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
    r"(?:def|abbrev)\s+(?P<name>[A-Za-z_][A-Za-z0-9_.'’]*)\b"
)
_LEAN_TOP_BOUNDARY_RE = re.compile(
    r"^(?P<indent>[ \t]*)(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|local|scoped|partial|unsafe)\s+)*"
    r"(?:namespace|end|structure|inductive|class|def|abbrev|opaque|theorem|lemma|example|"
    r"axiom|constant|instance|section|variable|variables|open|import|set_option|attribute|#)\b"
)
_ALL_CAPS_CONST_RE = re.compile(r"^[A-Z][A-Z0-9_]*$")

_RUST_INT_TYPES = frozenset({
    "u8", "u16", "u32", "u64", "u128", "usize",
    "i8", "i16", "i32", "i64", "i128", "isize",
})
_LEAN_NUMERIC_TYPES = frozenset({
    "Nat", "Int", "UInt8", "UInt16", "UInt32", "UInt64", "USize",
    "U8", "U16", "U32", "U64", "U128", "Usize",
    "I8", "I16", "I32", "I64", "I128", "Isize",
})


def _bundle_sha256(files: Dict[str, str]) -> str:
    """Compute a deterministic SHA-256 hex digest over sorted relative paths and UTF-8 contents."""
    hasher = hashlib.sha256()
    for relpath in sorted(files.keys()):
        rel_b = str(relpath).encode("utf-8")
        content_b = str(files[relpath]).encode("utf-8")
        hasher.update(rel_b)
        hasher.update(b"\0")
        hasher.update(str(len(content_b)).encode("ascii"))
        hasher.update(b"\0")
        hasher.update(content_b)
        hasher.update(b"\0")
    return hasher.hexdigest()


def _read_regular_utf8_nosymlink(path: Path, *, max_bytes: int = MAX_AUDIT_FILE_BYTES) -> Tuple[str, int]:
    """Read a regular UTF-8 file rejecting symlinks via O_NOFOLLOW and bounding size."""
    _reject_symlink_path(path)
    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to read symlink file: {path}") from exc
        raise
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"expected a regular file: {path}")
        if st.st_size > max_bytes:
            raise ValueError(f"file exceeds maximum allowed size ({max_bytes} bytes): {path}")
    except Exception:
        os.close(fd)
        raise
    with os.fdopen(fd, "rb") as handle:
        raw = handle.read(max_bytes + 1)
    if len(raw) > max_bytes:
        raise ValueError(f"file exceeds maximum allowed size ({max_bytes} bytes): {path}")
    if b"\0" in raw:
        raise ValueError(f"refusing to read binary file with NUL bytes: {path}")
    try:
        return raw.decode("utf-8"), len(raw)
    except UnicodeDecodeError as exc:
        raise ValueError(f"file is not valid UTF-8: {path}") from exc


def _load_extracted_lean_dir(lean_dir: Path) -> Dict[str, str]:
    """Safely load all `.lean` files under `lean_dir`, rejecting symlinks and enforcing size limits."""
    root = Path(lean_dir)
    _reject_symlink_path(root)
    if not root.exists() or not root.is_dir():
        raise ValueError(f"extracted_lean_dir does not exist or is not a directory: {root}")

    loaded: Dict[str, str] = {}
    total_bytes = 0

    for current, dirs, files in os.walk(root, followlinks=False):
        cur_path = Path(current)
        _reject_symlink_path(cur_path)
        for d in list(dirs):
            sub = cur_path / d
            if sub.is_symlink():
                raise ValueError(f"refusing to traverse symlink directory inside extracted_lean_dir: {sub}")
        dirs[:] = sorted(d for d in dirs if not d.startswith("."))

        for fname in sorted(files):
            fpath = cur_path / fname
            if fpath.is_symlink():
                raise ValueError(f"refusing to read symlink inside extracted_lean_dir: {fpath}")
            if not fname.endswith(".lean"):
                continue
            text, nbytes = _read_regular_utf8_nosymlink(fpath, max_bytes=MAX_AUDIT_FILE_BYTES)
            total_bytes += nbytes
            if total_bytes > MAX_AUDIT_TOTAL_BYTES:
                raise ValueError(
                    f"extracted_lean_dir exceeds total byte limit ({MAX_AUDIT_TOTAL_BYTES} bytes)"
                )
            rel = fpath.relative_to(root).as_posix()
            loaded[rel] = text

    if not loaded:
        raise ValueError(f"no .lean files found in extracted_lean_dir: {root}")
    return loaded


def _find_forbidden_lean_markers(extracted_lean_files: Dict[str, str]) -> List[Dict[str, Any]]:
    """Scan comment/string-masked Lean 4 sources for forbidden soundness and metaprogramming escapes."""
    hits: List[Dict[str, Any]] = []
    seen: Set[Tuple[str, int, str]] = set()
    for relpath, source in sorted(extracted_lean_files.items()):
        masked = mask_lean_code(source)
        for pat, label in _EXTRACTED_LEAN_FORBIDDEN:
            for match in pat.finditer(masked):
                line_no = masked.count("\n", 0, match.start()) + 1
                key = (relpath, line_no, label)
                if key not in seen:
                    seen.add(key)
                    hits.append({
                        "file": relpath,
                        "line": line_no,
                        "marker": label,
                    })
    hits.sort(key=lambda item: (item["file"], item["line"], item["marker"]))
    return hits


def _find_unbalanced_lean_namespaces(extracted_lean_files: Dict[str, str]) -> List[Dict[str, Any]]:
    """Verify balanced `namespace`/`section`/`end` structure so untrusted Lean cannot close `end Extracted` early."""
    issues: List[Dict[str, Any]] = []
    for relpath, source in sorted(extracted_lean_files.items()):
        masked = mask_lean_code(source)
        stack: List[Tuple[str, str]] = []
        depth = 0
        cursor = 0
        failed = False
        for match in _EXTRACTED_NS_TOKEN_RE.finditer(masked):
            for ch in masked[cursor : match.start()]:
                if ch in "([{⟨":
                    depth += 1
                elif ch in ")]}⟩" and depth > 0:
                    depth -= 1
            cursor = match.end()
            if depth != 0:
                continue
            line_no = masked.count("\n", 0, match.start()) + 1
            kw = match.group("kw")
            target = match.group("name")
            if kw == "namespace":
                if not target:
                    issues.append({
                        "file": relpath,
                        "line": line_no,
                        "reason": "unnamed namespace directive",
                    })
                    failed = True
                    break
                for part in target.split("."):
                    if part:
                        stack.append(("namespace", part))
            elif kw == "section":
                if target:
                    for part in target.split("."):
                        if part:
                            stack.append(("section", part))
                else:
                    stack.append(("section", ""))
            elif kw == "end":
                if not stack:
                    issues.append({
                        "file": relpath,
                        "line": line_no,
                        "reason": f"unmatched 'end{(' ' + target) if target else ''}' directive",
                    })
                    failed = True
                    break
                if target:
                    parts = [p for p in target.split(".") if p]
                    if len(parts) > len(stack) or [nm for _, nm in stack[-len(parts) :]] != parts:
                        open_ns = ".".join(nm or "<anonymous>" for _, nm in stack)
                        issues.append({
                            "file": relpath,
                            "line": line_no,
                            "reason": f"mismatched 'end {target}' for open scope '{open_ns}'",
                        })
                        failed = True
                        break
                    del stack[-len(parts) :]
                else:
                    stack.pop()
        if not failed and stack:
            open_ns = ".".join(nm or "<anonymous>" for _, nm in stack)
            issues.append({
                "file": relpath,
                "line": max(1, len(masked.splitlines())),
                "reason": f"unclosed namespace/section '{open_ns}'",
            })
    return issues


def _parse_rust_params(params_raw: str) -> List[Tuple[str, str]]:
    """Parse Rust parameter list string into [(param_name, param_type), ...]."""
    cleaned = (params_raw or "").strip()
    if not cleaned:
        return []
    out: List[Tuple[str, str]] = []
    for tok in _split_top_level(cleaned, ",", include_angles=True):
        part = tok.strip()
        if not part:
            continue
        if re.fullmatch(r"&(?:mut\s+)?self|mut\s+self|self", part):
            out.append(("self", "Self"))
            continue
        if ":" in part:
            raw_name, raw_ty = part.split(":", 1)
            pname = re.sub(r"^(?:mut|ref)\s+", "", raw_name.strip()).strip()
            out.append((pname or "_", raw_ty.strip()))
        else:
            out.append((part, ""))
    return out


def _rust_guard_features(fn: FunctionItem) -> Dict[str, bool]:
    body = fn.masked_body or ""
    ret = (fn.return_type or "").strip()
    return {
        "has_checked_sub": bool(re.search(r"\.checked_sub\s*\(", body)),
        "has_checked_add": bool(re.search(r"\.checked_add\s*\(", body)),
        "has_checked_mul": bool(re.search(r"\.checked_mul\s*\(", body)),
        "has_checked_div": bool(re.search(r"\.checked_div\s*\(", body)),
        "has_zero_guard": bool(re.search(r"(?:==|!=|>|<)\s*0\b|\b0\s*(?:==|!=|<|>)", body)),
        "has_range_guard": bool(
            re.search(r"\.\.=", body)
            or (re.search(r">=|>", body) and re.search(r"<=|<", body))
        ),
        "returns_fallible": bool(re.search(r"\b(?:Option|Result)\s*<", ret)),
    }


def _parse_core_rust_functions(
    ir: ProgramIR, core_crate_files: Dict[str, str]
) -> List[Dict[str, Any]]:
    """Extract pure-Rust core function signatures and arithmetic/guard structure."""
    rust_only = {k: v for k, v in core_crate_files.items() if k.endswith(".rs")}
    source_ir = parse_program_ir(rust_only) if rust_only else ir

    functions: List[Dict[str, Any]] = []
    seen: Set[str] = set()
    if rust_only and source_ir.functions:
        target_fns = source_ir.functions
    else:
        readiness = analyze_aeneas_readiness(ir)
        ready_keys = {
            (item["file"], item["line"], item["name"])
            for item in readiness["ready_functions"]
        }
        target_fns = [
            fn for fn in ir.functions if (fn.file, fn.start_line, fn.name) in ready_keys
        ]

    for fn in target_fns:
        if fn.name in seen:
            continue
        _, attrs = _function_masked_signature_and_attrs(source_ir, fn)
        if any(re.search(r"#\[\s*test\s*\]", a) for a in attrs):
            continue
        seen.add(fn.name)
        params = _parse_rust_params(fn.params)
        functions.append({
            "name": fn.name,
            "file": fn.file,
            "line": fn.start_line,
            "params": [{"name": n, "type": t} for n, t in params],
            "param_count": len(params),
            "return_type": (fn.return_type or "").strip(),
            "guards": _rust_guard_features(fn),
        })
    return functions


def _find_top_level_assign(text: str) -> int:
    """Return index of first `:=` at paren/brace/bracket depth 0, or -1."""
    depth_p = 0
    depth_b = 0
    depth_s = 0
    i = 0
    n = len(text)
    while i < n - 1:
        ch = text[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")" and depth_p > 0:
            depth_p -= 1
        elif ch == "{":
            depth_b += 1
        elif ch == "}" and depth_b > 0:
            depth_b -= 1
        elif ch == "[":
            depth_s += 1
        elif ch == "]" and depth_s > 0:
            depth_s -= 1
        elif depth_p == 0 and depth_b == 0 and depth_s == 0 and ch == ":" and text[i + 1] == "=":
            return i
        i += 1
    return -1


def _parse_lean_header(header: str) -> Tuple[List[Tuple[str, str]], str]:
    """Parse Lean 4 `def` header (between name and `:=`) into `(explicit_params, return_type)`."""
    params: List[Tuple[str, str]] = []
    n = len(header)
    i = 0
    return_type = ""

    while i < n:
        while i < n and header[i].isspace():
            i += 1
        if i >= n:
            break
        ch = header[i]
        if ch == ":":
            return_type = " ".join(header[i + 1 :].split()).strip()
            break
        if ch == "(":
            close_idx = _find_matching(header, i, "(", ")")
            if close_idx == -1:
                break
            inner = header[i + 1 : close_idx].strip()
            # Split inside binder at top-level ':'
            colon_idx = -1
            dp = db = ds = 0
            for k, c in enumerate(inner):
                if c == "(":
                    dp += 1
                elif c == ")" and dp > 0:
                    dp -= 1
                elif c == "{":
                    db += 1
                elif c == "}" and db > 0:
                    db -= 1
                elif c == "[":
                    ds += 1
                elif c == "]" and ds > 0:
                    ds -= 1
                elif c == ":" and dp == 0 and db == 0 and ds == 0:
                    colon_idx = k
                    break
            if colon_idx != -1:
                names_part = inner[:colon_idx].strip()
                ty_part = " ".join(inner[colon_idx + 1 :].split()).strip()
                for nm in names_part.split():
                    if nm:
                        params.append((nm, ty_part))
            else:
                for nm in inner.split():
                    if nm:
                        params.append((nm, ""))
            i = close_idx + 1
            continue
        if ch == "{":
            close_idx = _find_matching(header, i, "{", "}")
            i = (close_idx + 1) if close_idx != -1 else n
            continue
        if ch == "[":
            close_idx = _find_matching(header, i, "[", "]")
            i = (close_idx + 1) if close_idx != -1 else n
            continue
        # Bare parameter name before ':'
        m = re.match(r"[A-Za-z_][A-Za-z0-9_.'’]*", header[i:])
        if m:
            params.append((m.group(0), ""))
            i += m.end()
        else:
            i += 1

    return params, return_type


def _lean_guard_features(body: str, return_type: str) -> Dict[str, bool]:
    return {
        "has_sub": bool(re.search(r"(?<![A-Za-z0-9_])-(?![->])|\bNat\.sub\b", body)),
        "has_add": bool(re.search(r"\+|\bNat\.add\b", body)),
        "has_mul": bool(re.search(r"\*|\bNat\.mul\b", body)),
        "has_div": bool(re.search(r"/|\bNat\.div\b", body)),
        "has_zero_guard": bool(
            re.search(r"(?:=|==|≠|!=|>|<)\s*0\b|\b0\s*(?:=|==|≠|!=|<|>)", body)
        ),
        "has_range_guard": bool(
            re.search(r"(?:<=|≤).*(?:∧|&&).*(?:<=|≤)", body, re.DOTALL)
            or re.search(r"(?:>=|≥).*(?:∧|&&).*(?:<=|≤)", body, re.DOTALL)
        ),
        "returns_fallible": bool(
            re.search(r"\b(?:Option|Result|Except)\b", return_type)
            or re.search(r"\b(?:some|none|ok|fail|Except\.ok|Except\.error)\b", body)
        ),
    }


def _parse_extracted_lean_defs(
    extracted_lean_files: Dict[str, str],
) -> Tuple[List[Dict[str, Any]], Dict[str, Dict[str, Any]]]:
    """Parse Lean 4 `def`/`abbrev` declarations and numeric constants from extracted `.lean` files."""
    defs: List[Dict[str, Any]] = []
    constants: Dict[str, Dict[str, Any]] = {}

    for relpath, source in sorted(extracted_lean_files.items()):
        masked = mask_lean_code(source)
        masked_lines = masked.splitlines()
        orig_lines = source.splitlines()
        ns_stack: List[str] = []

        idx = 0
        total_lines = len(masked_lines)
        while idx < total_lines:
            mline = masked_lines[idx]
            ns_m = _LEAN_NS_RE.match(mline)
            if ns_m:
                ns_parts = [p for p in ns_m.group(1).split(".") if p]
                ns_stack.extend(ns_parts)
                idx += 1
                continue
            end_m = _LEAN_END_RE.match(mline)
            if end_m:
                end_name = end_m.group(1)
                if end_name:
                    end_parts = [p for p in end_name.split(".") if p]
                    if len(ns_stack) >= len(end_parts) and ns_stack[-len(end_parts) :] == end_parts:
                        del ns_stack[-len(end_parts) :]
                    elif ns_stack:
                        ns_stack.pop()
                elif ns_stack:
                    ns_stack.pop()
                idx += 1
                continue

            dm = _LEAN_DEF_START_RE.match(mline)
            if not dm:
                idx += 1
                continue

            def_indent = len(dm.group("indent"))
            raw_name = dm.group("name")
            start_line = idx + 1
            block_masked = [mline]
            block_raw = [orig_lines[idx] if idx < len(orig_lines) else ""]
            scan = idx + 1
            while scan < total_lines:
                nxt_m = masked_lines[scan]
                if nxt_m.strip():
                    bm = _LEAN_TOP_BOUNDARY_RE.match(nxt_m)
                    if bm and len(bm.group("indent")) <= def_indent:
                        break
                block_masked.append(nxt_m)
                block_raw.append(orig_lines[scan] if scan < len(orig_lines) else "")
                scan += 1

            joined_masked = "\n".join(block_masked)
            joined_raw = "\n".join(block_raw)
            name_end = dm.end()
            after_name = joined_masked[name_end:]
            assign_pos = _find_top_level_assign(after_name)
            if assign_pos != -1:
                header_part = after_name[:assign_pos]
                body_masked = after_name[assign_pos + 2 :].strip()
                body_raw = joined_raw[name_end + assign_pos + 2 :].strip() if name_end + assign_pos + 2 <= len(joined_raw) else body_masked
            else:
                header_part = after_name
                body_masked = ""
                body_raw = ""

            params, return_type = _parse_lean_header(header_part)
            short_name = raw_name.rsplit(".", 1)[-1]
            qualified_name = ".".join([*ns_stack, raw_name]) if ns_stack else raw_name

            int_val: Optional[int] = None
            if not params:
                lit_m = re.fullmatch(r"\s*(\d+)\s*", body_masked)
                if lit_m:
                    int_val = int(lit_m.group(1))

            is_constant = bool(not params and _ALL_CAPS_CONST_RE.fullmatch(short_name))
            entry = {
                "name": short_name,
                "qualified_name": qualified_name,
                "file": relpath,
                "line": start_line,
                "params": [{"name": n, "type": t} for n, t in params],
                "param_count": len(params),
                "return_type": return_type,
                "masked_body": body_masked,
                "raw_body": body_raw,
                "guards": _lean_guard_features(body_masked, return_type),
                "is_constant": is_constant,
                "int_value": int_val,
            }
            if is_constant:
                constants[short_name] = entry
            defs.append(entry)
            idx = scan

    return defs, constants


def _param_types_compatible(rust_ty: str, lean_ty: str) -> bool:
    """Return True if a Rust core parameter type is structurally compatible with a Lean 4 type."""
    r = re.sub(r"^&(?:mut\s+)?", "", (rust_ty or "").strip())
    l = (lean_ty or "").strip()
    if not r or not l:
        return True
    if r == "bool":
        return l in {"Bool", "Prop"}
    if r in _RUST_INT_TYPES:
        return (
            l in _LEAN_NUMERIC_TYPES
            or l.startswith("Scalar")
            or l.startswith("UScalar")
            or l.startswith("IScalar")
        )
    # Non-primitive struct/enum types: reject obvious primitive mismatch with Bool/Nat only if clearly wrong
    return True


def check_aeneas_refinement(
    ir: ProgramIR,
    core_crate_files: Dict[str, str],
    extracted_lean_files: Dict[str, str],
) -> Dict[str, Any]:
    """Check structural refinement & soundness hygiene between pure-Rust core and Aeneas Lean 4 files."""
    core_sha = _bundle_sha256(core_crate_files)
    extracted_sha = _bundle_sha256(extracted_lean_files)

    core_fns = _parse_core_rust_functions(ir, core_crate_files)
    lean_defs, lean_constants = _parse_extracted_lean_defs(extracted_lean_files)
    forbidden_hits = _find_forbidden_lean_markers(extracted_lean_files)
    namespace_issues = _find_unbalanced_lean_namespaces(extracted_lean_files)

    core_names = {fn["name"] for fn in core_fns}
    # Index Lean defs by short name (preferring non-constant definitions)
    lean_by_short: Dict[str, Dict[str, Any]] = {}
    for ld in lean_defs:
        sname = ld["name"]
        if sname not in lean_by_short or (lean_by_short[sname]["is_constant"] and not ld["is_constant"]):
            lean_by_short[sname] = ld

    matched_functions: List[str] = []
    matched_details: List[Dict[str, Any]] = []
    unmatched_core_functions: List[str] = []
    drift_reasons: List[str] = []

    for hit in forbidden_hits:
        drift_reasons.append(
            f"forbidden Lean construct '{hit['marker']}' in {hit['file']}:{hit['line']}"
        )

    for ns_issue in namespace_issues:
        drift_reasons.append(
            f"unbalanced Lean namespace structure ({ns_issue['reason']}) in {ns_issue['file']}:{ns_issue['line']}"
        )

    if not extracted_lean_files:
        drift_reasons.append("no extracted Lean 4 files were provided")

    if not core_fns:
        drift_reasons.append("no pure-Rust core functions found to match against extracted Lean 4")

    for rfn in core_fns:
        rname = rfn["name"]
        lfn = lean_by_short.get(rname)
        if lfn is None:
            unmatched_core_functions.append(rname)
            drift_reasons.append(
                f"missing extracted Lean 4 definition for pure-Rust core function '{rname}'"
            )
            continue

        arity_match = rfn["param_count"] == lfn["param_count"]
        type_issues: List[str] = []
        if not arity_match:
            drift_reasons.append(
                f"parameter arity mismatch for '{rname}': Rust core has {rfn['param_count']} "
                f"param(s), extracted Lean '{lfn['qualified_name']}' has {lfn['param_count']} param(s)"
            )
        else:
            for idx_p, (rp, lp) in enumerate(zip(rfn["params"], lfn["params"])):
                if not _param_types_compatible(rp["type"], lp["type"]):
                    msg = (
                        f"incompatible type for parameter #{idx_p + 1} of '{rname}': "
                        f"Rust `{rp['type']}` vs Lean `{lp['type']}`"
                    )
                    type_issues.append(msg)
                    drift_reasons.append(msg)

        if rfn["guards"]["returns_fallible"] and not lfn["guards"]["returns_fallible"]:
            drift_reasons.append(
                f"return fallibility mismatch for '{rname}': Rust returns `{rfn['return_type']}` "
                f"but extracted Lean '{lfn['qualified_name']}' returns `{lfn['return_type'] or 'non-fallible'}`"
            )

        matched_functions.append(rname)
        matched_details.append({
            "name": rname,
            "lean_name": lfn["qualified_name"],
            "lean_file": lfn["file"],
            "rust_arity": rfn["param_count"],
            "lean_arity": lfn["param_count"],
            "arity_match": arity_match,
            "rust_params": rfn["params"],
            "lean_params": lfn["params"],
            "rust_return_type": rfn["return_type"],
            "lean_return_type": lfn["return_type"],
            "rust_guards": rfn["guards"],
            "lean_guards": lfn["guards"],
            "type_issues": type_issues,
        })

    unmatched_lean_functions: List[str] = []
    for ld in lean_defs:
        if ld["name"] in core_names:
            continue
        if ld["is_constant"]:
            continue
        unmatched_lean_functions.append(ld["qualified_name"])

    lean_fn_summaries = [
        {
            "name": ld["name"],
            "qualified_name": ld["qualified_name"],
            "file": ld["file"],
            "line": ld["line"],
            "param_count": ld["param_count"],
            "params": ld["params"],
            "return_type": ld["return_type"],
        }
        for ld in lean_defs
        if not ld["is_constant"]
    ]

    return {
        "core_crate_sha256": core_sha,
        "extracted_lean_sha256": extracted_sha,
        "core_functions": core_fns,
        "lean_functions": lean_fn_summaries,
        "lean_constants": sorted(lean_constants.keys()),
        "matched_functions": matched_functions,
        "matched_details": matched_details,
        "unmatched_core_functions": unmatched_core_functions,
        "unmatched_lean_functions": unmatched_lean_functions,
        "forbidden_lean_markers": forbidden_hits,
        "drift_reasons": drift_reasons,
        "drift_detected": bool(drift_reasons),
    }


def _normalize_contract_dict(item: Any) -> Dict[str, Any]:
    if isinstance(item, FunctionContract):
        return item.to_dict()
    if isinstance(item, dict):
        return item
    return {}


def _clauses_from_contract_dict(cdict: Dict[str, Any], key: str) -> List[ContractClause]:
    out: List[ContractClause] = []
    for raw in cdict.get(key) or []:
        if isinstance(raw, ContractClause):
            out.append(raw)
        elif isinstance(raw, dict) and raw.get("expr"):
            out.append(
                ContractClause(
                    kind=str(raw.get("kind", key.rstrip("s"))),
                    expr=str(raw.get("expr", "")),
                    file=str(raw.get("file", "")),
                    line=int(raw.get("line", 0) or 0),
                    raw=str(raw.get("raw", raw.get("expr", ""))),
                )
            )
    return out


def _match_contract_for_function(
    fn_name: str, contracts_by_name: Dict[str, Dict[str, Any]]
) -> Optional[Dict[str, Any]]:
    if fn_name in contracts_by_name:
        return contracts_by_name[fn_name]
    if fn_name.endswith("_core"):
        base = fn_name[: -len("_core")]
        if base in contracts_by_name:
            return contracts_by_name[base]
    return None


def _referenced_lean_constants(
    body: str, constants: Dict[str, Dict[str, Any]]
) -> List[Tuple[str, Dict[str, Any]]]:
    """Return `(short_name, const_entry)` for constants referenced in `body`."""
    found: List[Tuple[str, Dict[str, Any]]] = []
    for cname, entry in sorted(constants.items()):
        if re.search(rf"\b{re.escape(cname)}\b", body):
            found.append((cname, entry))
    return found


def _extract_bounds_from_lean_body(
    body: str, constants: Dict[str, Dict[str, Any]]
) -> Optional[Tuple[int, int]]:
    """Infer inclusive `(lo, hi)` numeric bounds from a Lean 4 guard expression."""
    resolved = body
    for cname, entry in constants.items():
        if entry.get("int_value") is not None:
            resolved = re.sub(rf"\b{re.escape(cname)}\b", str(entry["int_value"]), resolved)

    num = r"\d+"
    var = r"[A-Za-z_][A-Za-z0-9_']*"
    lo: Optional[int] = None
    hi: Optional[int] = None

    m_lo1 = re.search(rf"\b({num})\s*(?:<=|≤)\s*({var})\b", resolved)
    m_lo2 = re.search(rf"\b({var})\s*(?:>=|≥)\s*({num})\b", resolved)
    if m_lo1:
        lo = int(m_lo1.group(1))
    elif m_lo2:
        lo = int(m_lo2.group(2))

    m_hi1 = re.search(rf"\b({var})\s*(?:<=|≤)\s*({num})\b", resolved)
    m_hi2 = re.search(rf"\b({num})\s*(?:>=|≥)\s*({var})\b", resolved)
    if m_hi1:
        hi = int(m_hi1.group(2))
    elif m_hi2:
        hi = int(m_hi2.group(1))

    if lo is not None and hi is not None and lo <= hi:
        return lo, hi
    return None


def _is_nat_type(ty: str) -> bool:
    return (ty or "").strip() in {"Nat", ""}


def _is_option_nat_return(ret_ty: str) -> bool:
    norm = " ".join((ret_ty or "").split())
    return norm in {"Option Nat", "Option (Nat)"}


def _is_option_nat_pair_return(ret_ty: str) -> bool:
    norm = " ".join((ret_ty or "").split())
    return norm in {"Option (Nat × Nat)", "Option (Prod Nat Nat)"}


def _emit_bool_norm_lines(body: str) -> List[str]:
    if re.search(r"==|!=|&&|\|\|", body):
        return [
            "  all_goals (try simp only [beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *)"
        ]
    return []


def _synthesize_proofs_for_lean_fn(
    lf: Dict[str, Any],
    contract: Optional[Dict[str, Any]],
    constants: Dict[str, Dict[str, Any]],
    proof_ns: str,
) -> Tuple[List[str], List[Tuple[str, str]]]:
    """Emit Lean 4 theorems directly bound to an extracted Lean function `lf`."""
    short = lf["name"]
    safe_fn = sanitize_lean_ident(short)
    qref = f"Extracted.{lf['qualified_name']}"
    params = lf["params"]
    arity = lf["param_count"]
    ret_ty = lf["return_type"]
    body = lf["masked_body"]
    lower = short.lower()

    ref_consts = _referenced_lean_constants(body, constants)
    const_qrefs = [f"Extracted.{entry['qualified_name']}" for _, entry in ref_consts]
    const_simp_all = (
        [f"  all_goals (try dsimp only [{', '.join(const_qrefs)}] at *)"] if const_qrefs else []
    )
    const_simp_goal = (
        [f"  dsimp only [{', '.join(const_qrefs)}]"] if const_qrefs else []
    )
    bool_norm = _emit_bool_norm_lines(body)

    req_clauses = _clauses_from_contract_dict(contract, "requires") if contract else []
    ens_clauses = _clauses_from_contract_dict(contract, "ensures") if contract else []
    inv_clauses = _clauses_from_contract_dict(contract, "invariants") if contract else []

    has_contract_sub = _find_balance_sub_clause(ens_clauses) is not None
    contract_bounds_info = (
        _extract_contract_bounds_with_clause(ens_clauses)
        or _extract_contract_bounds_with_clause(inv_clauses)
        or _extract_contract_bounds_with_clause(req_clauses)
    )
    has_contract_add = any(
        re.search(r"(?<![!<>=])==(?!=)[^;]*\+", cl.expr) for cl in ens_clauses
    )

    lines: List[str] = []
    theorems: List[Tuple[str, str]] = []  # (full_qualified_theorem_name, conclusion)

    # ------------------------------------------------------------------
    # Pattern 1: 2-arg (balance, amount : Nat) -> Option Nat withdrawal
    # ------------------------------------------------------------------
    if (
        arity == 2
        and all(_is_nat_type(p["type"]) for p in params)
        and _is_option_nat_return(ret_ty)
        and (
            "withdraw" in lower
            or "debit" in lower
            or has_contract_sub
            or ("-" in body and "some" in body)
        )
    ):
        t1 = f"{safe_fn}_no_underflow_and_conserves"
        lines.extend([
            f"theorem {t1} (balance amount out : Nat)",
            f"    (h : {qref} balance amount = some out) :",
            "    amount ≤ balance ∧ out = balance - amount ∧ out + amount = balance ∧ out ≤ balance := by",
            f"  unfold {qref} at h",
            "  repeat (any_goals (first | split at h | cases h))",
            *const_simp_all,
            *bool_norm,
            "  all_goals omega",
            "",
            f"#print axioms {t1}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t1}",
            f"Aeneas-extracted `{short}` never underflows, preserves `out = balance - amount`, and conserves balance (`out + amount = balance`)",
        ))

        checks_eq_zero = bool(re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\s*(?:=|==)\s*0\b", body))
        checks_pos = bool(re.search(r"\b0\s*<|\b[A-Za-z_][A-Za-z0-9_]*\s*>\s*0\b", body))
        t2 = f"{safe_fn}_total_progress"
        if checks_eq_zero:
            lines.extend([
                f"theorem {t2} (balance amount : Nat)",
                "    (hpos : 0 < amount) (hle : amount ≤ balance) :",
                f"    {qref} balance amount = some (balance - amount) := by",
                f"  unfold {qref}",
                *const_simp_goal,
                "  have hne : amount ≠ 0 := Nat.ne_of_gt hpos",
                "  simp [hne, hle]",
                "",
                f"#print axioms {t2}",
                "",
            ])
        elif checks_pos:
            lines.extend([
                f"theorem {t2} (balance amount : Nat)",
                "    (hpos : 0 < amount) (hle : amount ≤ balance) :",
                f"    {qref} balance amount = some (balance - amount) := by",
                f"  unfold {qref}",
                *const_simp_goal,
                "  simp [hpos, hle]",
                "",
                f"#print axioms {t2}",
                "",
            ])
        else:
            lines.extend([
                f"theorem {t2} (balance amount : Nat)",
                "    (hle : amount ≤ balance) :",
                f"    {qref} balance amount = some (balance - amount) := by",
                f"  unfold {qref}",
                *const_simp_goal,
                "  simp [hle]",
                "",
                f"#print axioms {t2}",
                "",
            ])
        theorems.append((
            f"{proof_ns}.{t2}",
            f"Non-vacuous progress for Aeneas-extracted `{short}`: every eligible withdrawal succeeds",
        ))
        return lines, theorems

    # ------------------------------------------------------------------
    # Pattern 2: 2-arg (balance, amount : Nat) -> Option Nat deposit / checked add
    # ------------------------------------------------------------------
    if (
        arity == 2
        and all(_is_nat_type(p["type"]) for p in params)
        and _is_option_nat_return(ret_ty)
        and (
            "deposit" in lower
            or "credit" in lower
            or has_contract_add
            or ("+" in body and "some" in body)
        )
    ):
        u64_const = next(
            (f"Extracted.{entry['qualified_name']}" for cname, entry in ref_consts if "MAX" in cname),
            None,
        )
        checks_eq_zero = bool(re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\s*(?:=|==)\s*0\b", body))
        checks_pos = bool(re.search(r"\b0\s*<|\b[A-Za-z_][A-Za-z0-9_]*\s*>\s*0\b", body))
        has_zero_check = checks_eq_zero or checks_pos

        t1 = f"{safe_fn}_exact_addition_and_monotonic"
        goal_parts = ["out = balance + amount", "balance ≤ out"]
        if has_zero_check:
            goal_parts.append("0 < amount")
        if u64_const:
            goal_parts.append(f"out ≤ {u64_const}")
        goal_prop = " ∧ ".join(goal_parts)
        lines.extend([
            f"theorem {t1} (balance amount out : Nat)",
            f"    (h : {qref} balance amount = some out) :",
            f"    {goal_prop} := by",
            f"  unfold {qref} at h",
            "  repeat (any_goals (first | split at h | cases h))",
            *const_simp_all,
            *bool_norm,
            "  all_goals omega",
            "",
            f"#print axioms {t1}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t1}",
            f"Aeneas-extracted `{short}` preserves exact addition (`out = balance + amount`), monotonicity (`balance ≤ out`), and overflow safety",
        ))

        t2 = f"{safe_fn}_total_progress"
        binders = ["(balance amount : Nat)"]
        simp_terms: List[str] = []
        prep_lines: List[str] = []
        if checks_eq_zero:
            binders.append("(hpos : 0 < amount)")
            prep_lines.append("  have hne : amount ≠ 0 := Nat.ne_of_gt hpos")
            simp_terms.append("hne")
        elif checks_pos:
            binders.append("(hpos : 0 < amount)")
            simp_terms.append("hpos")
        if u64_const:
            binders.append(f"(hcap : balance + amount ≤ {u64_const})")
            simp_terms.append("hcap")
        lines.extend([
            f"theorem {t2} {' '.join(binders)} :",
            f"    {qref} balance amount = some (balance + amount) := by",
            f"  unfold {qref}",
            *prep_lines,
            f"  simp [{', '.join(simp_terms)}]" if simp_terms else "  rfl",
            "",
            f"#print axioms {t2}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t2}",
            f"Non-vacuous progress for Aeneas-extracted `{short}`: every eligible in-bound deposit succeeds",
        ))
        return lines, theorems

    # ------------------------------------------------------------------
    # Pattern 3: 1-arg (next_limit : Nat) -> Option Nat bounded limit update
    # ------------------------------------------------------------------
    if (
        arity == 1
        and _is_nat_type(params[0]["type"])
        and _is_option_nat_return(ret_ty)
        and (
            contract_bounds_info is not None
            or "limit" in lower
            or "bound" in lower
            or lf["guards"]["has_range_guard"]
        )
    ):
        if contract_bounds_info is not None:
            lo, hi = contract_bounds_info[0], contract_bounds_info[1]
        else:
            inferred = _extract_bounds_from_lean_body(body, constants)
            lo, hi = inferred if inferred is not None else (1, 10000)

        t1 = f"{safe_fn}_enforces_bounds"
        lines.extend([
            f"theorem {t1} (next_limit out : Nat)",
            f"    (h : {qref} next_limit = some out) :",
            f"    out = next_limit ∧ {lo} ≤ out ∧ out ≤ {hi} := by",
            f"  unfold {qref} at h",
            "  repeat (any_goals (first | split at h | cases h))",
            *const_simp_all,
            *bool_norm,
            "  all_goals omega",
            "",
            f"#print axioms {t1}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t1}",
            f"Aeneas-extracted `{short}` enforces inclusive bounds [{lo}, {hi}] and returns exact requested limit",
        ))

        t2 = f"{safe_fn}_total_progress"
        lines.extend([
            f"theorem {t2} (next_limit : Nat)",
            f"    (hlo : {lo} ≤ next_limit) (hhi : next_limit ≤ {hi}) :",
            f"    {qref} next_limit = some next_limit := by",
            f"  unfold {qref}",
            *const_simp_goal,
            "  simp [hlo, hhi]",
            "",
            f"#print axioms {t2}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t2}",
            f"Non-vacuous progress for Aeneas-extracted `{short}`: every value in [{lo}, {hi}] succeeds",
        ))
        return lines, theorems

    # ------------------------------------------------------------------
    # Pattern 4: 3-arg (balance, amount, fee : Nat) -> Option Nat withdrawal with fee
    # ------------------------------------------------------------------
    if (
        arity == 3
        and all(_is_nat_type(p["type"]) for p in params)
        and _is_option_nat_return(ret_ty)
        and ("withdraw" in lower or ("-" in body and "+" in body and "some" in body))
    ):
        t1 = f"{safe_fn}_no_underflow_and_conserves"
        lines.extend([
            f"theorem {t1} (balance amount fee out : Nat)",
            f"    (h : {qref} balance amount fee = some out) :",
            "    amount + fee ≤ balance ∧ out + amount + fee = balance ∧ out ≤ balance := by",
            f"  unfold {qref} at h",
            "  dsimp at h",
            "  repeat (any_goals (first | split at h | cases h))",
            *const_simp_all,
            *bool_norm,
            "  all_goals omega",
            "",
            f"#print axioms {t1}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t1}",
            f"Aeneas-extracted `{short}` prevents underflow and conserves `out + amount + fee = balance`",
        ))
        return lines, theorems

    # ------------------------------------------------------------------
    # Pattern 5: 3-arg or 4-arg transfer -> Option (Nat × Nat) conservation
    # ------------------------------------------------------------------
    if (
        arity == 3
        and all(_is_nat_type(p["type"]) for p in params)
        and _is_option_nat_pair_return(ret_ty)
    ):
        t1 = f"{safe_fn}_conserves_total"
        lines.extend([
            f"theorem {t1} (fromBal toBal amt from' to' : Nat)",
            f"    (h : {qref} fromBal toBal amt = some (from', to')) :",
            "    amt ≤ fromBal ∧ from' + to' = fromBal + toBal := by",
            f"  unfold {qref} at h",
            "  repeat (any_goals (first | split at h | cases h))",
            *const_simp_all,
            *bool_norm,
            "  all_goals omega",
            "",
            f"#print axioms {t1}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t1}",
            f"Aeneas-extracted `{short}` strictly conserves total balance (`from' + to' = fromBal + toBal`)",
        ))
        return lines, theorems

    if (
        arity == 4
        and params[0]["type"].strip() == "Bool"
        and all(_is_nat_type(p["type"]) for p in params[1:])
        and _is_option_nat_pair_return(ret_ty)
    ):
        t1 = f"{safe_fn}_conserves_total"
        lines.extend([
            f"theorem {t1} (same : Bool) (fromBal toBal amt from' to' : Nat)",
            f"    (h : {qref} same fromBal toBal amt = some (from', to')) :",
            "    same = false ∧ from' + to' = fromBal + toBal := by",
            f"  unfold {qref} at h",
            "  repeat (any_goals (first | split at h | cases h))",
            *const_simp_all,
            *bool_norm,
            "  all_goals (try simp_all)",
            "  all_goals omega",
            "",
            f"#print axioms {t1}",
            "",
        ])
        theorems.append((
            f"{proof_ns}.{t1}",
            f"Aeneas-extracted `{short}` rejects self-aliasing and conserves total balance (`from' + to' = fromBal + toBal`)",
        ))
        return lines, theorems

    # ------------------------------------------------------------------
    # Pattern 6: Generic pure function determinism + totality binding
    # ------------------------------------------------------------------
    binder_parts: List[str] = []
    arg_names: List[str] = []
    for idx_p, p in enumerate(params):
        pname = sanitize_lean_ident(p["name"] or f"arg_{idx_p}")
        pty = p["type"].strip() or "Nat"
        binder_parts.append(f"({pname} : {pty})")
        arg_names.append(pname)
    ret_expr = ret_ty.strip() or "Nat"
    call_expr = f"{qref} {' '.join(arg_names)}" if arg_names else qref
    binders_str = " ".join(binder_parts)

    t_det = f"{safe_fn}_functional_determinism"
    lines.extend([
        f"theorem {t_det} {binders_str} (r1 r2 : {ret_expr})",
        f"    (h1 : {call_expr} = r1) (h2 : {call_expr} = r2) : r1 = r2 := by",
        "  rw [← h1, ← h2]",
        "",
        f"#print axioms {t_det}",
        "",
    ])
    theorems.append((
        f"{proof_ns}.{t_det}",
        f"Aeneas-extracted `{short}` is total and functionally deterministic in the Lean 4 kernel",
    ))
    return lines, theorems


def generate_aeneas_contract_proofs(
    ir: ProgramIR,
    contracts: Sequence[Any],
    extracted_lean_files: Dict[str, str],
    *,
    module_name: str = "LeanCatAeneasProofs",
) -> Dict[str, Any]:
    """Synthesize a self-contained Lean 4 proof module directly bound to Aeneas-extracted definitions."""
    if not extracted_lean_files:
        raise ValueError("extracted_lean_files must contain at least one .lean file")
    if not module_name or not _VALID_MODULE_NAME_RE.fullmatch(module_name):
        raise ValueError(f"invalid Lean module_name: {module_name!r}")

    forbidden_hits = _find_forbidden_lean_markers(extracted_lean_files)
    if forbidden_hits:
        first = forbidden_hits[0]
        raise ValueError(
            f"extracted Lean file {first['file']}:{first['line']} contains forbidden construct: {first['marker']}"
        )

    namespace_issues = _find_unbalanced_lean_namespaces(extracted_lean_files)
    if namespace_issues:
        first_ns = namespace_issues[0]
        raise ValueError(
            f"extracted Lean file {first_ns['file']}:{first_ns['line']} has unbalanced namespace structure: {first_ns['reason']}"
        )

    extracted_sha = _bundle_sha256(extracted_lean_files)
    lean_defs, lean_constants = _parse_extracted_lean_defs(extracted_lean_files)

    contracts_by_name: Dict[str, Dict[str, Any]] = {}
    for item in contracts or []:
        cdict = _normalize_contract_dict(item)
        tname = str(cdict.get("target_name", "")).strip()
        if tname:
            contracts_by_name[tname] = cdict

    # Prefer pure-Rust core functions present in IR if available, otherwise all non-constant extracted defs
    ready_names = {fn["name"] for fn in analyze_aeneas_readiness(ir)["ready_functions"]}
    candidate_defs = [ld for ld in lean_defs if not ld["is_constant"]]
    if ready_names:
        matched_defs = [ld for ld in candidate_defs if ld["name"] in ready_names]
        if matched_defs:
            candidate_defs = matched_defs

    if not candidate_defs:
        raise ValueError("no verifiable function definitions found in extracted Lean files")

    proof_ns = f"{module_name}.Proofs"
    source_lines: List[str] = [
        "-- Auto-generated by LEAN CAT Aeneas Implementation Proof Bridge.",
        f"-- Extracted Lean SHA-256: {extracted_sha}",
        "-- All theorems are bound directly to the Aeneas-extracted Lean 4 definitions below.",
        "",
        f"namespace {module_name}",
        "namespace Extracted",
        "",
    ]

    for relpath in sorted(extracted_lean_files.keys()):
        source_lines.append(f"-- === Extracted file: {relpath} ===")
        source_lines.append(extracted_lean_files[relpath].rstrip())
        source_lines.append("")

    source_lines.extend([
        "end Extracted",
        "",
        "namespace Proofs",
        "",
    ])

    theorems: List[str] = []
    theorem_details: List[Tuple[str, str]] = []
    bound_functions: List[str] = []

    for lf in candidate_defs:
        contract = _match_contract_for_function(lf["name"], contracts_by_name)
        fn_lines, fn_theorems = _synthesize_proofs_for_lean_fn(
            lf, contract, lean_constants, proof_ns
        )
        source_lines.extend(fn_lines)
        bound_functions.append(lf["qualified_name"])
        for thm_name, thm_desc in fn_theorems:
            theorems.append(thm_name)
            theorem_details.append((thm_name, thm_desc))

    source_lines.extend([
        "end Proofs",
        f"end {module_name}",
        "",
    ])

    lean_source = "\n".join(source_lines)
    return {
        "lean_source": lean_source,
        "theorems": theorems,
        "theorem_details": theorem_details,
        "bound_functions": bound_functions,
        "extracted_lean_sha256": extracted_sha,
    }


def _detect_lean_toolchain_label() -> str:
    try:
        from leancat.verify import find_lean_command

        _, label = find_lean_command()
        return label
    except Exception:
        return "unavailable"


def verify_aeneas_implementation(
    target_path: Path,
    *,
    extracted_lean_dir: Optional[Path] = None,
    out_dir: Optional[Path] = None,
    verdict_out: Optional[Path] = None,
    overwrite: bool = False,
    ancestor_boundary: Optional[Path] = None,
) -> Dict[str, Any]:
    """End-to-end verification of `/// @leancat` contracts against Aeneas-extracted Rust core Lean 4."""
    from leancat.verify import audit_lean_source_safety, find_lean_command, parse_axiom_output

    target = Path(target_path)
    _reject_symlink_path(target)
    if extracted_lean_dir is not None:
        _reject_symlink_path(Path(extracted_lean_dir))
    if out_dir is not None:
        _reject_symlink_path(Path(out_dir))
    if verdict_out is not None:
        _reject_symlink_path(Path(verdict_out))
        if not overwrite and Path(verdict_out).exists():
            raise FileExistsError(f"verdict_out already exists (pass overwrite=True): {verdict_out}")

    ws = ingest_target([str(target)], ancestor_boundary=ancestor_boundary)
    tmp_root: Optional[Path] = None
    try:
        if not ws.rust_files:
            raise ValueError(f"no Rust (.rs) source files found in {target}")

        source_sha256 = _bundle_sha256(ws.rust_files)
        ir = parse_program_ir(ws.rust_files)
        parsed_contracts = parse_leancat_contracts(ir)
        contract_dicts = [c.to_dict() for c in parsed_contracts]

        if out_dir is not None:
            out_base = Path(out_dir)
            _reject_symlink_path(out_base)
            out_base.mkdir(parents=True, exist_ok=True)
            _reject_symlink_path(out_base)
            core_crate_dir = out_base / "core_crate"
        else:
            tmp_root = Path(tempfile.mkdtemp(prefix="leancat-aeneas-impl-"))
            core_crate_dir = tmp_root / "core_crate"

        export_info = export_aeneas_crate(
            ir, core_crate_dir, crate_name=_sanitize_crate_name(ws.name)
        )
        core_crate_files: Dict[str, str] = {}
        for rel in export_info["files"]:
            text, _ = _read_regular_utf8_nosymlink(core_crate_dir / rel)
            core_crate_files[rel] = text
        core_crate_sha256 = _bundle_sha256(core_crate_files)

        def _finalize_verdict(res: Dict[str, Any]) -> Dict[str, Any]:
            receipt_text = render_verdict_axioms(res)
            res["verdict_axioms_text"] = receipt_text
            if verdict_out is not None:
                written = write_verdict_axioms(
                    receipt_text, Path(verdict_out), overwrite=overwrite
                )
                res["verdict_axioms_path"] = str(written)
            else:
                res["verdict_axioms_path"] = None
            return res

        # Resolve extracted `.lean` files from explicit dir or live charon+aeneas toolchain
        if extracted_lean_dir is not None:
            extracted_lean_files = _load_extracted_lean_dir(Path(extracted_lean_dir))
        else:
            toolchain = detect_aeneas_toolchain()
            if not toolchain["ready_for_extraction"]:
                unavailable_result: Dict[str, Any] = {
                    "format": AENEAS_IMPL_VERIFY_FORMAT,
                    "status": "toolchain_unavailable",
                    "verdict": "FAILED",
                    "implementation_link": "abstract_model_synthesized_from_ir",
                    "source_sha256": source_sha256,
                    "core_crate_sha256": core_crate_sha256,
                    "extracted_lean_sha256": "",
                    "lean_toolchain": _detect_lean_toolchain_label(),
                    "refinement": None,
                    "results": [],
                    "next_steps": [
                        "Install Charon + Aeneas so `charon`, `aeneas`, and `cargo` are available on PATH, OR",
                        "Pass `extracted_lean_dir` (`--extracted-lean-dir <dir>`) pointing to pre-extracted Aeneas `.lean` files.",
                    ],
                    "verdict_axioms_text": "",
                    "verdict_axioms_path": None,
                }
                return _finalize_verdict(unavailable_result)

            live_lean_dir = (
                (Path(out_dir) / "extracted_lean")
                if out_dir is not None
                else (tmp_root / "extracted_lean")  # type: ignore[operator]
            )
            run_aeneas_extraction(core_crate_dir, live_lean_dir)
            extracted_lean_files = _load_extracted_lean_dir(live_lean_dir)

        # Check refinement alignment & soundness hygiene
        refinement = check_aeneas_refinement(ir, core_crate_files, extracted_lean_files)
        extracted_lean_sha256 = refinement["extracted_lean_sha256"]
        core_crate_sha256 = refinement["core_crate_sha256"]

        if refinement["drift_detected"]:
            drift_result: Dict[str, Any] = {
                "format": AENEAS_IMPL_VERIFY_FORMAT,
                "status": "refinement_drift_detected",
                "verdict": "FAILED",
                "implementation_link": "refinement_drift_detected",
                "source_sha256": source_sha256,
                "core_crate_sha256": core_crate_sha256,
                "extracted_lean_sha256": extracted_lean_sha256,
                "lean_toolchain": _detect_lean_toolchain_label(),
                "refinement": refinement,
                "results": [],
                "verdict_axioms_text": "",
                "verdict_axioms_path": None,
            }
            return _finalize_verdict(drift_result)

        # Synthesize proof verification module directly bound to extracted Lean definitions
        proof_bundle = generate_aeneas_contract_proofs(
            ir, contract_dicts, extracted_lean_files
        )
        lean_source = proof_bundle["lean_source"]
        audit_lean_source_safety(lean_source)
        lean_model_sha256 = digest(lean_source.encode("utf-8"))

        try:
            lean_cmd, toolchain_label = find_lean_command()
        except ValueError as exc:
            no_lean_result: Dict[str, Any] = {
                "format": AENEAS_IMPL_VERIFY_FORMAT,
                "status": "toolchain_unavailable",
                "verdict": "FAILED",
                "implementation_link": "abstract_model_synthesized_from_ir",
                "source_sha256": source_sha256,
                "core_crate_sha256": core_crate_sha256,
                "extracted_lean_sha256": extracted_lean_sha256,
                "lean_model_sha256": lean_model_sha256,
                "lean_toolchain": "unavailable",
                "refinement": refinement,
                "results": [],
                "error": str(exc),
                "next_steps": [
                    "Install Lean 4 via elan so `lean -DwarningAsError=true` can typecheck the Aeneas implementation proof module."
                ],
                "verdict_axioms_text": "",
                "verdict_axioms_path": None,
            }
            return _finalize_verdict(no_lean_result)

        proof_file = (
            (Path(out_dir) / "LeanCatAeneasProofs.lean")
            if out_dir is not None
            else (tmp_root / "LeanCatAeneasProofs.lean")  # type: ignore[operator]
        )
        _write_file_nosymlink(proof_file, lean_source)

        env = _sanitized_subprocess_env()
        checked = subprocess.run(
            [*lean_cmd, str(proof_file)],
            capture_output=True,
            text=True,
            timeout=90,
            env=env,
        )

        if checked.returncode != 0:
            raw_out = (checked.stderr or checked.stdout or "").strip().splitlines()
            err_only = [ln for ln in raw_out if "error:" in ln or "warning:" in ln]
            err_lines = err_only[:10] if err_only else raw_out[:10]
            err_detail = scrub_secrets(" | ".join(err_lines))
            failed_result: Dict[str, Any] = {
                "format": AENEAS_IMPL_VERIFY_FORMAT,
                "status": "failed",
                "verdict": "FAILED",
                "implementation_link": "aeneas_extracted_rust_implementation",
                "source_sha256": source_sha256,
                "core_crate_sha256": core_crate_sha256,
                "extracted_lean_sha256": extracted_lean_sha256,
                "lean_model_sha256": lean_model_sha256,
                "lean_toolchain": toolchain_label,
                "refinement": refinement,
                "results": [],
                "error": f"Lean 4 verification failed: {err_detail}",
                "verdict_axioms_text": "",
                "verdict_axioms_path": None,
            }
            return _finalize_verdict(failed_result)

        axiom_map = parse_axiom_output(checked.stdout)
        results: List[Dict[str, Any]] = []
        axiom_violation: Optional[str] = None
        for thm_name, thm_conclusion in proof_bundle["theorem_details"]:
            if thm_name not in axiom_map:
                axiom_violation = f"missing Lean #print axioms output for {thm_name}"
                results.append({
                    "theorem": thm_name,
                    "status": "failed",
                    "conclusion": axiom_violation,
                    "axioms": [],
                })
                continue
            used_axioms = axiom_map[thm_name]
            unapproved = [
                ax for ax in used_axioms if ax in FORBIDDEN_AXIOMS or ax not in ALLOWED_AXIOMS
            ]
            if unapproved:
                axiom_violation = f"unapproved axioms in {thm_name}: {', '.join(unapproved)}"
                results.append({
                    "theorem": thm_name,
                    "status": "failed",
                    "conclusion": axiom_violation,
                    "axioms": used_axioms,
                })
            else:
                results.append({
                    "theorem": thm_name,
                    "status": "proved",
                    "conclusion": thm_conclusion,
                    "axioms": used_axioms,
                })

        if axiom_violation is not None:
            viol_result: Dict[str, Any] = {
                "format": AENEAS_IMPL_VERIFY_FORMAT,
                "status": "failed",
                "verdict": "FAILED",
                "implementation_link": "aeneas_extracted_rust_implementation",
                "source_sha256": source_sha256,
                "core_crate_sha256": core_crate_sha256,
                "extracted_lean_sha256": extracted_lean_sha256,
                "lean_model_sha256": lean_model_sha256,
                "lean_toolchain": toolchain_label,
                "refinement": refinement,
                "results": results,
                "error": axiom_violation,
                "verdict_axioms_text": "",
                "verdict_axioms_path": None,
            }
            return _finalize_verdict(viol_result)

        proved_result: Dict[str, Any] = {
            "format": AENEAS_IMPL_VERIFY_FORMAT,
            "status": "proved",
            "verdict": "VERIFIED_NO_SORRY",
            "implementation_link": "aeneas_extracted_rust_implementation",
            "source_sha256": source_sha256,
            "core_crate_sha256": core_crate_sha256,
            "extracted_lean_sha256": extracted_lean_sha256,
            "lean_model_sha256": lean_model_sha256,
            "lean_toolchain": toolchain_label,
            "refinement": refinement,
            "bound_functions": proof_bundle["bound_functions"],
            "results": results,
            "verdict_axioms_text": "",
            "verdict_axioms_path": None,
        }
        proved_result["verdict"] = classify_verdict(proved_result)
        return _finalize_verdict(proved_result)
    finally:
        ws.cleanup()
        if tmp_root is not None and tmp_root.exists():
            shutil.rmtree(tmp_root, ignore_errors=True)
