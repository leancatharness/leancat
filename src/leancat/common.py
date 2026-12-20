"""Shared hashing, JSON I/O, and safe path primitives for LEAN CAT."""
from __future__ import annotations

import errno
import hashlib
import json
import os
import re
import stat
import sys
from pathlib import Path, PurePosixPath
from typing import Any, Dict, Optional

ROOT = Path(__file__).resolve().parent.parent.parent
MAX_REVIEW_BYTES = 32_768
MAX_REVIEW_TOTAL_BYTES = 98_304
MAX_AUDIT_FILE_BYTES = 524_288
MAX_AUDIT_TOTAL_BYTES = 8_388_608
MAX_JSON_BYTES = 4_194_304
MAX_INT_DIGITS = 39

_LEAN_ENV_ALLOWLIST = (
    "HOME",
    "PATH",
    "TMPDIR",
    "LANG",
    "LC_ALL",
    "ELAN_HOME",
    "USER",
    "LOGNAME",
    "SYSTEMROOT",
    "COMSPEC",
)


def sanitized_lean_env() -> Dict[str, str]:
    """Return a minimal subprocess environment for Lean/Elan excluding all API keys and CI tokens."""
    env: Dict[str, str] = {}
    for key in _LEAN_ENV_ALLOWLIST:
        val = os.environ.get(key)
        if val is not None:
            env[key] = val
    return env


def safe_parse_int(raw: Any, *, max_digits: int = MAX_INT_DIGITS) -> Optional[int]:
    """Parse an integer literal safely without risking Python 3.11+ huge-int conversion DoS."""
    if isinstance(raw, bool):
        return None
    if isinstance(raw, int):
        return raw
    if not isinstance(raw, str):
        return None
    s = raw.strip().replace("_", "")
    if not s:
        return None
    sign = ""
    if s[0] in ("+", "-"):
        sign, s = s[0], s[1:]
    if not s:
        return None
    base = 10
    if s.startswith(("0x", "0X")):
        base = 16
        s = s[2:]
    elif s.startswith(("0b", "0B")):
        base = 2
        s = s[2:]
    elif s.startswith(("0o", "0O")):
        base = 8
        s = s[2:]
    if not s:
        return None
    # Bound digit length before calling int() (hex/oct/bin scaled conservatively)
    limit = max_digits if base == 10 else max_digits * 4
    if len(s) > limit:
        return None
    try:
        return int(sign + s, base)
    except ValueError:
        return None


def reject_symlink_ancestors(target: Path, *, check_leaf: bool = True) -> None:
    """Reject symlinks at target or any non-system ancestor directory."""
    raw = target.expanduser()
    if check_leaf and raw.is_symlink():
        raise ValueError(f"refusing to access symlink: {target}")
    # Expand relative paths against cwd without resolving target symlinks
    abs_path = raw if raw.is_absolute() else Path(os.path.abspath(str(raw)))
    # On macOS, /tmp, /var, and /etc are OS-level symlinks into /private/*; skip only those OS roots.
    parts = abs_path.parts
    start_idx = 1
    if (
        sys.platform == "darwin"
        and len(parts) >= 2
        and parts[0] == "/"
        and parts[1] in ("tmp", "var", "etc")
        and Path("/", parts[1]).is_symlink()
    ):
        start_idx = 2
    limit = len(parts) if check_leaf else max(len(parts) - 1, start_idx)
    cur = Path(*parts[:start_idx])
    for part in parts[start_idx:limit]:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"refusing to traverse symlink path: {cur}")


def write_text_nosymlink(
    out: Path,
    content: str,
    *,
    overwrite: bool = True,
    mode: int = 0o644,
) -> None:
    """Write UTF-8 text to a regular file, rejecting ancestor/leaf symlinks and non-regular files."""
    reject_symlink_ancestors(out, check_leaf=True)
    out.parent.mkdir(parents=True, exist_ok=True)
    reject_symlink_ancestors(out, check_leaf=True)
    flags = os.O_WRONLY | os.O_CREAT | (0 if overwrite else os.O_EXCL)
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(out, flags, mode)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to write through symlink: {out}") from exc
        raise
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"refusing to write to non-regular file: {out}")
        if overwrite:
            os.ftruncate(fd, 0)
    except Exception:
        os.close(fd)
        raise
    with os.fdopen(fd, "w", encoding="utf-8") as handle:
        handle.write(content)

SKIP_DIRS = frozenset({
    ".git",
    ".lake",
    "target",
    "node_modules",
    ".anchor",
    ".leancat",
    "dist",
    "build",
    "__pycache__",
})

NON_PROGRAM_DIRS = frozenset({
    "tests",
    "test",
    "benches",
    "fuzz",
    "trident-tests",
    "migrations",
    "scripts",
    "cli",
    "clients",
    "ts",
    "js",
})


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def fingerprint(value: Any) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return digest(encoded)


_RELPATH_PART_RE = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9._ -]{0,126}[A-Za-z0-9._-])?")
_BIDI_CONTROL_CHARS = frozenset({
    "\u200e",
    "\u200f",
    "\u202a",
    "\u202b",
    "\u202c",
    "\u202d",
    "\u202e",
    "\u2066",
    "\u2067",
    "\u2068",
    "\u2069",
})


def validate_relpath(name: str) -> PurePosixPath:
    if (
        not isinstance(name, str)
        or not name
        or "\\" in name
        or any(ord(ch) < 0x20 or ord(ch) == 0x7F or ch in _BIDI_CONTROL_CHARS for ch in name)
    ):
        raise ValueError("select ordinary relative source paths inside the review directory")
    path = PurePosixPath(name)
    if (
        str(path) != name
        or path.is_absolute()
        or not path.parts
        or any(
            part in {".", ".."} or not _RELPATH_PART_RE.fullmatch(part)
            for part in path.parts
        )
        or any(part in SKIP_DIRS for part in path.parts)
    ):
        raise ValueError("select ordinary relative source paths inside the review directory")
    return path


def read_regular_file_nosymlink(root: Path, name: str, max_bytes: int = MAX_REVIEW_BYTES) -> bytes:
    path = validate_relpath(name)
    dir_flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
    current = os.open(root, dir_flags)
    try:
        for part in path.parts[:-1]:
            child = os.open(part, dir_flags, dir_fd=current)
            os.close(current)
            current = child
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=current)
        with os.fdopen(fd, "rb") as handle:
            if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
                raise ValueError("expected a regular local input")
            return handle.read(max_bytes + 1)
    except OSError as exc:
        raise ValueError(f"cannot read {name}; inputs must be reachable without symlinks") from exc
    finally:
        os.close(current)


def read_json(file: Path, max_bytes: int = MAX_JSON_BYTES) -> Any:
    reject_symlink_ancestors(file, check_leaf=True)
    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(file, flags)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to read JSON through symlink: {file}") from exc
        raise
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        os.close(fd)
        raise ValueError(f"refusing to read JSON from non-regular file: {file}")
    with os.fdopen(fd, "rb") as handle:
        raw = handle.read(max_bytes + 1)
    if len(raw) > max_bytes:
        raise ValueError("JSON artifact is too large")
    return json.loads(raw)


def write_json(value: Any, out: Optional[Path], overwrite: bool = False) -> None:
    if out is None:
        ensure_ascii = bool(getattr(sys.stdout, "isatty", lambda: False)())
        text = json.dumps(value, indent=2, ensure_ascii=ensure_ascii) + "\n"
        print(text, end="")
    else:
        text = json.dumps(value, indent=2, ensure_ascii=False) + "\n"
        write_text_nosymlink(out, text, overwrite=overwrite, mode=0o644)


def session_home(base: Path | None = None) -> Path:
    """Return a writable session directory outside the package install root."""
    if base is not None:
        return base
    env = os.environ.get("LEANCAT_HOME")
    if env:
        return Path(env).expanduser()
    xdg = os.environ.get("XDG_STATE_HOME")
    if xdg:
        return Path(xdg).expanduser() / "leancat"
    return Path.home() / ".local" / "state" / "leancat"
