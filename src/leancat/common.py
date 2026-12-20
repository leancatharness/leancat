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
from typing import Any, Optional

ROOT = Path(__file__).resolve().parent.parent.parent
MAX_REVIEW_BYTES = 32_768
MAX_REVIEW_TOTAL_BYTES = 98_304
MAX_AUDIT_FILE_BYTES = 524_288
MAX_AUDIT_TOTAL_BYTES = 8_388_608
MAX_JSON_BYTES = 4_194_304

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
    with file.open("rb") as handle:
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
        if out.is_symlink():
            raise ValueError(f"refusing to write JSON through symlink: {out}")
        out.parent.mkdir(parents=True, exist_ok=True)
        text = json.dumps(value, indent=2, ensure_ascii=False) + "\n"
        flags = os.O_WRONLY | os.O_CREAT | (0 if overwrite else os.O_EXCL)
        if hasattr(os, "O_NOFOLLOW"):
            flags |= os.O_NOFOLLOW
        if hasattr(os, "O_NONBLOCK"):
            flags |= os.O_NONBLOCK
        try:
            fd = os.open(out, flags, 0o644)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise ValueError(f"refusing to write JSON through symlink: {out}") from exc
            raise
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                raise ValueError(f"refusing to write JSON to non-regular file: {out}")
            if overwrite:
                os.ftruncate(fd, 0)
        except Exception:
            os.close(fd)
            raise
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)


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
