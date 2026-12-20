"""Safe ingestion of local files, folders, and GitHub repositories for Solana Rust, Lean 4, Rootbit, and Rattle audits."""
from __future__ import annotations

import fnmatch
import os
import re
import shutil
import stat
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Tuple

from leancat.common import (
    MAX_AUDIT_FILE_BYTES,
    MAX_AUDIT_TOTAL_BYTES,
    NON_PROGRAM_DIRS,
    SKIP_DIRS,
    digest,
    read_regular_file_nosymlink,
    session_home,
    validate_relpath,
)

MAX_WALK_DEPTH = 24
MAX_WALK_FILES = 10_000
MAX_SKIPPED_FILES = 200

_GIT_HARDENED_CONFIG_ARGS: Tuple[str, ...] = (
    "-c",
    "core.symlinks=false",
    "-c",
    "core.hooksPath=/dev/null",
    "-c",
    "core.fsmonitor=false",
    "-c",
    "submodule.recurse=false",
    "-c",
    "protocol.file.allow=never",
    "-c",
    "protocol.ext.allow=never",
    "-c",
    "transfer.fsckObjects=true",
)
_VALID_GIT_REF_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._/-]{0,255}$")

GITHUB_URL_RE = re.compile(
    r"^(?:https://github\.com/|git@github\.com:)"
    r"(?P<owner>[A-Za-z0-9_.-]+)/(?P<repo>[A-Za-z0-9_.-]+?)(?:\.git)?"
    r"(?:/tree/(?P<tree_ref>[A-Za-z0-9._/-]+))?"
    r"(?:@(?P<at_ref>[A-Za-z0-9._/-]+))?/?$"
)

SPEC_CANDIDATES = (
    "SPEC.md",
    "spec.md",
    "SECURITY.md",
    "ARCHITECTURE.md",
    "README.md",
)


class _CargoManifestMap(dict):
    """Dict of discovered Cargo.toml files that also carries optional ancestor workspace manifest metadata."""

    ancestor_workspace_manifest: Optional[str] = None
    ancestor_workspace_path: Optional[str] = None


@dataclass
class AuditWorkspace:
    """Immutable snapshot of ingested Solana Rust, Lean 4, Rootbit, and/or Rattle sources, manifests, and specs."""

    name: str
    root: Path
    source_kind: str  # "local_dir" | "local_files" | "github_repo"
    origin: str
    commit_sha: Optional[str] = None
    rust_files: Dict[str, str] = field(default_factory=dict)
    lean_files: Dict[str, str] = field(default_factory=dict)
    rootbit_files: Dict[str, str] = field(default_factory=dict)
    rootbit_manifests: Dict[str, str] = field(default_factory=dict)
    rattle_files: Dict[str, str] = field(default_factory=dict)
    rattle_manifests: Dict[str, str] = field(default_factory=dict)
    cargo_manifests: Dict[str, str] = field(default_factory=_CargoManifestMap)
    lake_manifests: Dict[str, str] = field(default_factory=dict)
    lean_toolchain: Optional[str] = None
    anchor_toml: Optional[str] = None
    workspace_cargo_toml: Optional[str] = None
    spec_files: Dict[str, str] = field(default_factory=dict)
    file_hashes: Dict[str, str] = field(default_factory=dict)
    skipped_files: List[str] = field(default_factory=list)
    temp_dir: Optional[Path] = None

    @property
    def languages(self) -> List[str]:
        langs: List[str] = []
        if self.rust_files:
            langs.append("rust")
        if self.lean_files:
            langs.append("lean4")
        if self.rootbit_files:
            langs.append("rootbit")
        if self.rattle_files:
            langs.append("rattle")
        return langs

    @property
    def all_files(self) -> Dict[str, str]:
        combined: Dict[str, str] = {}
        combined.update(self.rust_files)
        combined.update(self.lean_files)
        combined.update(self.rootbit_files)
        combined.update(self.rootbit_manifests)
        combined.update(self.rattle_files)
        combined.update(self.rattle_manifests)
        combined.update(self.cargo_manifests)
        combined.update(self.lake_manifests)
        combined.update(self.spec_files)
        if self.anchor_toml is not None and "Anchor.toml" in self.file_hashes:
            combined["Anchor.toml"] = self.anchor_toml
        if self.lean_toolchain is not None and "lean-toolchain" in self.file_hashes:
            combined["lean-toolchain"] = self.lean_toolchain
        return combined

    def cleanup(self) -> None:
        if self.temp_dir and self.temp_dir.exists():
            shutil.rmtree(self.temp_dir, ignore_errors=True)


def _isolated_git_env(*, allow_ssh_agent: bool = False) -> Dict[str, str]:
    """Return a minimal, config-isolated environment for untrusted git operations."""
    keep: Tuple[str, ...] = ("HOME", "PATH", "TMPDIR", "USER", "LANG", "HTTPS_PROXY", "HTTP_PROXY")
    if allow_ssh_agent:
        keep = (*keep, "SSH_AUTH_SOCK")
    env = {k: os.environ[k] for k in keep if k in os.environ}
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_LFS_SKIP_SMUDGE"] = "1"
    return env


def _validate_git_ref(ref: str) -> str:
    """Validate a git branch/tag ref against option injection, traversal, and control chars."""
    if not isinstance(ref, str):
        raise ValueError("git ref must be a string")
    if any(ord(ch) < 0x20 or ord(ch) >= 0x7F for ch in ref):
        raise ValueError("invalid git ref: contains control or non-ASCII characters")
    cleaned = ref.strip()
    if (
        not cleaned
        or cleaned.startswith("-")
        or cleaned.startswith("/")
        or cleaned.endswith("/")
        or cleaned.endswith(".")
        or ".." in cleaned
        or "//" in cleaned
        or "@{" in cleaned
        or not _VALID_GIT_REF_RE.fullmatch(cleaned)
    ):
        raise ValueError(f"invalid git ref: {ref!r}")
    return cleaned


def _validate_subpath(subpath: str) -> str:
    """Strictly validate a repository subpath using validate_relpath and rejecting .git."""
    cleaned = subpath.strip("/")
    rel = validate_relpath(cleaned)
    if ".git" in rel.parts:
        raise ValueError(f"invalid repository subpath: {subpath!r}")
    return rel.as_posix()


def parse_github_target(target: str) -> Optional[Tuple[str, str, Optional[str], Optional[str]]]:
    """Parse a GitHub URL into (clone_url, repo_name, ref, subpath)."""
    match = GITHUB_URL_RE.match(target.strip())
    if not match:
        return None
    owner = match.group("owner")
    repo = match.group("repo")
    if (
        owner in {".", ".."}
        or repo in {".", ".."}
        or owner.startswith("-")
        or repo.startswith("-")
    ):
        return None
    tree_ref = match.group("tree_ref")
    at_ref = match.group("at_ref")
    ref = at_ref
    subpath: Optional[str] = None
    if tree_ref and not ref:
        parts = tree_ref.split("/", 1)
        ref = parts[0]
        if len(parts) > 1 and parts[1]:
            subpath = parts[1].strip("/")
    if ref is not None:
        try:
            ref = _validate_git_ref(ref)
        except ValueError:
            return None
    if subpath:
        try:
            subpath = _validate_subpath(subpath)
        except ValueError:
            return None
    clone_url = f"https://github.com/{owner}/{repo}.git"
    return clone_url, f"{owner}/{repo}", ref, subpath


def is_github_url(target: str) -> bool:
    return parse_github_target(target) is not None


def clone_github_repo(
    target: str,
    ref: Optional[str] = None,
    cache_dir: Optional[Path] = None,
) -> Tuple[Path, str, str, Optional[str], Optional[Path]]:
    """Safely shallow-clone a GitHub repository with symlinks, submodules, and hooks disabled."""
    parsed = parse_github_target(target)
    if parsed is None:
        raise ValueError(f"unsupported GitHub URL: {target}")
    clone_url, repo_name, url_ref, subpath = parsed
    raw_ref = ref if ref is not None else url_ref
    chosen_ref = _validate_git_ref(raw_ref) if raw_ref else None
    validated_subpath = _validate_subpath(subpath) if subpath else None

    parent = cache_dir or (session_home() / "clones")
    parent.mkdir(parents=True, exist_ok=True)
    tmp_root = Path(tempfile.mkdtemp(prefix="leancat-repo-", dir=parent))
    dest = tmp_root / "repo"

    cmd = [
        "git",
        *_GIT_HARDENED_CONFIG_ARGS,
        "clone",
        "--depth",
        "1",
        "--no-tags",
        "--no-recurse-submodules",
    ]
    if chosen_ref:
        cmd.extend(["--branch", chosen_ref])
    cmd.extend(["--", clone_url, str(dest)])

    env = _isolated_git_env(allow_ssh_agent=not clone_url.startswith("https://"))
    try:
        try:
            result = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=120)
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise ValueError(f"failed to clone {repo_name}: {exc}") from exc
        if result.returncode != 0:
            detail = (result.stderr or result.stdout).strip().splitlines()
            hint = detail[-1] if detail else f"exit {result.returncode}"
            raise ValueError(f"failed to clone {repo_name}: {hint}")

        commit_sha: Optional[str] = None
        try:
            sha_run = subprocess.run(
                ["git", *_GIT_HARDENED_CONFIG_ARGS, "-C", str(dest), "rev-parse", "HEAD"],
                env=env,
                capture_output=True,
                text=True,
                timeout=15,
            )
            if sha_run.returncode == 0:
                commit_sha = sha_run.stdout.strip()
        except (subprocess.TimeoutExpired, OSError):
            commit_sha = None

        dest_resolved = dest.resolve(strict=True)
        scan_root = dest_resolved
        if validated_subpath:
            rel = validate_relpath(validated_subpath)
            walk_cursor = dest_resolved
            for part in rel.parts:
                walk_cursor = walk_cursor / part
                if walk_cursor.is_symlink():
                    raise ValueError(f"subpath {validated_subpath!r} contains a symlink in {repo_name}")
            try:
                candidate = (dest_resolved / rel.as_posix()).resolve(strict=True)
            except OSError as exc:
                raise ValueError(f"subpath {validated_subpath!r} not found in {repo_name}") from exc
            if not candidate.is_relative_to(dest_resolved) or not candidate.is_dir():
                raise ValueError(f"subpath {validated_subpath!r} not found in {repo_name}")
            scan_root = candidate

        return scan_root, repo_name, clone_url, commit_sha, tmp_root
    except Exception:
        shutil.rmtree(tmp_root, ignore_errors=True)
        raise


def _iter_safe_relpaths(
    root: Path,
    *,
    max_depth: int = MAX_WALK_DEPTH,
    max_files: int = MAX_WALK_FILES,
    skip_dirs: FrozenSet[str] = SKIP_DIRS,
) -> Iterable[str]:
    """Walk a directory without following symlinks, skipping VCS/build artifacts with bounded depth/files."""
    root = root.resolve(strict=True)
    visited_files = 0
    for current, dirs, files in os.walk(root, followlinks=False):
        rel_dir = Path(current).relative_to(root)
        depth = 0 if rel_dir == Path(".") else len(rel_dir.parts)
        if depth >= max_depth:
            dirs[:] = []
        else:
            dirs[:] = sorted(
                d
                for d in dirs
                if d not in skip_dirs
                and not d.startswith(".")
                and not (Path(current) / d).is_symlink()
            )
        for fname in sorted(files):
            if visited_files >= max_files:
                return
            visited_files += 1
            if fname.startswith("."):
                continue
            full = Path(current) / fname
            if full.is_symlink():
                continue
            rel = (rel_dir / fname).as_posix() if rel_dir != Path(".") else fname
            yield rel


def _is_test_only_rust_path(relpath: str) -> bool:
    posix = PurePosixPath(relpath)
    parts = posix.parts
    parent_parts = parts[:-1]
    if any(p in NON_PROGRAM_DIRS for p in parent_parts):
        return True
    fname = posix.name
    if fname == "build.rs":
        return True
    if posix.suffix == ".rs":
        if (
            fname in {"test.rs", "tests.rs"}
            or fname.startswith("test_")
            or fname.endswith("_test.rs")
            or fname.endswith("_tests.rs")
        ):
            return True
    return False


_OFFCHAIN_CLIENT_DEPS = frozenset({
    "solana-client",
    "solana-rpc-client",
    "solana-rpc-client-api",
    "solana-cli-config",
    "solana-clap-utils",
    "solana-clap-v3-utils",
    "anchor-client",
    "clap",
})


def _is_offchain_client_cargo(toml_text: str) -> bool:
    """Return True if a Cargo.toml describes an off-chain RPC client / CLI crate rather than an on-chain program."""
    section = ""
    has_cdylib = False
    has_anchor_lang = False
    has_offchain_dep = False
    in_crate_type_list = False
    for raw_line in toml_text.splitlines():
        stripped = raw_line.split("#", 1)[0].strip()
        if not stripped:
            continue
        if stripped.startswith("[") and stripped.endswith("]"):
            section = stripped.strip("[]").strip()
            in_crate_type_list = False
            continue
        if section == "lib":
            if stripped.startswith("crate-type"):
                if "cdylib" in stripped:
                    has_cdylib = True
                if "[" in stripped and "]" not in stripped:
                    in_crate_type_list = True
            elif in_crate_type_list:
                if "cdylib" in stripped:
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
        if section.startswith("dependencies."):
            dep_key = section.split(".", 1)[1].strip().strip("\"'")
            if dep_key in {"anchor-lang", "anchor_lang"}:
                has_anchor_lang = True
            if dep_key in _OFFCHAIN_CLIENT_DEPS:
                has_offchain_dep = True
        elif is_runtime_dep_section and "=" in stripped:
            dep_key = stripped.split("=", 1)[0].strip().strip("\"'")
            if dep_key in {"anchor-lang", "anchor_lang"}:
                has_anchor_lang = True
            if dep_key in _OFFCHAIN_CLIENT_DEPS:
                has_offchain_dep = True
    return has_offchain_dep and not has_cdylib and not has_anchor_lang


def _parse_workspace_members(toml_text: str) -> Tuple[bool, List[str], List[str]]:
    """Extract (is_workspace, members, exclude) from a Cargo.toml using pure stdlib."""
    section = ""
    is_workspace = False
    members: List[str] = []
    exclude: List[str] = []
    collecting: Optional[str] = None
    buf: List[str] = []

    def _flush(target: str, raw: str) -> None:
        items = re.findall(r"""["']([^"']+)["']""", raw)
        if target == "members":
            members.extend(items)
        else:
            exclude.extend(items)

    for raw_line in toml_text.splitlines():
        stripped = raw_line.split("#", 1)[0].strip()
        if not stripped:
            continue
        if stripped.startswith("[") and stripped.endswith("]"):
            if collecting and buf:
                _flush(collecting, " ".join(buf))
                collecting = None
                buf = []
            section = stripped.strip("[]").strip()
            if section == "workspace" or section.startswith("workspace."):
                is_workspace = True
            continue
        if section != "workspace":
            continue
        if collecting is not None:
            buf.append(stripped)
            if "]" in stripped:
                _flush(collecting, " ".join(buf))
                collecting = None
                buf = []
            continue
        for key in ("members", "exclude"):
            if re.match(rf"^{key}\s*=", stripped):
                rhs = stripped.split("=", 1)[1].strip()
                if "]" in rhs:
                    _flush(key, rhs)
                else:
                    collecting = key
                    buf = [rhs]
                break
    if collecting and buf:
        _flush(collecting, " ".join(buf))
    return is_workspace, members, exclude


def _read_regular_file_direct(path: Path, max_bytes: int = MAX_AUDIT_FILE_BYTES) -> Optional[str]:
    """Read a regular local file without following symlinks on the target file."""
    flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(path, flags)
    except OSError:
        return None
    try:
        with os.fdopen(fd, "rb") as handle:
            if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
                return None
            raw = handle.read(max_bytes + 1)
    except OSError:
        return None
    if not raw or len(raw) > max_bytes or b"\0" in raw:
        return None
    return raw.decode("utf-8", errors="replace")


def _find_ancestor_workspace_cargo(
    root: Path,
    *,
    boundary: Optional[Path] = None,
    max_levels: int = 4,
) -> Optional[Tuple[Path, str]]:
    """Find an enclosing Cargo workspace root Cargo.toml when scanning a member sub-crate."""
    resolved_root = root.resolve(strict=True)
    resolved_boundary = boundary.resolve() if boundary is not None else None
    home_dir = Path.home().resolve()
    tmp_dir = Path(tempfile.gettempdir()).resolve()
    cursor = resolved_root
    for _ in range(max_levels):
        parent = cursor.parent
        if parent == cursor:
            break
        if resolved_boundary is not None and not parent.is_relative_to(resolved_boundary):
            break
        if parent in {home_dir, tmp_dir, Path("/")}:
            break
        if parent.is_symlink():
            break
        candidate = parent / "Cargo.toml"
        if candidate.is_file() and not candidate.is_symlink():
            text = _read_regular_file_direct(candidate)
            if text is not None:
                is_ws, members, exclude = _parse_workspace_members(text)
                if is_ws:
                    rel_member = resolved_root.relative_to(parent).as_posix()
                    excluded = any(
                        fnmatch.fnmatch(rel_member, pat.strip("/")) for pat in exclude
                    )
                    if not excluded and (
                        not members
                        or any(
                            fnmatch.fnmatch(rel_member, pat.strip("/")) for pat in members
                        )
                    ):
                        return candidate, text
        # Do not cross above an enclosing git repository root
        if (parent / ".git").exists():
            break
        cursor = parent
    return None


def discover_solana_workspace(
    root: Path,
    *,
    name: Optional[str] = None,
    source_kind: str = "local_dir",
    origin: Optional[str] = None,
    commit_sha: Optional[str] = None,
    spec_paths: Sequence[str] = (),
    source_paths: Sequence[str] = (),
    include_tests: bool = False,
    temp_dir: Optional[Path] = None,
    ancestor_boundary: Optional[Path] = None,
) -> AuditWorkspace:
    """Discover Rust sources, Cargo/Anchor manifests, and optional specs safely."""
    resolved = root.resolve(strict=True)
    ws = AuditWorkspace(
        name=name or resolved.name,
        root=resolved,
        source_kind=source_kind,
        origin=origin or str(resolved),
        commit_sha=commit_sha,
        temp_dir=temp_dir,
    )

    total_bytes = 0
    skipped_overflow = 0

    def record_skip(entry: str) -> None:
        nonlocal skipped_overflow
        if len(ws.skipped_files) < MAX_SKIPPED_FILES:
            ws.skipped_files.append(entry)
        else:
            skipped_overflow += 1

    def finalize_skips() -> None:
        if skipped_overflow > 0:
            ws.skipped_files.append(f"... ({skipped_overflow} more skipped files omitted)")

    def load_one(rel: str) -> Optional[str]:
        nonlocal total_bytes
        try:
            raw = read_regular_file_nosymlink(resolved, rel, max_bytes=MAX_AUDIT_FILE_BYTES)
        except ValueError:
            record_skip(f"{rel} (unreadable or invalid path)")
            return None
        if not raw:
            return None
        if len(raw) > MAX_AUDIT_FILE_BYTES:
            record_skip(f"{rel} (exceeds {MAX_AUDIT_FILE_BYTES // 1024} KiB)")
            return None
        if b"\0" in raw:
            record_skip(f"{rel} (binary file)")
            return None
        if total_bytes + len(raw) > MAX_AUDIT_TOTAL_BYTES:
            record_skip(f"{rel} (workspace byte budget exceeded)")
            return None
        text = raw.decode("utf-8", errors="replace")
        total_bytes += len(raw)
        ws.file_hashes[rel] = digest(raw)
        return text

    def _attach_ancestor_workspace_manifest() -> None:
        if not ws.cargo_manifests:
            return
        # If the workspace root already contains a [workspace] Cargo.toml, no ancestor lookup needed.
        root_cargo = ws.cargo_manifests.get("Cargo.toml")
        if root_cargo is not None:
            is_ws, _, _ = _parse_workspace_members(root_cargo)
            if is_ws:
                return
        if ancestor_boundary is not None:
            boundary: Optional[Path] = Path(ancestor_boundary)
        else:
            boundary = (temp_dir / "repo") if (temp_dir is not None and (temp_dir / "repo").is_dir()) else None
        found = _find_ancestor_workspace_cargo(resolved, boundary=boundary)
        if found is not None:
            anc_path, anc_text = found
            ws.workspace_cargo_toml = anc_text
            if isinstance(ws.cargo_manifests, _CargoManifestMap):
                ws.cargo_manifests.ancestor_workspace_manifest = anc_text
                ws.cargo_manifests.ancestor_workspace_path = str(anc_path)

    if source_paths:
        for rel in source_paths:
            suffix = PurePosixPath(rel).suffix
            if suffix not in {".rs", ".lean", ".root", ".rt"}:
                raise ValueError(f"expected a .rs, .lean, .root, or .rt source file, got {rel}")
            text = load_one(rel)
            if text is not None:
                if suffix == ".rs":
                    ws.rust_files[rel] = text
                elif suffix == ".lean":
                    ws.lean_files[rel] = text
                elif suffix == ".root":
                    ws.rootbit_files[rel] = text
                else:
                    ws.rattle_files[rel] = text
        for rel in spec_paths:
            if PurePosixPath(rel).suffix not in {".md", ".txt"}:
                raise ValueError(f"expected a .md or .txt spec file, got {rel}")
            text = load_one(rel)
            if text is not None:
                ws.spec_files[rel] = text
        for manifest in (
            "Cargo.toml",
            "Anchor.toml",
            "lakefile.toml",
            "lakefile.lean",
            "lean-toolchain",
            "Rootbit.json",
            "Rootbit.lock",
            "antt-project.json",
        ):
            if (resolved / manifest).is_file() and not (resolved / manifest).is_symlink():
                text = load_one(manifest)
                if text is not None:
                    if manifest == "Anchor.toml":
                        ws.anchor_toml = text
                    elif manifest == "Cargo.toml":
                        ws.cargo_manifests[manifest] = text
                    elif manifest == "lean-toolchain":
                        ws.lean_toolchain = text.strip()
                    elif manifest in {"Rootbit.json", "Rootbit.lock"}:
                        ws.rootbit_manifests[manifest] = text
                    elif manifest == "antt-project.json":
                        ws.rattle_manifests[manifest] = text
                    else:
                        ws.lake_manifests[manifest] = text
        if ws.rattle_files:
            sibling_dirs: List[PurePosixPath] = []
            for rrel in sorted(ws.rattle_files):
                pdir = PurePosixPath(rrel).parent
                if pdir not in sibling_dirs:
                    sibling_dirs.append(pdir)
            if PurePosixPath(".") not in sibling_dirs:
                sibling_dirs.append(PurePosixPath("."))
            for rel_dir in sibling_dirs:
                target_dir = resolved if rel_dir == PurePosixPath(".") else (resolved / rel_dir.as_posix())
                if not target_dir.is_dir() or target_dir.is_symlink():
                    continue
                try:
                    entries = sorted(os.scandir(target_dir), key=lambda e: e.name)
                except OSError:
                    continue
                for entry in entries:
                    fname = entry.name
                    if fname.startswith("."):
                        continue
                    try:
                        if entry.is_symlink() or not entry.is_file(follow_symlinks=False):
                            continue
                    except OSError:
                        continue
                    if fname == "antt-project.json" or PurePosixPath(fname).suffix in {
                        ".antt",
                        ".verdict",
                        ".axioms",
                    }:
                        mrel = (rel_dir / fname).as_posix() if rel_dir != PurePosixPath(".") else fname
                        if mrel not in ws.rattle_manifests:
                            text = load_one(mrel)
                            if text is not None:
                                ws.rattle_manifests[mrel] = text
        _attach_ancestor_workspace_manifest()
        finalize_skips()
        if not ws.rust_files and not ws.lean_files and not ws.rootbit_files and not ws.rattle_files:
            raise ValueError(
                "no readable Rust (.rs), Lean 4 (.lean), Rootbit (.root), or Rattle (.rt) source files were loaded"
            )
        return ws

    walk_skip_dirs = SKIP_DIRS if include_tests else (SKIP_DIRS | NON_PROGRAM_DIRS)
    for rel in _iter_safe_relpaths(resolved, skip_dirs=walk_skip_dirs):
        posix = PurePosixPath(rel)
        fname = posix.name
        if fname == "Anchor.toml" and len(posix.parts) <= 2:
            text = load_one(rel)
            if text is not None:
                ws.anchor_toml = text
        elif fname == "Cargo.toml":
            if not include_tests and _is_test_only_rust_path(rel):
                record_skip(f"{rel} (test manifest skipped)")
                continue
            text = load_one(rel)
            if text is not None:
                ws.cargo_manifests[rel] = text
        elif fname in {"lakefile.toml", "lakefile.lean"} and len(posix.parts) <= 4:
            text = load_one(rel)
            if text is not None:
                ws.lake_manifests[rel] = text
        elif fname == "lean-toolchain" and len(posix.parts) <= 4:
            text = load_one(rel)
            if text is not None and (ws.lean_toolchain is None or len(posix.parts) == 1):
                ws.lean_toolchain = text.strip()
        elif posix.suffix == ".rs":
            if not include_tests and _is_test_only_rust_path(rel):
                record_skip(f"{rel} (test/build file skipped)")
                continue
            text = load_one(rel)
            if text is not None:
                ws.rust_files[rel] = text
        elif fname in {"Rootbit.json", "Rootbit.lock"}:
            text = load_one(rel)
            if text is not None:
                ws.rootbit_manifests[rel] = text
        elif posix.suffix == ".root":
            text = load_one(rel)
            if text is not None:
                ws.rootbit_files[rel] = text
        elif fname == "antt-project.json" or posix.suffix in {".antt", ".verdict", ".axioms"}:
            text = load_one(rel)
            if text is not None:
                ws.rattle_manifests[rel] = text
        elif posix.suffix == ".rt":
            text = load_one(rel)
            if text is not None:
                ws.rattle_files[rel] = text
        elif posix.suffix == ".lean":
            if not include_tests and _is_test_only_rust_path(rel):
                record_skip(f"{rel} (test file skipped)")
                continue
            text = load_one(rel)
            if text is not None:
                ws.lean_files[rel] = text
        elif fname in SPEC_CANDIDATES and len(posix.parts) <= 2:
            text = load_one(rel)
            if text is not None:
                ws.spec_files[rel] = text

    # In multi-crate workspaces, exclude off-chain RPC client / CLI crates (e.g. sdk/rs)
    # when on-chain Rust crates are also present in the workspace.
    if not include_tests and len(ws.cargo_manifests) > 1:
        offchain_dirs: List[str] = []
        for cpath, ctext in list(ws.cargo_manifests.items()):
            cdir = PurePosixPath(cpath).parent.as_posix()
            if cdir == ".":
                continue
            if _is_offchain_client_cargo(ctext):
                offchain_dirs.append(cdir)
        if offchain_dirs:
            offchain_prefixes = tuple(f"{d}/" for d in offchain_dirs)
            remaining_rust = [
                r for r in ws.rust_files if not r.startswith(offchain_prefixes)
            ]
            if remaining_rust:
                for r in list(ws.rust_files):
                    if r.startswith(offchain_prefixes):
                        del ws.rust_files[r]
                        ws.file_hashes.pop(r, None)
                        record_skip(f"{r} (off-chain client crate skipped)")
                for cpath in list(ws.cargo_manifests):
                    if cpath.startswith(offchain_prefixes):
                        del ws.cargo_manifests[cpath]
                        ws.file_hashes.pop(cpath, None)
                        record_skip(f"{cpath} (off-chain client manifest skipped)")

    _attach_ancestor_workspace_manifest()

    for rel in spec_paths:
        if PurePosixPath(rel).suffix not in {".md", ".txt"}:
            raise ValueError(f"expected a .md or .txt spec file, got {rel}")
        if rel not in ws.spec_files:
            text = load_one(rel)
            if text is not None:
                ws.spec_files[rel] = text

    finalize_skips()
    if not ws.rust_files and not ws.lean_files and not ws.rootbit_files and not ws.rattle_files:
        raise ValueError(
            f"no Rust (.rs), Lean 4 (.lean), Rootbit (.root), or Rattle (.rt) source files found in {ws.origin}"
        )
    return ws


def ingest_target(
    targets: Sequence[str],
    *,
    ref: Optional[str] = None,
    spec_paths: Sequence[str] = (),
    source_paths: Sequence[str] = (),
    include_tests: bool = False,
    ancestor_boundary: Optional[Path] = None,
) -> AuditWorkspace:
    """Ingest a GitHub URL, a local directory, or one or more local .rs/.md files."""
    if not targets:
        raise ValueError("provide a local path, file list, or GitHub repository URL")

    if len(targets) == 1 and is_github_url(targets[0]):
        scan_root, repo_name, clone_url, commit_sha, tmp_root = clone_github_repo(
            targets[0], ref=ref
        )
        try:
            return discover_solana_workspace(
                scan_root,
                name=repo_name,
                source_kind="github_repo",
                origin=clone_url,
                commit_sha=commit_sha,
                spec_paths=spec_paths,
                source_paths=source_paths,
                include_tests=include_tests,
                temp_dir=tmp_root,
                ancestor_boundary=ancestor_boundary,
            )
        except Exception:
            if tmp_root is not None:
                shutil.rmtree(tmp_root, ignore_errors=True)
            raise

    if len(targets) == 1 and Path(targets[0]).is_dir():
        folder = Path(targets[0])
        commit_sha = None
        if (folder / ".git").exists():
            try:
                sha_run = subprocess.run(
                    ["git", *_GIT_HARDENED_CONFIG_ARGS, "-C", str(folder), "rev-parse", "HEAD"],
                    env=_isolated_git_env(allow_ssh_agent=False),
                    capture_output=True,
                    text=True,
                    timeout=10,
                )
                if sha_run.returncode == 0:
                    commit_sha = sha_run.stdout.strip()
            except (subprocess.TimeoutExpired, OSError):
                commit_sha = None
        return discover_solana_workspace(
            folder,
            name=folder.resolve().name,
            source_kind="local_dir",
            origin=str(folder.resolve()),
            commit_sha=commit_sha,
            spec_paths=spec_paths,
            source_paths=source_paths,
            include_tests=include_tests,
            ancestor_boundary=ancestor_boundary,
        )

    # Individual files uploaded/passed directly on the CLI
    resolved_files = [Path(t).resolve(strict=True) for t in targets]
    if any(not p.is_file() for p in resolved_files):
        raise ValueError("all multi-target arguments must be existing regular files")
    common = Path(os.path.commonpath([str(p.parent) for p in resolved_files]))
    rs_rels: List[str] = list(source_paths)
    sp_rels: List[str] = list(spec_paths)
    for path in resolved_files:
        rel = path.relative_to(common).as_posix()
        if path.suffix in {".rs", ".lean", ".root", ".rt"}:
            rs_rels.append(rel)
        elif path.suffix in {".md", ".txt"}:
            sp_rels.append(rel)
        else:
            raise ValueError(f"unsupported file type for audit: {path.name}")
    return discover_solana_workspace(
        common,
        name=common.name,
        source_kind="local_files",
        origin=", ".join(rs_rels + sp_rels),
        spec_paths=sp_rels,
        source_paths=rs_rels,
        include_tests=include_tests,
        ancestor_boundary=ancestor_boundary,
    )
