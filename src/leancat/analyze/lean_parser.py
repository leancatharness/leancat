"""Zero-dependency, comment-aware Lean 4 structural parser for LeanIR."""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple


@dataclass
class LeanDecl:
    kind: str  # theorem | lemma | axiom | def | partial_def | unsafe_def | opaque | structure | inductive
    name: str
    file: str
    line: int
    signature: str


@dataclass
class LeanMarker:
    kind: str  # sorry | admit | native_decide | implemented_by | extern | unsafe | print_axioms | set_option
    file: str
    line: int
    snippet: str
    enclosing_decl: Optional[str] = None


@dataclass
class LeanIR:
    """Structured Lean 4 codebase Intermediate Representation."""

    files: Dict[str, str] = field(default_factory=dict)
    masked_files: Dict[str, str] = field(default_factory=dict)
    toolchain: Optional[str] = None
    lake_manifests: Dict[str, str] = field(default_factory=dict)
    uses_lean_svm: bool = False
    uses_aeneas: bool = False
    uses_mathlib: bool = False
    theorems: List[LeanDecl] = field(default_factory=list)
    axioms: List[LeanDecl] = field(default_factory=list)
    defs: List[LeanDecl] = field(default_factory=list)
    partial_defs: List[LeanDecl] = field(default_factory=list)
    unsafe_decls: List[LeanDecl] = field(default_factory=list)
    opaques: List[LeanDecl] = field(default_factory=list)
    structures: List[LeanDecl] = field(default_factory=list)
    markers: List[LeanMarker] = field(default_factory=list)

    def markers_of(self, *kinds: str) -> List[LeanMarker]:
        kset = set(kinds)
        return [m for m in self.markers if m.kind in kset]

    def summary_dict(self) -> Dict[str, object]:
        return {
            "lean_file_count": len(self.files),
            "toolchain": self.toolchain,
            "uses_lean_svm": self.uses_lean_svm,
            "uses_aeneas": self.uses_aeneas,
            "uses_mathlib": self.uses_mathlib,
            "theorem_count": len(self.theorems),
            "def_count": len(self.defs),
            "structure_count": len(self.structures),
            "custom_axiom_count": len(self.axioms),
            "partial_def_count": len(self.partial_defs),
            "sorry_count": len(self.markers_of("sorry", "admit")),
            "native_decide_count": len(self.markers_of("native_decide")),
            "implemented_by_count": len(self.markers_of("implemented_by")),
            "extern_count": len(self.markers_of("extern")),
            "unsafe_count": len(self.unsafe_decls) + len(self.markers_of("unsafe")),
            "print_axioms_count": len(self.markers_of("print_axioms")),
            "sample_theorems": [
                {"name": t.name, "file": t.file, "line": t.line} for t in self.theorems[:20]
            ],
            "custom_axioms": [
                {"name": a.name, "file": a.file, "line": a.line} for a in self.axioms
            ],
        }


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'’»"


def _mask_lean_range(source: str, start: int, stop_on_rbrace: bool) -> Tuple[List[str], int]:
    """Iteratively mask Lean 4 comments, string/raw-string/char literals, and guillemets from `start`.

    When `stop_on_rbrace` is True (inside an interpolated string `{...}` expression),
    stops at the matching closing `}` at brace depth 0 and preserves code inside `{...}`
    while still masking nested comments and literals without Python call-stack recursion.
    """
    out: List[str] = []
    n = len(source)
    i = start
    # Explicit state stack: ("code", brace_depth, stop_on_rbrace) or ("interp_str", 0, False)
    frames: List[Tuple[str, int, bool]] = [("code", 0, stop_on_rbrace)]

    while i < n and frames:
        mode, brace_depth, frame_stop = frames[-1]

        if mode == "interp_str":
            c = source[i]
            if c == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if source[i + 1] == "\n" else " ")
                i += 2
                continue
            if c == "{":
                out.append("{")
                i += 1
                frames.append(("code", 0, True))
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
            if c == '"':
                frames.pop()
            continue

        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if frame_stop:
            if ch == "{":
                frames[-1] = ("code", brace_depth + 1, True)
                out.append("{")
                i += 1
                continue
            if ch == "}":
                if brace_depth == 0:
                    out.append("}")
                    i += 1
                    frames.pop()
                    if not frames:
                        return out, i
                    continue
                frames[-1] = ("code", brace_depth - 1, True)
                out.append("}")
                i += 1
                continue

        # Line comment: --
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Nested block comment: /- ... -/ (also catches /-- and /-!)
        if ch == "/" and nxt == "-":
            depth = 1
            out.extend([" ", " "])
            i += 2
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    depth += 1
                    out.extend([" ", " "])
                    i += 2
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    out.extend([" ", " "])
                    i += 2
                else:
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
            continue

        # Guillemet-quoted identifier: «...»
        # Neutralize quotes/comment delimiters inside «...» so e.g. «foo " bar» never opens a fake string/comment,
        # while keeping simple identifier words like «sorryAx» visible to soundness detectors.
        if ch == "«":
            out.append(" ")
            i += 1
            while i < n:
                c = source[i]
                if c == "»":
                    out.append(" ")
                    i += 1
                    break
                if c == "\n":
                    out.append("\n")
                elif c.isalnum() or c == "_":
                    out.append(c)
                else:
                    out.append("_")
                i += 1
            continue

        # Lean 4 raw string literal: r#*"..."#* (no backslash escaping; exact `#` count match)
        if ch == "r" and (i == 0 or not _is_lean_ident_char(source[i - 1])):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            if j < n and source[j] == '"':
                hash_count = j - (i + 1)
                close_delim = '"' + ("#" * hash_count)
                close_len = len(close_delim)
                out.extend([" "] * (j - i + 1))
                i = j + 1
                while i < n:
                    if source.startswith(close_delim, i):
                        out.extend([" "] * close_len)
                        i += close_len
                        break
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
                continue

        # Lean 4 character literal: 'c', '"', '\'', '\\', '\n', '\xHH', '\uHHHH'
        # Avoid prime suffixes on identifiers like x', cfg', s'.
        if ch == "'" and (i == 0 or not _is_lean_ident_char(source[i - 1])):
            if i + 2 < n and source[i + 1] == "\\":
                # Escaped char literal: '\xHH', '\uHHHH', or '\c'
                esc = source[i + 2]
                end_idx = -1
                if esc == "x" and i + 5 < n and source[i + 5] == "'":
                    if all(c in "0123456789abcdefABCDEF" for c in source[i + 3 : i + 5]):
                        end_idx = i + 5
                elif esc == "u" and i + 7 < n and source[i + 7] == "'":
                    if all(c in "0123456789abcdefABCDEF" for c in source[i + 3 : i + 7]):
                        end_idx = i + 7
                elif i + 3 < n and source[i + 3] == "'" and esc != "\n":
                    end_idx = i + 3
                if end_idx != -1:
                    out.extend([" "] * (end_idx - i + 1))
                    i = end_idx + 1
                    continue
            elif i + 2 < n and source[i + 2] == "'" and source[i + 1] not in ("\n", "'", "\\"):
                out.extend([" ", " ", " "])
                i += 3
                continue

        # Double-quoted string literal (and Lean 4 interpolated strings such as s!"...", m!"...", f!"...")
        if ch == '"':
            is_interp = i >= 2 and source[i - 1] == "!" and _is_lean_ident_char(source[i - 2])
            out.append(" ")
            i += 1
            if is_interp:
                frames.append(("interp_str", 0, False))
                continue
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

        out.append(ch)
        i += 1
    return out, i


def mask_lean_code(source: str) -> str:
    """Replace Lean 4 comments (-- and nested /- ... -/), string/raw-string/char literals, and guillemet delimiters while preserving newlines and interpolated string expressions."""
    out, _ = _mask_lean_range(source, 0, stop_on_rbrace=False)
    return "".join(out)


DECL_LINE_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|local|scoped|meta|partial|unsafe)\s+)*)"
    r"(?P<kw>theorem|lemma|axiom|def|abbrev|opaque|structure|inductive|instance)\b"
    r"(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_.'’]*))?"
)

_ATTR_IMPLEMENTED_BY_RE = re.compile(
    r"(?:@|(?<![A-Za-z0-9_.'’])attribute\s+(?:(?:local|scoped)\s+)?)\[[^\]]*\bimplemented_by\b[^\]]*\]"
)
_ATTR_EXTERN_RE = re.compile(
    r"(?:@|(?<![A-Za-z0-9_.'’])attribute\s+(?:(?:local|scoped)\s+)?)\[[^\]]*\bextern\b[^\]]*\]"
)


def parse_lean_ir(
    lean_files: Dict[str, str],
    *,
    lake_manifests: Optional[Dict[str, str]] = None,
    toolchain: Optional[str] = None,
) -> LeanIR:
    """Parse Lean 4 source files and Lake manifests into LeanIR."""
    ir = LeanIR(
        toolchain=toolchain,
        lake_manifests=dict(lake_manifests or {}),
    )

    manifest_blob = "\n".join(ir.lake_manifests.values()).lower()
    if "lean-svm" in manifest_blob or "lean-solana-kit" in manifest_blob or "solana" in manifest_blob:
        ir.uses_lean_svm = True
    if "aeneas" in manifest_blob:
        ir.uses_aeneas = True
    if "mathlib" in manifest_blob:
        ir.uses_mathlib = True

    for relpath, source in sorted(lean_files.items()):
        masked = mask_lean_code(source)
        ir.files[relpath] = source
        ir.masked_files[relpath] = masked

        if "lean_svm" in masked.lower() or "LeanSvm" in masked or "Solana" in masked:
            ir.uses_lean_svm = True
        if "import Aeneas" in masked:
            ir.uses_aeneas = True
        if "import Mathlib" in masked:
            ir.uses_mathlib = True

        orig_lines = source.splitlines()
        masked_lines = masked.splitlines()
        current_decl: Optional[str] = None

        for idx, mline in enumerate(masked_lines, 1):
            raw_line = orig_lines[idx - 1].strip() if idx <= len(orig_lines) else ""

            m = DECL_LINE_RE.match(mline)
            if m:
                mod_tokens = set((m.group("mods") or "").split())
                kw = m.group("kw")
                name = m.group("name")
                if name is None and kw != "instance":
                    name = None
                else:
                    name = name or "<instance>"
                    current_decl = f"{kw} {name}"
                    sig = raw_line[:220]
                    if "unsafe" in mod_tokens:
                        ir.unsafe_decls.append(LeanDecl(f"unsafe_{kw}", name, relpath, idx, sig))
                    if "partial" in mod_tokens and kw in {"def", "instance"}:
                        ir.partial_defs.append(LeanDecl("partial_def", name, relpath, idx, sig))
                    if "unsafe" not in mod_tokens and not ("partial" in mod_tokens and kw in {"def", "instance"}):
                        if kw in {"theorem", "lemma"}:
                            ir.theorems.append(LeanDecl(kw, name, relpath, idx, sig))
                        elif kw == "axiom":
                            ir.axioms.append(LeanDecl("axiom", name, relpath, idx, sig))
                        elif kw == "opaque":
                            ir.opaques.append(LeanDecl("opaque", name, relpath, idx, sig))
                        elif kw in {"structure", "inductive"}:
                            ir.structures.append(LeanDecl(kw, name, relpath, idx, sig))
                        else:
                            ir.defs.append(LeanDecl(kw, name, relpath, idx, sig))

            # Scan for soundness & trust-boundary markers (avoiding dotted method/field names like s.guard.admit)
            if re.search(r"(?<![A-Za-z0-9_.'’])(?:sorry|sorryAx)(?![A-Za-z0-9_.'’])", mline):
                ir.markers.append(LeanMarker("sorry", relpath, idx, raw_line, current_decl))
            if re.search(
                r"(?:^\s*(?:[·•]\s*)?|(?:\bby\s*(?:[\{\(]\s*)?|[;{]|<;>|=>)\s*)admit(?![A-Za-z0-9_.'’])",
                mline,
            ):
                ir.markers.append(LeanMarker("admit", relpath, idx, raw_line, current_decl))
            if re.search(r"(?<![A-Za-z0-9_.'’])native_decide(?![A-Za-z0-9_.'’])", mline):
                ir.markers.append(LeanMarker("native_decide", relpath, idx, raw_line, current_decl))
            if re.search(r"^\s*#print\s+axioms\b", mline):
                ir.markers.append(LeanMarker("print_axioms", relpath, idx, raw_line, current_decl))
            if re.search(r"^\s*set_option\s+", mline) and re.search(r"\bfalse\b", mline):
                ir.markers.append(LeanMarker("set_option", relpath, idx, raw_line, current_decl))

        # Full-file scan for single-line and multi-line @[... implemented_by/extern ...] and `attribute [...]`
        for kind, pattern in (("implemented_by", _ATTR_IMPLEMENTED_BY_RE), ("extern", _ATTR_EXTERN_RE)):
            for attr_m in pattern.finditer(masked):
                line_no = masked.count("\n", 0, attr_m.start()) + 1
                raw_line = orig_lines[line_no - 1].strip() if line_no <= len(orig_lines) else ""
                ir.markers.append(LeanMarker(kind, relpath, line_no, raw_line, None))

    return ir
