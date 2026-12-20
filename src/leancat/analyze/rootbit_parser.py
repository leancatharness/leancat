"""Zero-dependency structural parser for Rootbit v2.5 Solana programs and manifests."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import re
import shutil
from dataclasses import dataclass, field
from pathlib import PurePosixPath
from typing import Any, Dict, List, Optional, Sequence, Tuple

SPL_TOKEN_PROGRAM_ID = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
SPL_TOKEN_2022_PROGRAM_ID = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
SYSTEM_PROGRAM_ID = "11111111111111111111111111111111"

ACCOUNT_FLAGS = frozenset({
    "signer",
    "mut",
    "owned",
    "token",
    "token2022",
    "mint2022",
    "clockvar",
})

CHECKED_MATH_HELPERS = ("muldiv", "muldiv_up", "muldiv_strict", "pow_scaled")

_HEX64_RE = re.compile(r"^[a-f0-9]{64}$")
_FIELD_DECL_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*):([A-Za-z_][A-Za-z0-9_]*(?:\[\d+\])?)$")
_TYPE_RANGE_RE = re.compile(
    r"^type\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(u8|u64)\s+(\d+)\.\.(\d+)\s*$"
)
_ERROR_DECL_RE = re.compile(
    r"^error\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(-?\d+)\s*$"
)
_CALLEE_DECL_RE = re.compile(
    r'^callee\s+([A-Za-z_][A-Za-z0-9_]*)\s+"([^"]+)"\s*$'
)
_PDA_DECL_RE = re.compile(
    r"^pda\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$"
)
_USE_DECL_RE = re.compile(
    r"^use\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s+as\s+([A-Za-z_][A-Za-z0-9_]*))?\s*$"
)
_FN_INLINE_RE = re.compile(
    r"^fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^()]*)\)\s*=\s*(.+)$"
)
_FN_MULTILINE_RE = re.compile(
    r"^fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^()]*)\)\s*$"
)
_LET_VAR_RE = re.compile(
    r"^(let|var)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\s*:\s*([A-Za-z_][A-Za-z0-9_]*))?\s*=(?!=)\s*(.+)$"
)
_ASSIGN_RE = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?(?:\[[^\]]+\])?)\s*=(?!=)\s*(.+)$"
)
_STD_CALL_RE = re.compile(
    r"^(invoke|transfer_checked|transfer_fee_checked|mint_to_checked|burn_checked|create|init|close)\s*\((.*)\)\s*$"
)
_FOR_LOOP_RE = re.compile(r"^for\s+([A-Za-z_][A-Za-z0-9_]*)\s+in\s+(\d+)\.\.(\d+)\s*$")
_PRIV_WRAP_RE = re.compile(r"^(read|write|sign|write_sign)\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)$")


@dataclass
class RootbitAccount:
    """Declared Solana account in a Rootbit program."""

    name: str
    file: str
    line: int
    flags: List[str] = field(default_factory=list)
    fields: Dict[str, str] = field(default_factory=dict)
    struct_ref: Optional[str] = None
    raw_line: str = ""

    @property
    def is_signer(self) -> bool:
        return "signer" in self.flags

    @property
    def is_mut(self) -> bool:
        return "mut" in self.flags

    @property
    def is_owned(self) -> bool:
        return "owned" in self.flags

    @property
    def is_token(self) -> bool:
        return "token" in self.flags

    @property
    def is_token2022(self) -> bool:
        return "token2022" in self.flags

    @property
    def is_mint2022(self) -> bool:
        return "mint2022" in self.flags

    @property
    def is_clockvar(self) -> bool:
        return "clockvar" in self.flags


@dataclass
class RootbitStruct:
    """Flat named struct layout (`struct Name f1:t1 ...`)."""

    name: str
    file: str
    line: int
    fields: Dict[str, str] = field(default_factory=dict)
    raw_line: str = ""


@dataclass
class RootbitEnum:
    """Plain or checked enum declaration (`[checked] enum Name V1 V2 ...`)."""

    name: str
    file: str
    line: int
    variants: List[str] = field(default_factory=list)
    checked: bool = False
    raw_line: str = ""


@dataclass
class RootbitRangeType:
    """Named integer range type (`type Name = u64 lo..hi`, Rootbit 2.5)."""

    name: str
    base_type: str  # "u8" | "u64"
    low: int
    high: int
    file: str
    line: int
    raw_line: str = ""


@dataclass
class RootbitErrorDecl:
    """Named error declaration (`error Name = code`, Rootbit 2.4)."""

    name: str
    code: int
    file: str
    line: int
    raw_line: str = ""


@dataclass
class RootbitPda:
    """Canonical PDA derivation declaration (`pda acct = [seed1, ...]`)."""

    account: str
    seeds: List[str] = field(default_factory=list)
    raw_expr: str = ""
    file: str = ""
    line: int = 0


@dataclass
class RootbitCallee:
    """Pinned executable CPI target (`callee name "base58"`)."""

    name: str
    address: str
    file: str
    line: int
    raw_line: str = ""


@dataclass
class RootbitContract:
    """Formal specification statement (`invariant`, `ensures`, or `prove`)."""

    kind: str  # "invariant" | "ensures" | "prove"
    expr: str
    file: str
    line: int
    raw_line: str = ""


@dataclass
class RootbitRequire:
    """Runtime guard (`require cond [else code_or_name]`)."""

    condition: str
    error_code: Optional[str] = None
    resolved_error_code: Optional[int] = None
    file: str = ""
    line: int = 0
    raw_line: str = ""


@dataclass
class RootbitInvoke:
    """CPI or standard Solana operation (`invoke`, `transfer_checked`, `mint_to_checked`, etc.)."""

    kind: str  # invoke | transfer_checked | transfer_fee_checked | mint_to_checked | burn_checked | create | init
    callee: str
    accounts: List[str] = field(default_factory=list)
    signer_accounts: List[str] = field(default_factory=list)
    writable_accounts: List[str] = field(default_factory=list)
    payload: List[str] = field(default_factory=list)
    raw_args: List[str] = field(default_factory=list)
    file: str = ""
    line: int = 0
    raw_line: str = ""


@dataclass
class RootbitClose:
    """Account closure operation (`close(state, recipient)`)."""

    state_account: str
    recipient_account: str
    file: str
    line: int
    raw_line: str = ""


@dataclass
class RootbitAssign:
    """Local binding or assignment (`let`, `var`, or `target = expr`)."""

    kind: str  # "let" | "var" | "assign"
    target: str
    expr: str
    declared_type: Optional[str] = None
    file: str = ""
    line: int = 0
    raw_line: str = ""

    @property
    def is_account_mutation(self) -> bool:
        return self.kind == "assign" and "." in self.target

    @property
    def target_account(self) -> Optional[str]:
        if "." in self.target:
            return self.target.split(".", 1)[0]
        return None


@dataclass
class RootbitFn:
    """Inline or multiline helper function declaration (`fn name(args) ...`)."""

    name: str
    params: List[str] = field(default_factory=list)
    body_lines: List[str] = field(default_factory=list)
    is_multiline: bool = False
    file: str = ""
    line: int = 0
    end_line: int = 0
    raw_line: str = ""


@dataclass
class RootbitImport:
    """Local vendored module import (`use mod [as alias]`)."""

    module: str
    alias: Optional[str] = None
    file: str = ""
    line: int = 0
    raw_line: str = ""


@dataclass
class RootbitProgram:
    """Parsed representation of a single `.root` source file."""

    name: str
    file: str
    line: int = 1
    is_library: bool = False
    inputs: Dict[str, str] = field(default_factory=dict)
    input_struct_ref: Optional[str] = None
    accounts: List[RootbitAccount] = field(default_factory=list)
    structs: List[RootbitStruct] = field(default_factory=list)
    enums: List[RootbitEnum] = field(default_factory=list)
    range_types: List[RootbitRangeType] = field(default_factory=list)
    errors: List[RootbitErrorDecl] = field(default_factory=list)
    pdas: List[RootbitPda] = field(default_factory=list)
    callees: List[RootbitCallee] = field(default_factory=list)
    contracts: List[RootbitContract] = field(default_factory=list)
    requires: List[RootbitRequire] = field(default_factory=list)
    invokes: List[RootbitInvoke] = field(default_factory=list)
    closes: List[RootbitClose] = field(default_factory=list)
    assigns: List[RootbitAssign] = field(default_factory=list)
    functions: List[RootbitFn] = field(default_factory=list)
    imports: List[RootbitImport] = field(default_factory=list)
    if_conditions: List[Tuple[int, str]] = field(default_factory=list)
    has_accept: bool = False
    has_loops: bool = False
    has_branches: bool = False
    uses_u128: bool = False
    uses_checked_math_helpers: List[str] = field(default_factory=list)
    source: str = ""
    parse_errors: List[str] = field(default_factory=list)

    def account_map(self) -> Dict[str, RootbitAccount]:
        return {a.name: a for a in self.accounts}

    def struct_map(self) -> Dict[str, RootbitStruct]:
        return {s.name: s for s in self.structs}

    def enum_map(self) -> Dict[str, RootbitEnum]:
        return {e.name: e for e in self.enums}

    def range_map(self) -> Dict[str, RootbitRangeType]:
        return {r.name: r for r in self.range_types}

    def error_map(self) -> Dict[str, RootbitErrorDecl]:
        return {e.name: e for e in self.errors}

    def pda_map(self) -> Dict[str, RootbitPda]:
        return {p.account: p for p in self.pdas}

    def callee_map(self) -> Dict[str, RootbitCallee]:
        return {c.name: c for c in self.callees}

    @property
    def invariants(self) -> List[RootbitContract]:
        return [c for c in self.contracts if c.kind == "invariant"]

    @property
    def ensures_list(self) -> List[RootbitContract]:
        return [c for c in self.contracts if c.kind == "ensures"]

    @property
    def proves(self) -> List[RootbitContract]:
        return [c for c in self.contracts if c.kind == "prove"]


@dataclass
class RootbitIR:
    """Structured Intermediate Representation for a Rootbit workspace."""

    files: Dict[str, str] = field(default_factory=dict)
    manifests: Dict[str, str] = field(default_factory=dict)
    programs: List[RootbitProgram] = field(default_factory=list)
    project_manifest: Dict[str, Any] = field(default_factory=dict)
    lockfile_entries: Dict[str, str] = field(default_factory=dict)
    lockfiles: Dict[str, Dict[str, Any]] = field(default_factory=dict)
    lockfile_errors: Dict[str, str] = field(default_factory=dict)
    vendor_file_hashes: Dict[str, str] = field(default_factory=dict)
    toolchain: Dict[str, Any] = field(default_factory=dict)

    def summary_dict(self) -> Dict[str, object]:
        executable = [p for p in self.programs if not p.is_library]
        return {
            "rootbit_file_count": len(self.files),
            "program_count": len(executable),
            "library_count": len(self.programs) - len(executable),
            "account_count": sum(len(p.accounts) for p in executable),
            "pda_count": sum(len(p.pdas) for p in executable),
            "callee_count": sum(len(p.callees) for p in executable),
            "invoke_count": sum(len(p.invokes) for p in executable),
            "close_count": sum(len(p.closes) for p in executable),
            "contract_count": sum(len(p.contracts) for p in executable),
            "invariant_count": sum(len(p.invariants) for p in executable),
            "ensures_count": sum(len(p.ensures_list) for p in executable),
            "prove_count": sum(len(p.proves) for p in executable),
            "lockfile_package_count": len(self.lockfile_entries),
            "vendor_file_count": len(self.vendor_file_hashes),
            "programs": [
                {
                    "name": p.name,
                    "file": p.file,
                    "accounts": len(p.accounts),
                    "contracts": len(p.contracts),
                    "invokes": len(p.invokes),
                    "closes": len(p.closes),
                }
                for p in executable[:30]
            ],
            "toolchain": dict(self.toolchain),
        }


def check_rootbit_toolchain() -> Dict[str, Any]:
    """Read-only probe for local `rootbit` CLI and Python `z3` availability.

    Never invokes subprocesses or executes untrusted code.
    """
    rootbit_path = shutil.which("rootbit")
    try:
        z3_available = importlib.util.find_spec("z3") is not None
    except Exception:
        z3_available = False
    return {
        "rootbit_installed": rootbit_path is not None,
        "rootbit_path": rootbit_path,
        "z3_available": z3_available,
    }


def _strip_comment(line: str) -> str:
    """Remove `#` comments outside double-quoted string literals."""
    out: List[str] = []
    in_str = False
    escaped = False
    for ch in line:
        if in_str:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
                out.append(ch)
            elif ch == "#":
                break
            else:
                out.append(ch)
    return "".join(out).strip()


def _split_top_level(text: str, sep: str = ",") -> List[str]:
    """Split `text` by `sep` at nesting depth 0, respecting strings and brackets."""
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    in_str = False
    escaped = False
    for ch in text:
        if in_str:
            cur.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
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


def _parse_bracket_list(expr: str) -> List[str]:
    s = expr.strip()
    if s.startswith("[") and s.endswith("]"):
        inner = s[1:-1].strip()
        return _split_top_level(inner, ",") if inner else []
    return [s] if s else []


def _parse_field_tokens(
    tokens: Sequence[str],
    structs: Dict[str, RootbitStruct],
) -> Tuple[Dict[str, str], Optional[str], bool]:
    """Parse `name:type`, `name:type[N]`, or `:StructName` tokens."""
    fields: Dict[str, str] = {}
    struct_ref: Optional[str] = None
    uses_u128 = False

    # Normalize tokens where whitespace appeared around `:` (rare, defensive)
    merged: List[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok == ":" and merged and i + 1 < len(tokens):
            merged[-1] = f"{merged[-1]}:{tokens[i + 1]}"
            i += 2
            continue
        if tok.endswith(":") and not tok.startswith(":") and i + 1 < len(tokens):
            merged.append(f"{tok}{tokens[i + 1]}")
            i += 2
            continue
        merged.append(tok)
        i += 1

    for tok in merged:
        if tok.startswith(":") and len(tok) > 1:
            sname = tok[1:]
            struct_ref = sname
            st = structs.get(sname)
            if st is not None:
                for fname, ftype in st.fields.items():
                    fields[fname] = ftype
                    if ftype == "u128" or ftype.startswith("u128["):
                        uses_u128 = True
            continue
        m = _FIELD_DECL_RE.match(tok)
        if m:
            fname, ftype = m.group(1), m.group(2)
            fields[fname] = ftype
            if ftype == "u128" or ftype.startswith("u128["):
                uses_u128 = True
    return fields, struct_ref, uses_u128


def _parse_require(
    tail: str,
    relpath: str,
    line_no: int,
    raw_line: str,
    error_decls: Dict[str, RootbitErrorDecl],
) -> RootbitRequire:
    """Parse `require <cond> [else <code_or_name>]`."""
    err_token: Optional[str] = None
    resolved: Optional[int] = None
    cond = tail.strip()
    m = re.search(r"\s+else\s+(-?\d+|[A-Za-z_][A-Za-z0-9_]*)\s*$", cond)
    if m:
        err_token = m.group(1)
        cond = cond[: m.start()].strip()
        if re.fullmatch(r"-?\d+", err_token):
            resolved = int(err_token)
        elif err_token in error_decls:
            resolved = error_decls[err_token].code
    return RootbitRequire(
        condition=cond,
        error_code=err_token,
        resolved_error_code=resolved,
        file=relpath,
        line=line_no,
        raw_line=raw_line,
    )


def _parse_call_stmt(
    op: str,
    arg_str: str,
    relpath: str,
    line_no: int,
    raw_line: str,
) -> Tuple[Optional[RootbitInvoke], Optional[RootbitClose]]:
    """Parse `invoke`, `close`, and Rootbit standard operations."""
    args = _split_top_level(arg_str, ",")

    if op == "close":
        if len(args) >= 2:
            return None, RootbitClose(
                state_account=args[0].strip(),
                recipient_account=args[1].strip(),
                file=relpath,
                line=line_no,
                raw_line=raw_line,
            )
        return None, None

    if op == "invoke":
        callee = args[0].strip() if args else ""
        acct_items = _parse_bracket_list(args[1]) if len(args) >= 2 else []
        payload_items = _parse_bracket_list(args[2]) if len(args) >= 3 else []
        signers: List[str] = []
        writables: List[str] = []
        for item in acct_items:
            pm = _PRIV_WRAP_RE.match(item.strip())
            if pm:
                mode, acct_name = pm.group(1), pm.group(2)
                if mode in ("sign", "write_sign"):
                    signers.append(acct_name)
                if mode in ("write", "write_sign"):
                    writables.append(acct_name)
        return (
            RootbitInvoke(
                kind="invoke",
                callee=callee,
                accounts=acct_items,
                signer_accounts=signers,
                writable_accounts=writables,
                payload=payload_items,
                raw_args=args,
                file=relpath,
                line=line_no,
                raw_line=raw_line,
            ),
            None,
        )

    if op in ("transfer_checked", "transfer_fee_checked"):
        # transfer_checked(prog, src, mint, dst, auth, amount, dec[, extra...])
        # transfer_fee_checked(prog, src, mint, dst, auth, amount, dec, fee[, extra...])
        callee = args[0].strip() if args else ""
        src = args[1].strip() if len(args) > 1 else ""
        mint = args[2].strip() if len(args) > 2 else ""
        dst = args[3].strip() if len(args) > 3 else ""
        auth = args[4].strip() if len(args) > 4 else ""
        extra_start = 8 if op == "transfer_fee_checked" else 7
        payload = [a.strip() for a in args[5:extra_start]]
        extra = [a.strip() for a in args[extra_start:]]
        accts = [x for x in (src, mint, dst, auth) if x] + extra
        return (
            RootbitInvoke(
                kind=op,
                callee=callee,
                accounts=accts,
                signer_accounts=[auth] if auth else [],
                writable_accounts=[x for x in (src, dst) if x],
                payload=payload,
                raw_args=args,
                file=relpath,
                line=line_no,
                raw_line=raw_line,
            ),
            None,
        )

    if op in ("mint_to_checked", "burn_checked"):
        # mint_to_checked / burn_checked(prog, mint, acct, auth, amount, dec)
        callee = args[0].strip() if args else ""
        mint = args[1].strip() if len(args) > 1 else ""
        acct = args[2].strip() if len(args) > 2 else ""
        auth = args[3].strip() if len(args) > 3 else ""
        payload = [a.strip() for a in args[4:6]]
        return (
            RootbitInvoke(
                kind=op,
                callee=callee,
                accounts=[x for x in (mint, acct, auth) if x],
                signer_accounts=[auth] if auth else [],
                writable_accounts=[x for x in (mint, acct) if x],
                payload=payload,
                raw_args=args,
                file=relpath,
                line=line_no,
                raw_line=raw_line,
            ),
            None,
        )

    if op == "create":
        # create(payer, new, system, lamports, space)
        payer = args[0].strip() if len(args) > 0 else ""
        new_acct = args[1].strip() if len(args) > 1 else ""
        sys_prog = args[2].strip() if len(args) > 2 else ""
        payload = [a.strip() for a in args[3:5]]
        return (
            RootbitInvoke(
                kind="create",
                callee=sys_prog,
                accounts=[x for x in (payer, new_acct) if x],
                signer_accounts=[x for x in (payer, new_acct) if x],
                writable_accounts=[x for x in (payer, new_acct) if x],
                payload=payload,
                raw_args=args,
                file=relpath,
                line=line_no,
                raw_line=raw_line,
            ),
            None,
        )

    if op == "init":
        # init(state, field_vals...)
        state = args[0].strip() if args else ""
        payload = [a.strip() for a in args[1:]]
        return (
            RootbitInvoke(
                kind="init",
                callee="",
                accounts=[state] if state else [],
                signer_accounts=[state] if state else [],
                writable_accounts=[state] if state else [],
                payload=payload,
                raw_args=args,
                file=relpath,
                line=line_no,
                raw_line=raw_line,
            ),
            None,
        )

    return None, None


def _parse_single_program(relpath: str, source: str) -> RootbitProgram:
    """Parse a single `.root` file into a `RootbitProgram`."""
    stem = PurePosixPath(relpath).stem or "rootbit_program"
    prog = RootbitProgram(name=stem, file=relpath, is_library=True, source=source)

    structs_by_name: Dict[str, RootbitStruct] = {}
    errors_by_name: Dict[str, RootbitErrorDecl] = {}
    in_multiline_fn: Optional[RootbitFn] = None
    helpers_seen: set = set()

    for line_no, raw in enumerate(source.splitlines(), 1):
        stripped = _strip_comment(raw)
        if not stripped:
            continue

        # Track shared wide-arithmetic helper usage
        for helper in CHECKED_MATH_HELPERS:
            if re.search(rf"\b{helper}\s*\(", stripped):
                helpers_seen.add(helper)
        if re.search(r":\s*u128\b|\bnarrow\s*\(", stripped):
            prog.uses_u128 = True

        # Inside a multiline `fn name(...) ... end` body
        if in_multiline_fn is not None:
            if stripped == "end":
                in_multiline_fn.end_line = line_no
                prog.functions.append(in_multiline_fn)
                in_multiline_fn = None
                continue
            in_multiline_fn.body_lines.append(stripped)
            if stripped.startswith("require ") or stripped == "require":
                prog.requires.append(
                    _parse_require(stripped[7:], relpath, line_no, raw.strip(), errors_by_name)
                )
            continue

        words = stripped.split()
        head = words[0]

        if head == "program" and len(words) >= 2:
            prog.name = words[1]
            prog.line = line_no
            prog.is_library = False
            continue

        if head == "use":
            um = _USE_DECL_RE.match(stripped)
            if um:
                prog.imports.append(
                    RootbitImport(
                        module=um.group(1),
                        alias=um.group(2),
                        file=relpath,
                        line=line_no,
                        raw_line=raw.strip(),
                    )
                )
            else:
                prog.parse_errors.append(f"line {line_no}: malformed use declaration")
            continue

        if head == "error":
            em = _ERROR_DECL_RE.match(stripped)
            if em:
                ed = RootbitErrorDecl(
                    name=em.group(1),
                    code=int(em.group(2)),
                    file=relpath,
                    line=line_no,
                    raw_line=raw.strip(),
                )
                prog.errors.append(ed)
                errors_by_name[ed.name] = ed
            else:
                prog.parse_errors.append(f"line {line_no}: malformed error declaration")
            continue

        if head == "type":
            tm = _TYPE_RANGE_RE.match(stripped)
            if tm:
                prog.range_types.append(
                    RootbitRangeType(
                        name=tm.group(1),
                        base_type=tm.group(2),
                        low=int(tm.group(3)),
                        high=int(tm.group(4)),
                        file=relpath,
                        line=line_no,
                        raw_line=raw.strip(),
                    )
                )
            else:
                prog.parse_errors.append(f"line {line_no}: malformed type range declaration")
            continue

        if head == "checked" and len(words) >= 3 and words[1] == "enum":
            prog.enums.append(
                RootbitEnum(
                    name=words[2],
                    file=relpath,
                    line=line_no,
                    variants=words[3:],
                    checked=True,
                    raw_line=raw.strip(),
                )
            )
            continue

        if head == "enum" and len(words) >= 2:
            prog.enums.append(
                RootbitEnum(
                    name=words[1],
                    file=relpath,
                    line=line_no,
                    variants=words[2:],
                    checked=False,
                    raw_line=raw.strip(),
                )
            )
            continue

        if head == "struct" and len(words) >= 2:
            sname = words[1]
            sfields, _, uses_w = _parse_field_tokens(words[2:], structs_by_name)
            if uses_w:
                prog.uses_u128 = True
            st = RootbitStruct(
                name=sname,
                file=relpath,
                line=line_no,
                fields=sfields,
                raw_line=raw.strip(),
            )
            prog.structs.append(st)
            structs_by_name[sname] = st
            continue

        if head == "input":
            ifields, sref, uses_w = _parse_field_tokens(words[1:], structs_by_name)
            if uses_w:
                prog.uses_u128 = True
            prog.inputs.update(ifields)
            if sref:
                prog.input_struct_ref = sref
            continue

        if head == "account" and len(words) >= 2:
            aname = words[1]
            rest = words[2:]
            flags: List[str] = []
            field_tokens: List[str] = []
            parsing_flags = True
            for idx_t, tok in enumerate(rest):
                if parsing_flags and tok in ACCOUNT_FLAGS and ":" not in tok:
                    # Guard against `mut :u64` split across spaces
                    next_tok = rest[idx_t + 1] if idx_t + 1 < len(rest) else ""
                    if next_tok == ":":
                        parsing_flags = False
                        field_tokens.append(tok)
                    else:
                        if tok not in flags:
                            flags.append(tok)
                else:
                    parsing_flags = False
                    field_tokens.append(tok)
            afields, sref, uses_w = _parse_field_tokens(field_tokens, structs_by_name)
            if uses_w:
                prog.uses_u128 = True
            prog.accounts.append(
                RootbitAccount(
                    name=aname,
                    file=relpath,
                    line=line_no,
                    flags=flags,
                    fields=afields,
                    struct_ref=sref,
                    raw_line=raw.strip(),
                )
            )
            continue

        if head == "callee":
            cm = _CALLEE_DECL_RE.match(stripped)
            if cm:
                prog.callees.append(
                    RootbitCallee(
                        name=cm.group(1),
                        address=cm.group(2),
                        file=relpath,
                        line=line_no,
                        raw_line=raw.strip(),
                    )
                )
            else:
                prog.parse_errors.append(f"line {line_no}: malformed callee declaration")
            continue

        if head == "pda":
            pm = _PDA_DECL_RE.match(stripped)
            if pm:
                acct_name = pm.group(1)
                seed_expr = pm.group(2).strip()
                prog.pdas.append(
                    RootbitPda(
                        account=acct_name,
                        seeds=_parse_bracket_list(seed_expr),
                        raw_expr=seed_expr,
                        file=relpath,
                        line=line_no,
                    )
                )
            else:
                prog.parse_errors.append(f"line {line_no}: malformed pda declaration")
            continue

        if head == "fn":
            fm_in = _FN_INLINE_RE.match(stripped)
            if fm_in:
                params = [p.strip() for p in fm_in.group(2).split(",") if p.strip()]
                prog.functions.append(
                    RootbitFn(
                        name=fm_in.group(1),
                        params=params,
                        body_lines=[fm_in.group(3).strip()],
                        is_multiline=False,
                        file=relpath,
                        line=line_no,
                        end_line=line_no,
                        raw_line=raw.strip(),
                    )
                )
                continue
            fm_ml = _FN_MULTILINE_RE.match(stripped)
            if fm_ml:
                params = [p.strip() for p in fm_ml.group(2).split(",") if p.strip()]
                in_multiline_fn = RootbitFn(
                    name=fm_ml.group(1),
                    params=params,
                    body_lines=[],
                    is_multiline=True,
                    file=relpath,
                    line=line_no,
                    end_line=line_no,
                    raw_line=raw.strip(),
                )
                continue
            prog.parse_errors.append(f"line {line_no}: malformed fn declaration")
            continue

        if head in ("invariant", "ensures", "prove"):
            expr = stripped[len(head) :].strip()
            prog.contracts.append(
                RootbitContract(
                    kind=head,
                    expr=expr,
                    file=relpath,
                    line=line_no,
                    raw_line=raw.strip(),
                )
            )
            continue

        if head == "require":
            prog.requires.append(
                _parse_require(stripped[7:], relpath, line_no, raw.strip(), errors_by_name)
            )
            continue

        if head == "if":
            prog.has_branches = True
            prog.if_conditions.append((line_no, stripped[2:].strip()))
            continue

        if head in ("else", "end"):
            if head == "else":
                prog.has_branches = True
            continue

        if head == "for" and _FOR_LOOP_RE.match(stripped):
            prog.has_loops = True
            continue

        if head == "done":
            prog.has_loops = True
            continue

        if head == "accept":
            prog.has_accept = True
            continue

        # Standard call statements: invoke, transfer_checked, transfer_fee_checked,
        # mint_to_checked, burn_checked, create, init, close
        cm_call = _STD_CALL_RE.match(stripped)
        if cm_call:
            inv, cls = _parse_call_stmt(
                cm_call.group(1), cm_call.group(2), relpath, line_no, raw.strip()
            )
            if inv is not None:
                prog.invokes.append(inv)
            if cls is not None:
                prog.closes.append(cls)
            continue

        # let / var bindings
        lm = _LET_VAR_RE.match(stripped)
        if lm:
            decl_type = lm.group(3)
            if decl_type == "u128":
                prog.uses_u128 = True
            prog.assigns.append(
                RootbitAssign(
                    kind=lm.group(1),
                    target=lm.group(2),
                    expr=lm.group(4).strip(),
                    declared_type=decl_type,
                    file=relpath,
                    line=line_no,
                    raw_line=raw.strip(),
                )
            )
            continue

        # Assignments (`acct.field = expr`, `acct.arr[i] = expr`, `local = expr`)
        am = _ASSIGN_RE.match(stripped)
        if am:
            prog.assigns.append(
                RootbitAssign(
                    kind="assign",
                    target=am.group(1).strip(),
                    expr=am.group(2).strip(),
                    declared_type=None,
                    file=relpath,
                    line=line_no,
                    raw_line=raw.strip(),
                )
            )
            continue

    if in_multiline_fn is not None:
        prog.functions.append(in_multiline_fn)
        prog.parse_errors.append(
            f"line {in_multiline_fn.line}: unterminated multiline fn `{in_multiline_fn.name}`"
        )

    prog.uses_checked_math_helpers = sorted(helpers_seen)
    return prog


def _is_vendor_root_path(relpath: str) -> bool:
    parts = PurePosixPath(relpath).parts
    return "vendor" in parts and relpath.endswith(".root")


def parse_rootbit_ir(
    rootbit_files: Dict[str, str],
    rootbit_manifests: Optional[Dict[str, str]] = None,
) -> RootbitIR:
    """Parse Rootbit `.root` sources and `Rootbit.json` / `Rootbit.lock` manifests into `RootbitIR`."""
    manifests = dict(rootbit_manifests or {})
    ir = RootbitIR(
        files=dict(rootbit_files),
        manifests=manifests,
        toolchain=check_rootbit_toolchain(),
    )

    # Parse manifests (Rootbit.json and Rootbit.lock)
    for relpath, content in sorted(manifests.items()):
        name = PurePosixPath(relpath).name
        if name == "Rootbit.json":
            try:
                parsed = json.loads(content)
                if isinstance(parsed, dict) and not ir.project_manifest:
                    ir.project_manifest = parsed
            except json.JSONDecodeError:
                pass
        elif name == "Rootbit.lock":
            try:
                parsed = json.loads(content)
                if isinstance(parsed, dict):
                    ir.lockfiles[relpath] = parsed
                    for pkg_name, digest in parsed.items():
                        if isinstance(pkg_name, str) and isinstance(digest, str):
                            ir.lockfile_entries[pkg_name] = digest
                else:
                    ir.lockfile_errors[relpath] = "Rootbit.lock root JSON value must be an object"
            except json.JSONDecodeError as exc:
                ir.lockfile_errors[relpath] = f"Invalid JSON in Rootbit.lock: {exc}"

    # Compute SHA-256 digests for all vendored `.root` files (may appear in either dict)
    combined_vendor: Dict[str, str] = {}
    for relpath, content in manifests.items():
        if _is_vendor_root_path(relpath):
            combined_vendor[relpath] = content
    for relpath, content in rootbit_files.items():
        if _is_vendor_root_path(relpath):
            combined_vendor[relpath] = content
    for relpath, content in sorted(combined_vendor.items()):
        ir.vendor_file_hashes[relpath] = hashlib.sha256(content.encode("utf-8")).hexdigest()

    # Parse every `.root` source file
    for relpath, source in sorted(rootbit_files.items()):
        ir.programs.append(_parse_single_program(relpath, source))

    return ir
