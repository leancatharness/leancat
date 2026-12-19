"""Inline `/// @leancat` Rust contract parser, alignment checker, and Lean 4 spec compiler."""
from __future__ import annotations

import re
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat.analyze.detectors import (
    ARITH_BINOP_RE,
    AUTHORITY_FIELD_NAMES,
    AuditFinding,
    EvidenceRef,
    has_tail_return_expr,
    is_authority_strictly_bound,
)
from leancat.analyze.rust_parser import (
    AccountField,
    AccountsStruct,
    FunctionItem,
    ProgramIR,
    StateStruct,
)

LEAN4_RESERVED_IDENTS = frozenset({
    "open", "end", "match", "with", "from", "return", "def", "theorem", "lemma",
    "axiom", "structure", "inductive", "namespace", "section", "variable", "variables",
    "universe", "universes", "import", "export", "private", "protected", "public",
    "partial", "unsafe", "opaque", "noncomputable", "abbrev", "instance", "class",
    "where", "extends", "deriving", "let", "have", "show", "by", "in", "do", "if",
    "then", "else", "for", "while", "try", "catch", "finally", "fun", "forall",
    "exists", "Prop", "Type", "Sort", "true", "false", "sorry", "admit", "attribute",
    "set_option", "example", "mutual", "macro", "syntax", "elab", "notation",
    "local", "scoped", "include", "omit", "State", "Vault", "ProtocolState",
    "AuditMetrics", "SvmBoundaryMetrics", "U64_MAX", "U64_MOD",
})

_AUTH_STATE_FIELD_HINTS = frozenset(
    set(AUTHORITY_FIELD_NAMES)
    | {"manager", "pending_authority", "pending_owner", "pending_admin", "creator", "controller"}
)

_SIGNER_ACTOR_HINTS = frozenset({
    "signer",
    "authority",
    "caller",
    "owner",
    "admin",
    "user",
    "payer",
    "operator",
    "governor",
    "updater",
    "minter",
    "pauser",
    "manager",
    "sender",
    "actor",
    "creator",
    "controller",
})

_BALANCE_FIELD_HINTS = (
    "balance",
    "amount",
    "shares",
    "assets",
    "deposited",
    "staked",
    "supply",
    "reserve",
    "lamports",
    "liquidity",
)

_CLAUSE_START_RE = re.compile(
    r"^\s*///(?!/)[\t ]*@leancat[\t ]+(requires|ensures|invariant)[\t ]*\{(.*)$"
)
_TOTAL_CLAUSE_RE = re.compile(
    r"^\s*///(?!/)[\t ]*@leancat[\t ]+total(?:[\t ]*\{\s*\})?[\t ]*$"
)
_CONST_INT_RE = re.compile(
    r"\b(?:pub(?:\s*\([^)]*\))?\s+)?const\s+([A-Z_][A-Z0-9_]*)\s*:\s*"
    r"(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)\s*=\s*(\d[\d_]*)\s*;"
)
_ALIAS_RE = re.compile(
    r"\blet\s+(?:mut\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=;]+)?=\s*"
    r"&?(?:mut\s+)?ctx\.accounts\.([A-Za-z_][A-Za-z0-9_]*)\s*"
    r"(?:;|\.(?:as_mut|as_ref|deref|deref_mut)\s*\(\s*\)\s*;)"
)


@dataclass
class ContractClause:
    """Single inline `/// @leancat` contract clause."""

    kind: str  # "requires" | "ensures" | "invariant" | "total"
    expr: str
    file: str
    line: int
    raw: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class FunctionContract:
    """Parsed inline `@leancat` contract attached to a Rust function or `#[account]` struct."""

    target_name: str
    target_kind: str  # "instruction" | "function" | "state_struct"
    file: str
    line: int
    is_total: bool = False
    requires: List[ContractClause] = field(default_factory=list)
    ensures: List[ContractClause] = field(default_factory=list)
    invariants: List[ContractClause] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "target_name": self.target_name,
            "target_kind": self.target_kind,
            "file": self.file,
            "line": self.line,
            "is_total": self.is_total,
            "requires": [asdict(c) for c in self.requires],
            "ensures": [asdict(c) for c in self.ensures],
            "invariants": [asdict(c) for c in self.invariants],
        }


def sanitize_lean_ident(name: str) -> str:
    """Sanitize an arbitrary target name into a safe, non-reserved Lean 4 identifier."""
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", (name or "").strip())
    if not cleaned or cleaned[0].isdigit() or cleaned in LEAN4_RESERVED_IDENTS:
        cleaned = f"fn_{cleaned}" if cleaned else "fn_contract"
    if cleaned in LEAN4_RESERVED_IDENTS:
        cleaned = f"{cleaned}_target"
    return cleaned


def _snippet(files: Dict[str, str], relpath: str, line: int) -> str:
    text = files.get(relpath, "")
    lines = text.splitlines()
    if 1 <= line <= len(lines):
        return lines[line - 1].strip()
    return ""


def _collapse_ws(text: str) -> str:
    return " ".join(text.split())


def _is_doc_comment_line(stripped: str) -> bool:
    return stripped.startswith("///") and not stripped.startswith("////")


def _find_state_struct_decl_line(lines: Sequence[str], st: StateStruct) -> int:
    """Return the 1-based line of `struct <Name>` inside a StateStruct's line span."""
    pat = re.compile(rf"\bstruct\s+{re.escape(st.name)}\b")
    lo = max(1, st.start_line)
    hi = min(len(lines), max(st.end_line, lo))
    for line_no in range(lo, hi + 1):
        if pat.search(lines[line_no - 1]):
            return line_no
    return st.start_line


def _collect_preceding_doc_lines(lines: Sequence[str], decl_line: int) -> List[Tuple[int, str]]:
    """Walk backwards from `decl_line` through contiguous `///` comments, `#[...]` attrs, and blank lines.

    Returns `(1_based_line_no, raw_line)` tuples in top-to-bottom source order.
    """
    collected: List[Tuple[int, str]] = []
    idx = decl_line - 2  # 0-based index immediately before decl_line
    while idx >= 0:
        raw = lines[idx]
        stripped = raw.strip()
        if not stripped:
            idx -= 1
            continue
        if _is_doc_comment_line(stripped):
            collected.append((idx + 1, raw))
            idx -= 1
            continue
        if stripped.startswith("#["):
            idx -= 1
            continue
        # Multi-line #[...] attribute ending on this line
        if stripped.endswith("]"):
            bracket_balance = stripped.count("]") - stripped.count("[")
            scan = idx - 1
            found_attr_start = False
            while scan >= 0 and bracket_balance > 0:
                sline = lines[scan].strip()
                bracket_balance += sline.count("]") - sline.count("[")
                if bracket_balance <= 0 and sline.startswith("#["):
                    found_attr_start = True
                    break
                scan -= 1
            if found_attr_start:
                idx = scan - 1
                continue
        break
    collected.reverse()
    return collected


def _parse_doc_clauses(
    relpath: str, doc_lines: Sequence[Tuple[int, str]]
) -> Tuple[bool, List[ContractClause], List[ContractClause], List[ContractClause]]:
    """Parse `@leancat` directives from ordered `(line_no, raw_line)` doc comment lines."""
    is_total = False
    requires: List[ContractClause] = []
    ensures: List[ContractClause] = []
    invariants: List[ContractClause] = []

    i = 0
    n = len(doc_lines)
    while i < n:
        line_no, raw_line = doc_lines[i]
        if _TOTAL_CLAUSE_RE.match(raw_line):
            is_total = True
            i += 1
            continue

        m = _CLAUSE_START_RE.match(raw_line)
        if not m:
            i += 1
            continue

        kind = m.group(1)
        rest = m.group(2)
        depth = 1
        expr_chars: List[str] = []
        raw_parts = [raw_line.strip()]
        closed = False

        def _consume(segment: str) -> bool:
            nonlocal depth
            for ch in segment:
                if ch == "{":
                    depth += 1
                    expr_chars.append(ch)
                elif ch == "}":
                    depth -= 1
                    if depth == 0:
                        return True
                    expr_chars.append(ch)
                else:
                    expr_chars.append(ch)
            return False

        closed = _consume(rest)
        j = i + 1
        while not closed and j < n:
            next_no, next_raw = doc_lines[j]
            if next_no != doc_lines[j - 1][0] + 1:
                break
            next_stripped = next_raw.strip()
            if not _is_doc_comment_line(next_stripped):
                break
            raw_parts.append(next_stripped)
            expr_chars.append(" ")
            closed = _consume(next_stripped[3:])
            j += 1

        if closed:
            expr = _collapse_ws("".join(expr_chars))
            if expr:
                clause = ContractClause(
                    kind=kind,
                    expr=expr,
                    file=relpath,
                    line=line_no,
                    raw=" ".join(raw_parts),
                )
                if kind == "requires":
                    requires.append(clause)
                elif kind == "ensures":
                    ensures.append(clause)
                elif kind == "invariant":
                    invariants.append(clause)
            i = j
        else:
            i += 1

    return is_total, requires, ensures, invariants


def parse_leancat_contracts(ir: ProgramIR) -> List[FunctionContract]:
    """Scan `ir.files` for inline `/// @leancat` contracts preceding functions and `#[account]` structs."""
    contracts: List[FunctionContract] = []
    file_lines_cache: Dict[str, List[str]] = {
        relpath: source.splitlines() for relpath, source in ir.files.items()
    }

    for fn in ir.functions:
        lines = file_lines_cache.get(fn.file)
        if not lines:
            continue
        doc_lines = _collect_preceding_doc_lines(lines, fn.start_line)
        if not doc_lines:
            continue
        is_total, reqs, enss, invs = _parse_doc_clauses(fn.file, doc_lines)
        if is_total or reqs or enss or invs:
            contracts.append(
                FunctionContract(
                    target_name=fn.name,
                    target_kind="instruction" if fn.is_instruction else "function",
                    file=fn.file,
                    line=fn.start_line,
                    is_total=is_total,
                    requires=reqs,
                    ensures=enss,
                    invariants=invs,
                )
            )

    for st in ir.state_structs.values():
        lines = file_lines_cache.get(st.file)
        if not lines:
            continue
        decl_line = _find_state_struct_decl_line(lines, st)
        doc_lines = _collect_preceding_doc_lines(lines, decl_line)
        if not doc_lines:
            continue
        is_total, reqs, enss, invs = _parse_doc_clauses(st.file, doc_lines)
        if is_total or reqs or enss or invs:
            contracts.append(
                FunctionContract(
                    target_name=st.name,
                    target_kind="state_struct",
                    file=st.file,
                    line=st.start_line,
                    is_total=is_total,
                    requires=reqs,
                    ensures=enss,
                    invariants=invs,
                )
            )

    contracts.sort(key=lambda c: (c.file, c.line, c.target_name))
    return contracts


def _find_function_for_contract(ir: ProgramIR, contract: FunctionContract) -> Optional[FunctionItem]:
    if contract.target_kind == "state_struct":
        return None
    for fn in ir.functions:
        if fn.file == contract.file and fn.name == contract.target_name and fn.start_line == contract.line:
            return fn
    for fn in ir.functions:
        if fn.file == contract.file and fn.name == contract.target_name:
            return fn
    return None


def _strip_account_token(token: str) -> str:
    t = token.strip()
    while t.startswith("(") and t.endswith(")"):
        t = t[1:-1].strip()
    t = re.sub(r"^ctx\.accounts\.", "", t)
    t = re.sub(r"\.key\s*\(\s*\)$", "", t)
    t = re.sub(r"\.(?:key|pubkey)$", "", t)
    return t.strip()


def _extract_auth_relations(
    clauses: Sequence[ContractClause],
    struct: Optional[AccountsStruct] = None,
    ir: Optional[ProgramIR] = None,
) -> List[Tuple[str, str, str, ContractClause]]:
    """Extract `(actor_name, acc_name, auth_field, clause)` tuples from authority equality clauses.

    Also supports standalone `is_signer(...)` / `.is_signer` requirements using `acc_name=""`, `auth_field=""`.
    """
    struct_field_names = {f.name for f in struct.fields} if struct else set()
    state_pubkey_fields = set()
    if ir is not None:
        for st in ir.state_structs.values():
            for sf in st.fields:
                if "Pubkey" in sf.raw_type:
                    state_pubkey_fields.add(sf.name)

    relations: List[Tuple[str, str, str, ContractClause]] = []
    for clause in clauses:
        parts = re.split(r"&&|\band\b", clause.expr)
        for raw_part in parts:
            part = raw_part.strip()
            if not part or "!=" in part:
                continue
            eq_m = re.search(r"(?<![!<>=])==(?!=)", part)
            if eq_m:
                lhs = _strip_account_token(part[: eq_m.start()])
                rhs = _strip_account_token(part[eq_m.end() :])
                pair: Optional[Tuple[str, str, str]] = None
                dotted_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)'?\.([A-Za-z_][A-Za-z0-9_]*)$")
                ident_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)$")

                m_r = dotted_re.match(rhs)
                m_l = ident_re.match(lhs)
                if m_l and m_r:
                    actor, acc, fld = m_l.group(1), m_r.group(1), m_r.group(2)
                    if (fld.lower() in _AUTH_STATE_FIELD_HINTS or fld in state_pubkey_fields) and (
                        actor.lower() in _SIGNER_ACTOR_HINTS or actor in struct_field_names
                    ):
                        pair = (actor, acc, fld)
                else:
                    m_l2 = dotted_re.match(lhs)
                    m_r2 = ident_re.match(rhs)
                    if m_l2 and m_r2:
                        actor, acc, fld = m_r2.group(1), m_l2.group(1), m_l2.group(2)
                        if (fld.lower() in _AUTH_STATE_FIELD_HINTS or fld in state_pubkey_fields) and (
                            actor.lower() in _SIGNER_ACTOR_HINTS or actor in struct_field_names
                        ):
                            pair = (actor, acc, fld)

                if pair is not None:
                    relations.append((pair[0], pair[1], pair[2], clause))
                    continue

            # Standalone signer requirement e.g. `is_signer(authority)` or `authority.is_signer`
            sig_m = re.search(
                r"\bis_signer\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)|\b([A-Za-z_][A-Za-z0-9_]*)\.is_signer\b",
                part,
            )
            if sig_m:
                actor = sig_m.group(1) or sig_m.group(2) or "signer"
                relations.append((actor, "", "", clause))

    return relations


def _resolve_target_account_field(
    ir: ProgramIR,
    struct: AccountsStruct,
    acc_name: str,
    auth_field: str,
    body: str,
) -> Optional[AccountField]:
    # 1. Exact field name match
    for f in struct.fields:
        if f.name == acc_name:
            return f

    # 2. Local variable alias in handler body (e.g. `let cfg = &mut ctx.accounts.config;`)
    aliases: Dict[str, str] = {}
    for m in _ALIAS_RE.finditer(body):
        aliases[m.group(1)] = m.group(2)
    if acc_name in aliases:
        target = aliases[acc_name]
        for f in struct.fields:
            if f.name == target:
                return f

    # 3. Inner state struct name match (case-insensitive)
    acc_lower = acc_name.lower()
    for f in struct.fields:
        if f.inner_type and f.inner_type.lower() == acc_lower:
            return f

    # 4. Any Account field whose StateStruct contains `auth_field`
    for f in struct.fields:
        st = ir.state_structs.get(f.inner_type or "")
        if st and any(sf.name == auth_field for sf in st.fields):
            return f

    # 5. Any Account field whose StateStruct has any authority Pubkey field
    for f in struct.fields:
        st = ir.state_structs.get(f.inner_type or "")
        if st and any(sf.name.lower() in _AUTH_STATE_FIELD_HINTS and "Pubkey" in sf.raw_type for sf in st.fields):
            return f

    return None


def _check_auth_alignment(
    ir: ProgramIR,
    fn: FunctionItem,
    struct: AccountsStruct,
    relations: Sequence[Tuple[str, str, str, ContractClause]],
) -> Tuple[bool, bool, Optional[ContractClause]]:
    """Return `(has_signer, all_relations_bound, first_violated_clause)`."""
    has_signer = any(f.is_signer for f in struct.fields) or bool(re.search(r"\.is_signer\b", fn.masked_body))
    if not has_signer:
        return False, False, (relations[0][3] if relations else None)

    for _actor, acc_name, auth_field, clause in relations:
        if not acc_name and not auth_field:
            # Standalone is_signer requirement already satisfied by has_signer
            continue
        target_field = _resolve_target_account_field(ir, struct, acc_name, auth_field, fn.masked_body)
        if target_field is None:
            return True, False, clause

        st = ir.state_structs.get(target_field.inner_type or "")
        if st is not None:
            state_field_names = {sf.name for sf in st.fields}
            if auth_field in state_field_names:
                candidate_auths = [auth_field]
            else:
                state_auths = [
                    sf.name
                    for sf in st.fields
                    if sf.name.lower() in _AUTH_STATE_FIELD_HINTS and "Pubkey" in sf.raw_type
                ]
                candidate_auths = list(dict.fromkeys([auth_field] + state_auths))
        else:
            candidate_auths = [auth_field]

        if not is_authority_strictly_bound(struct, target_field, candidate_auths, fn.masked_body):
            return True, False, clause

    return True, True, None


def _parse_int_lit(raw: str) -> int:
    return int(raw.replace("_", ""))


def _extract_contract_bounds_with_clause(
    clauses: Sequence[ContractClause],
) -> Optional[Tuple[int, int, ContractClause]]:
    """Extract an inclusive numeric range `(lo, hi, clause)` from contract clauses."""
    lower_bounds: Dict[str, Tuple[int, ContractClause]] = {}
    upper_bounds: Dict[str, Tuple[int, ContractClause]] = {}

    var_pat = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
    num_pat = r"\d[\d_]*"

    for clause in clauses:
        expr = clause.expr

        # 1. Range contains syntax: (1..=100).contains(...)
        cm = re.search(rf"\(\s*({num_pat})\s*\.\.=\s*({num_pat})\s*\)\.contains\b", expr)
        if cm:
            return _parse_int_lit(cm.group(1)), _parse_int_lit(cm.group(2)), clause

        # 2. Chained inequality: 1 <= cfg'.limit <= 100
        ch1 = re.search(rf"(?<![A-Za-z0-9_.])({num_pat})\s*<=\s*({var_pat})\s*<=\s*({num_pat})(?![A-Za-z0-9_.])", expr)
        if ch1:
            return _parse_int_lit(ch1.group(1)), _parse_int_lit(ch1.group(3)), clause

        ch2 = re.search(rf"(?<![A-Za-z0-9_.])({num_pat})\s*>=\s*({var_pat})\s*>=\s*({num_pat})(?![A-Za-z0-9_.])", expr)
        if ch2:
            return _parse_int_lit(ch2.group(3)), _parse_int_lit(ch2.group(1)), clause

        # 3. Individual lower/upper inequalities
        for m in re.finditer(rf"({var_pat})\s*>=\s*({num_pat})(?![A-Za-z0-9_.])", expr):
            lower_bounds.setdefault(m.group(1), (_parse_int_lit(m.group(2)), clause))
        for m in re.finditer(rf"(?<![A-Za-z0-9_.])({num_pat})\s*<=\s*({var_pat})", expr):
            lower_bounds.setdefault(m.group(2), (_parse_int_lit(m.group(1)), clause))
        for m in re.finditer(rf"({var_pat})\s*(?<![<>=!])>(?!=)\s*({num_pat})(?![A-Za-z0-9_.])", expr):
            lower_bounds.setdefault(m.group(1), (_parse_int_lit(m.group(2)) + 1, clause))
        for m in re.finditer(rf"(?<![A-Za-z0-9_.])({num_pat})\s*(?<![<>=!])<(?!=)\s*({var_pat})", expr):
            lower_bounds.setdefault(m.group(2), (_parse_int_lit(m.group(1)) + 1, clause))

        for m in re.finditer(rf"({var_pat})\s*<=\s*({num_pat})(?![A-Za-z0-9_.])", expr):
            upper_bounds.setdefault(m.group(1), (_parse_int_lit(m.group(2)), clause))
        for m in re.finditer(rf"(?<![A-Za-z0-9_.])({num_pat})\s*>=\s*({var_pat})", expr):
            upper_bounds.setdefault(m.group(2), (_parse_int_lit(m.group(1)), clause))
        for m in re.finditer(rf"({var_pat})\s*(?<![<>=!])<(?!=)\s*({num_pat})(?![A-Za-z0-9_.])", expr):
            upper_bounds.setdefault(m.group(1), (_parse_int_lit(m.group(2)) - 1, clause))
        for m in re.finditer(rf"(?<![A-Za-z0-9_.])({num_pat})\s*(?<![<>=!])>(?!=)\s*({var_pat})", expr):
            upper_bounds.setdefault(m.group(2), (_parse_int_lit(m.group(1)) - 1, clause))

    for var, (lo, lo_clause) in lower_bounds.items():
        if var in upper_bounds:
            hi, _hi_clause = upper_bounds[var]
            return lo, hi, lo_clause

    # Fallback: match by leaf field name if e.g. `cfg'.limit >= 1` and `limit <= 100`
    upper_by_leaf: Dict[str, int] = {v.rsplit(".", 1)[-1]: hi for v, (hi, _) in upper_bounds.items()}
    for var, (lo, lo_clause) in lower_bounds.items():
        leaf = var.rsplit(".", 1)[-1]
        if leaf in upper_by_leaf:
            return lo, upper_by_leaf[leaf], lo_clause

    return None


def _file_int_constants(ir: ProgramIR, relpath: str) -> Dict[str, int]:
    masked = ir.masked_files.get(relpath, "")
    consts: Dict[str, int] = {}
    for m in _CONST_INT_RE.finditer(masked):
        consts[m.group(1)] = _parse_int_lit(m.group(2))
    return consts


def _substitute_int_consts(text: str, consts: Dict[str, int]) -> str:
    if not consts:
        return text
    out = text
    for name, val in consts.items():
        out = re.sub(rf"\b{re.escape(name)}\b", str(val), out)
    return out


def _extract_balanced_call_args(text: str, macro_name: str) -> List[str]:
    results: List[str] = []
    for m in re.finditer(rf"\b{re.escape(macro_name)}!\s*\(", text):
        open_idx = m.end() - 1
        depth = 0
        for idx in range(open_idx, len(text)):
            ch = text[idx]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    results.append(text[open_idx + 1 : idx])
                    break
    return results


def _extract_rust_range_bounds(
    ir: ProgramIR, fn: FunctionItem, struct: Optional[AccountsStruct]
) -> Optional[Tuple[int, int]]:
    """Extract enforced inclusive numeric range `(lo, hi)` from a Rust handler + Anchor constraints."""
    consts = _file_int_constants(ir, fn.file)
    body = _substitute_int_consts(fn.masked_body, consts)
    constraints_blob = ""
    if struct is not None:
        constraints_blob = _substitute_int_consts(
            "\n".join(c for f in struct.fields for c in f.constraints),
            consts,
        )

    # 1. Explicit inclusive range `.contains(...)` (either in require! or negated in if { return Err })
    for src in (body, constraints_blob):
        rm = re.search(r"\(\s*(\d[\d_]*)\s*\.\.=\s*(\d[\d_]*)\s*\)\.contains\b", src)
        if rm:
            return _parse_int_lit(rm.group(1)), _parse_int_lit(rm.group(2))

    lower_bounds: Dict[str, int] = {}
    upper_bounds: Dict[str, int] = {}
    var_pat = r"[A-Za-z_][A-Za-z0-9_.]*"
    num_pat = r"\d[\d_]*"

    # 2. Positive assertions: require!(...), assert!(...), struct constraint = ...
    positive_segments: List[str] = []
    positive_segments.extend(_extract_balanced_call_args(body, "require"))
    positive_segments.extend(_extract_balanced_call_args(body, "assert"))
    if constraints_blob:
        positive_segments.append(constraints_blob)

    for seg in positive_segments:
        for m in re.finditer(rf"\b({var_pat})\s*>=\s*({num_pat})\b", seg):
            lower_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)))
        for m in re.finditer(rf"\b({num_pat})\s*<=\s*({var_pat})\b", seg):
            lower_bounds.setdefault(m.group(2), _parse_int_lit(m.group(1)))
        for m in re.finditer(rf"\b({var_pat})\s*(?<![<>=!])>(?!=)\s*({num_pat})\b", seg):
            lower_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)) + 1)
        for m in re.finditer(rf"\b({num_pat})\s*(?<![<>=!])<(?!=)\s*({var_pat})\b", seg):
            lower_bounds.setdefault(m.group(2), _parse_int_lit(m.group(1)) + 1)

        for m in re.finditer(rf"\b({var_pat})\s*<=\s*({num_pat})\b", seg):
            upper_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)))
        for m in re.finditer(rf"\b({num_pat})\s*>=\s*({var_pat})\b", seg):
            upper_bounds.setdefault(m.group(2), _parse_int_lit(m.group(1)))
        for m in re.finditer(rf"\b({var_pat})\s*(?<![<>=!])<(?!=)\s*({num_pat})\b", seg):
            upper_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)) - 1)
        for m in re.finditer(rf"\b({num_pat})\s*(?<![<>=!])>(?!=)\s*({var_pat})\b", seg):
            upper_bounds.setdefault(m.group(2), _parse_int_lit(m.group(1)) - 1)

    # 3. Anchor require_gte! / require_lte! / require_gt! / require_lt!
    for seg in _extract_balanced_call_args(body, "require_gte"):
        m = re.match(rf"\s*({var_pat})\s*,\s*({num_pat})\b", seg)
        if m:
            lower_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)))
    for seg in _extract_balanced_call_args(body, "require_gt"):
        m = re.match(rf"\s*({var_pat})\s*,\s*({num_pat})\b", seg)
        if m:
            lower_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)) + 1)
    for seg in _extract_balanced_call_args(body, "require_lte"):
        m = re.match(rf"\s*({var_pat})\s*,\s*({num_pat})\b", seg)
        if m:
            upper_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)))
    for seg in _extract_balanced_call_args(body, "require_lt"):
        m = re.match(rf"\s*({var_pat})\s*,\s*({num_pat})\b", seg)
        if m:
            upper_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)) - 1)

    # 4. Rejecting guards: `if x < lo || x > hi { return Err(...); }`
    for im in re.finditer(r"\bif\b([^{]+)\{([^}]*)\}", body):
        cond, then_block = im.group(1), im.group(2)
        if not re.search(r"\b(?:Err\s*\(|err!\s*\()", then_block):
            continue
        for m in re.finditer(rf"\b({var_pat})\s*(?<![<>=!])<(?!=)\s*({num_pat})\b", cond):
            lower_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)))
        for m in re.finditer(rf"\b({num_pat})\s*(?<![<>=!])>(?!=)\s*({var_pat})\b", cond):
            lower_bounds.setdefault(m.group(2), _parse_int_lit(m.group(1)))
        for m in re.finditer(rf"\b({var_pat})\s*<=\s*({num_pat})\b", cond):
            lower_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)) + 1)
        for m in re.finditer(rf"\b({var_pat})\s*(?<![<>=!])>(?!=)\s*({num_pat})\b", cond):
            upper_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)))
        for m in re.finditer(rf"\b({num_pat})\s*(?<![<>=!])<(?!=)\s*({var_pat})\b", cond):
            upper_bounds.setdefault(m.group(2), _parse_int_lit(m.group(1)))
        for m in re.finditer(rf"\b({var_pat})\s*>=\s*({num_pat})\b", cond):
            upper_bounds.setdefault(m.group(1), _parse_int_lit(m.group(2)) - 1)

    for var, lo in lower_bounds.items():
        if var in upper_bounds:
            return lo, upper_bounds[var]
    return None


def _find_balance_sub_clause(clauses: Sequence[ContractClause]) -> Optional[ContractClause]:
    """Return the first `ensures` clause declaring a balance subtraction or no-underflow condition."""
    bal_alt = "|".join(_BALANCE_FIELD_HINTS)
    for clause in clauses:
        expr = clause.expr
        # e.g. `vault'.balance == vault.balance - amount`
        if re.search(
            r"(?<![!<>=])==(?!=)[^;]*\b[A-Za-z_][A-Za-z0-9_'.]*\s*-\s*[A-Za-z_][A-Za-z0-9_'.]*\b",
            expr,
        ):
            return clause
        # e.g. `vault'.balance + amount == vault.balance`
        if re.search(
            r"[A-Za-z_][A-Za-z0-9_]*'\.[A-Za-z0-9_]+\s*\+\s*[A-Za-z_][A-Za-z0-9_'.]*\s*(?<![!<>=])==(?!=)",
            expr,
        ):
            return clause
        # e.g. `amount <= vault.balance` or `vault.balance >= amount` (pre-state no-underflow)
        if re.search(
            rf"(?<![A-Za-z0-9_.'])[A-Za-z_][A-Za-z0-9_]*\s*<=\s*[A-Za-z_][A-Za-z0-9_]*\.(?:{bal_alt})\b",
            expr,
        ):
            return clause
        if re.search(
            rf"(?<![A-Za-z0-9_.'])[A-Za-z_][A-Za-z0-9_]*\.(?:{bal_alt})\s*>=\s*[A-Za-z_][A-Za-z0-9_]*(?![A-Za-z0-9_.'])",
            expr,
        ):
            return clause
    return None


def _has_subtraction_guard(body: str) -> bool:
    """Return True iff `body` enforces subtraction safety via `checked_sub` or a variable-vs-variable guard."""
    if re.search(r"\.checked_sub\s*\(", body):
        return True

    ident_expr = r"[A-Za-z_][A-Za-z0-9_.]*(?:\s*\(\s*\))?"

    # Check require!(a <= b, ...) / require!(b >= a, ...) comparing two non-literal expressions
    for seg in _extract_balanced_call_args(body, "require") + _extract_balanced_call_args(body, "assert"):
        if re.search(rf"\b{ident_expr}\s*(?:<=|>=)\s*{ident_expr}\b", seg):
            return True

    # Check require_gte!(balance, amount, ...) / require_lte!(amount, balance, ...)
    for macro in ("require_gte", "require_lte"):
        for seg in _extract_balanced_call_args(body, macro):
            if re.match(rf"\s*{ident_expr}\s*,\s*{ident_expr}\b", seg):
                return True

    # Check `if amount > vault.balance { return Err(...); }` or `if vault.balance < amount { return Err(...); }`
    for im in re.finditer(r"\bif\b([^{]+)\{([^}]*)\}", body):
        cond, then_block = im.group(1), im.group(2)
        if not re.search(r"\b(?:Err\s*\(|err!\s*\()", then_block):
            continue
        if re.search(rf"\b{ident_expr}\s*(?:<|>|<=|>=)\s*{ident_expr}\b", cond):
            return True

    return False


def _has_raw_unchecked_arithmetic(fn: FunctionItem) -> bool:
    """Return True if `fn.masked_body` contains raw unchecked arithmetic operators."""
    for mline in fn.masked_body.splitlines():
        cleaned = re.sub(r"->", "  ", mline)
        cleaned = re.sub(r"\.\.=?", "  ", cleaned)
        cleaned = re.sub(r"#\[[^\]]*\]", "", cleaned)
        if "checked_" in cleaned or "saturating_" in cleaned:
            continue
        match = ARITH_BINOP_RE.search(cleaned)
        if not match:
            continue
        lhs, op, rhs = match.group(1), match.group(2), match.group(3)
        if lhs in {"return", "let", "const", "type", "pub", "fn", "use", "mod", "if", "else", "match"}:
            continue
        if op == "-" and rhs.isdigit() and lhs in {"", "return"}:
            continue
        return True
    return False


def _is_vacuous_body(fn: FunctionItem) -> bool:
    body = fn.masked_body
    has_ok = bool(re.search(r"\bOk\s*\(", body)) or has_tail_return_expr(body)
    has_err = bool(re.search(r"\bErr\s*\(|err!\s*\(", body))
    has_req_false = bool(re.search(r"\brequire!\s*\(\s*false\b", body))
    inverted_range = False
    for rm in re.finditer(r"\(\s*(\d[\d_]*)\s*\.\.=\s*(\d[\d_]*)\s*\)\.contains\b", body):
        if _parse_int_lit(rm.group(1)) > _parse_int_lit(rm.group(2)):
            inverted_range = True
            break
    return (has_err and not has_ok) or has_req_false or inverted_range


def _has_unbounded_loop(fn: FunctionItem) -> bool:
    return bool(re.search(r"(?<!r#)\bwhile\b|(?<!r#)\bloop\s*\{", fn.masked_body))


def check_contract_alignment(
    ir: ProgramIR, contracts: Sequence[FunctionContract]
) -> List[AuditFinding]:
    """Verify Rust implementations align with declared inline `@leancat` contracts."""
    if not contracts:
        return []

    findings: List[AuditFinding] = []

    for contract in contracts:
        fn = _find_function_for_contract(ir, contract)
        if fn is None:
            continue

        struct = ir.accounts_structs.get(fn.context_struct or "") if fn.context_struct else None

        # CONTRACT-001: Declared authority/signer `requires` not enforced in Anchor Accounts + handler
        if struct is not None and contract.requires:
            auth_relations = _extract_auth_relations(contract.requires, struct=struct, ir=ir)
            if auth_relations:
                has_signer, all_bound, bad_clause = _check_auth_alignment(ir, fn, struct, auth_relations)
                if not has_signer or not all_bound:
                    clause = bad_clause or auth_relations[0][3]
                    reason = (
                        f"no `Signer<'info>` account or `.is_signer` check exists in `{struct.name}` / `{fn.name}`"
                        if not has_signer
                        else f"`{struct.name}` + `{fn.name}` lack strict `has_one` / equality authority binding"
                    )
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="CONTRACT-001",
                            title=f"Inline contract authority requirement violated in `{fn.name}`",
                            severity="high",
                            category="Inline Contract Violation / Access Control",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"`{fn.name}` declares `@leancat requires {{ {clause.expr} }}`, "
                                f"but {reason}."
                            ),
                            root_cause=(
                                f"The developer-specified authorization contract `{clause.expr}` is not enforced "
                                f"by Anchor `Signer<'info>` + `has_one` / `constraint` / runtime key equality checks."
                            ),
                            attack_scenario=(
                                f"An unauthorized caller can invoke `{fn.name}` in violation of the declared "
                                f"`@leancat requires` contract and mutate privileged state."
                            ),
                            recommendation=(
                                f"Add `Signer<'info>` and `has_one` / `constraint = <account>.<authority> == <signer>.key()` "
                                f"to `{struct.name}` (or `require_keys_eq!` in `{fn.name}`) so the implementation matches `{clause.expr}`."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale=(
                                "Patch authority enforcement in Rust, then machine-check the exact `@leancat` contract "
                                "and non-vacuous progress in Lean 4."
                            ),
                            evidence=[
                                EvidenceRef(clause.file, clause.line, _snippet(ir.files, clause.file, clause.line)),
                                EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line)),
                            ],
                        )
                    )

        # CONTRACT-002: Declared `ensures` numeric range bound or balance subtraction not enforced in Rust
        if contract.ensures:
            bound_info = _extract_contract_bounds_with_clause(contract.ensures)
            if bound_info is not None:
                c_lo, c_hi, b_clause = bound_info
                rust_bounds = _extract_rust_range_bounds(ir, fn, struct)
                range_satisfied = (
                    rust_bounds is not None
                    and rust_bounds[0] <= rust_bounds[1]
                    and rust_bounds[0] >= c_lo
                    and rust_bounds[1] <= c_hi
                )
                if not range_satisfied:
                    detail = (
                        f"handler enforces `[{rust_bounds[0]}, {rust_bounds[1]}]` instead of `[{c_lo}, {c_hi}]`"
                        if rust_bounds is not None
                        else f"handler `{fn.name}` has no corresponding inclusive range `require!` guard for `[{c_lo}, {c_hi}]`"
                    )
                    findings.append(
                        AuditFinding(
                            id="",
                            rule_id="CONTRACT-002",
                            title=f"Inline contract range postcondition unguarded in `{fn.name}`",
                            severity="high",
                            category="Inline Contract Violation / Invariant Enforcement",
                            confidence="high",
                            source="static_analyzer",
                            summary=(
                                f"`{fn.name}` declares `@leancat ensures {{ {b_clause.expr} }}`, but {detail}."
                            ),
                            root_cause=(
                                f"The Rust handler omits (or widens) the runtime range check required to guarantee "
                                f"the declared postcondition `[{c_lo}, {c_hi}]`."
                            ),
                            attack_scenario=(
                                f"A caller supplies an out-of-range value outside `[{c_lo}, {c_hi}]`, breaking the "
                                f"declared postcondition `{b_clause.expr}` and corrupting protocol parameters."
                            ),
                            recommendation=(
                                f"Add `require!(({c_lo}..={c_hi}).contains(&val), ErrorCode::OutOfBounds);` "
                                f"(or equivalent `>= {c_lo}` and `<= {c_hi}` checks) in `{fn.name}`."
                            ),
                            fv_recommendation="verify_in_lean",
                            fv_rationale=(
                                "Guard the range in Rust and formally prove post-state range preservation "
                                f"`{c_lo} ≤ v ≤ {c_hi}` in Lean 4."
                            ),
                            evidence=[
                                EvidenceRef(b_clause.file, b_clause.line, _snippet(ir.files, b_clause.file, b_clause.line)),
                                EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line)),
                            ],
                        )
                    )

            sub_clause = _find_balance_sub_clause(contract.ensures)
            if sub_clause is not None and not _has_subtraction_guard(fn.masked_body):
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="CONTRACT-002",
                        title=f"Inline contract subtraction / no-underflow postcondition unguarded in `{fn.name}`",
                        severity="high",
                        category="Inline Contract Violation / Arithmetic Safety",
                        confidence="high",
                        source="static_analyzer",
                        summary=(
                            f"`{fn.name}` declares `@leancat ensures {{ {sub_clause.expr} }}`, "
                            f"but the handler lacks `checked_sub` or an explicit `<=` / `>=` underflow guard."
                        ),
                        root_cause=(
                            "Without `checked_sub` or an explicit balance comparison guard, subtraction can "
                            "underflow or wrap in release builds and violate balance conservation."
                        ),
                        attack_scenario=(
                            f"An attacker invokes `{fn.name}` with an amount exceeding the available balance, "
                            f"triggering underflow wraparound or violating `{sub_clause.expr}`."
                        ),
                        recommendation=(
                            f"Use `.checked_sub(amount).ok_or(ErrorCode::InsufficientFunds)?` (and/or "
                            f"`require!(amount <= balance, ...)`) in `{fn.name}`."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale=(
                            "Replace raw subtraction with `checked_sub` in Rust, then prove exact subtraction "
                            "and non-underflow solvency in Lean 4."
                        ),
                        evidence=[
                            EvidenceRef(sub_clause.file, sub_clause.line, _snippet(ir.files, sub_clause.file, sub_clause.line)),
                            EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line)),
                        ],
                    )
                )

        # CONTRACT-003: Declared `@leancat total` violated by vacuous/deadlocked handler or unbounded loop
        if contract.is_total:
            vacuous = _is_vacuous_body(fn)
            unbounded_loop = _has_unbounded_loop(fn)
            if vacuous or unbounded_loop:
                reasons: List[str] = []
                if vacuous:
                    reasons.append("handler is vacuous/deadlocked (unreachable `Ok` path or `require!(false, ...)`)")
                if unbounded_loop:
                    reasons.append("handler contains an unbounded `while`/`loop` construct")
                reason_text = " and ".join(reasons)
                findings.append(
                    AuditFinding(
                        id="",
                        rule_id="CONTRACT-003",
                        title=f"Inline `@leancat total` liveness contract violated in `{fn.name}`",
                        severity="medium",
                        category="Inline Contract Violation / Liveness & Termination",
                        confidence="high",
                        source="static_analyzer",
                        summary=f"`{fn.name}` is annotated `@leancat total`, but {reason_text}.",
                        root_cause=(
                            "`@leancat total` promises terminating, non-vacuous execution for eligible inputs, "
                            "which is contradicted by unreachable success paths or unbounded loops."
                        ),
                        attack_scenario=(
                            f"Legitimate callers cannot complete `{fn.name}` (permanent deadlock or compute-unit "
                            f"exhaustion), while safety checks hold only vacuously."
                        ),
                        recommendation=(
                            f"Restore a reachable `Ok(())` return path and replace any unbounded `while`/`loop` "
                            f"in `{fn.name}` with a bounded loop or pagination cap."
                        ),
                        fv_recommendation="verify_in_lean",
                        fv_rationale=(
                            "Prove existential progress (non-vacuity) and terminating total execution in Lean 4."
                        ),
                        evidence=[
                            EvidenceRef(fn.file, fn.start_line, _snippet(ir.files, fn.file, fn.start_line)),
                        ],
                    )
                )

    return findings


def _build_lean_signature(
    fn_name: str,
    target_kind: str,
    is_total: bool,
    requires_exprs: Sequence[str],
    ensures_exprs: Sequence[str],
    invariant_exprs: Sequence[str],
) -> str:
    req_clean = [_collapse_ws(e) for e in requires_exprs if e.strip()]
    ens_clean = [_collapse_ws(e) for e in ensures_exprs if e.strip()]
    inv_clean = [_collapse_ws(e) for e in invariant_exprs if e.strip()]

    if target_kind == "state_struct" and inv_clean and not req_clean and not ens_clean:
        inv_str = " ∧ ".join(inv_clean)
        return f"theorem {fn_name}_invariant : {inv_str}"

    suffix = "_contract_total" if is_total else "_contract"
    post_parts = list(ens_clean) + list(inv_clean)

    if req_clean and post_parts:
        req_str = " ∧ ".join(req_clean)
        post_str = " ∧ ".join(post_parts)
        return f"theorem {fn_name}{suffix} : ({req_str}) → ({post_str})"
    if post_parts:
        post_str = " ∧ ".join(post_parts)
        return f"theorem {fn_name}{suffix} : {post_str}"
    if req_clean:
        req_str = " ∧ ".join(req_clean)
        return f"theorem {fn_name}{suffix} : ({req_str}) → True"
    if is_total:
        return f"theorem {fn_name}_total : ∃ res, {fn_name}Model = some res"
    return f"theorem {fn_name}_contract : True"


def compile_contract_to_lean_spec(
    contract: FunctionContract, ir: ProgramIR
) -> Dict[str, Any]:
    """Compile a parsed `FunctionContract` + `ProgramIR` context into a structured Lean 4 spec dict."""
    fn_name = sanitize_lean_ident(contract.target_name)
    requires_exprs = [c.expr for c in contract.requires]
    ensures_exprs = [c.expr for c in contract.ensures]
    invariant_exprs = [c.expr for c in contract.invariants]

    fn = _find_function_for_contract(ir, contract)
    struct = ir.accounts_structs.get(fn.context_struct or "") if (fn and fn.context_struct) else None

    auth_relations = _extract_auth_relations(contract.requires, struct=struct, ir=ir)
    has_auth_contract = bool(auth_relations)

    has_signer = False
    has_authority_binding = False
    if fn is not None and struct is not None:
        if has_auth_contract:
            has_signer, has_authority_binding, _ = _check_auth_alignment(ir, fn, struct, auth_relations)
        else:
            has_signer = any(f.is_signer for f in struct.fields) or bool(re.search(r"\.is_signer\b", fn.masked_body))
            if has_signer:
                for af in struct.fields:
                    st = ir.state_structs.get(af.inner_type or "")
                    if not st:
                        continue
                    auth_fields = [
                        sf.name
                        for sf in st.fields
                        if sf.name.lower() in _AUTH_STATE_FIELD_HINTS and "Pubkey" in sf.raw_type
                    ]
                    if auth_fields and is_authority_strictly_bound(struct, af, auth_fields, fn.masked_body):
                        has_authority_binding = True
                        break

    bound_info = (
        _extract_contract_bounds_with_clause(contract.ensures)
        or _extract_contract_bounds_with_clause(contract.invariants)
        or _extract_contract_bounds_with_clause(contract.requires)
    )
    bounds: Optional[Tuple[int, int]] = (bound_info[0], bound_info[1]) if bound_info is not None else None

    has_range_guard = False
    if bounds is not None and fn is not None:
        rust_bounds = _extract_rust_range_bounds(ir, fn, struct)
        has_range_guard = (
            rust_bounds is not None
            and rust_bounds[0] <= rust_bounds[1]
            and rust_bounds[0] >= bounds[0]
            and rust_bounds[1] <= bounds[1]
        )

    has_balance_sub = _find_balance_sub_clause(contract.ensures) is not None

    uses_checked_math = True
    vacuous = False
    has_unbounded_loop = False
    if fn is not None:
        raw_unchecked = _has_raw_unchecked_arithmetic(fn)
        if has_balance_sub:
            uses_checked_math = _has_subtraction_guard(fn.masked_body) and not raw_unchecked
        else:
            uses_checked_math = not raw_unchecked
        vacuous = _is_vacuous_body(fn)
        has_unbounded_loop = _has_unbounded_loop(fn)

    lean_signature = _build_lean_signature(
        fn_name=fn_name,
        target_kind=contract.target_kind,
        is_total=contract.is_total,
        requires_exprs=requires_exprs,
        ensures_exprs=ensures_exprs,
        invariant_exprs=invariant_exprs,
    )

    return {
        "kind": "inline_contract",
        "target_name": contract.target_name,
        "target_kind": contract.target_kind,
        "fn_name": fn_name,
        "file": contract.file,
        "line": contract.line,
        "is_total": contract.is_total,
        "requires_exprs": requires_exprs,
        "ensures_exprs": ensures_exprs,
        "invariant_exprs": invariant_exprs,
        "has_auth_contract": has_auth_contract,
        "has_signer": has_signer,
        "has_authority_binding": has_authority_binding,
        "bounds": bounds,
        "has_range_guard": has_range_guard,
        "has_balance_sub": has_balance_sub,
        "uses_checked_math": uses_checked_math,
        "vacuous": vacuous,
        "has_unbounded_loop": has_unbounded_loop,
        "lean_signature": lean_signature,
    }
