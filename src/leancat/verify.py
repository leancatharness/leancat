"""Dynamic Lean 4 verification engine + legacy pinned fixture checker."""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from leancat.analyze.lean_parser import mask_lean_code
from leancat.common import ROOT, digest, sanitized_lean_env, write_text_nosymlink
from leancat.harness import _matches_only_filter
from leancat.propose import LEAN4_RESERVED_IDENTS, verify_fv_approval
from leancat.rattle_verify import RATTLE_TEMPLATES, synthesize_rattle_lean_model
from leancat.rootbit_verify import ROOTBIT_TEMPLATES, synthesize_rootbit_lean_model
from leancat.verdict import classify_verdict, render_verdict_axioms, write_verdict_axioms

_VALID_LEAN_FN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def _validate_lean_fn_name(raw: Any, default: str) -> str:
    name = default if raw is None else str(raw)
    if not _VALID_LEAN_FN_RE.match(name) or name in LEAN4_RESERVED_IDENTS:
        raise ValueError(f"invalid Lean identifier in model_spec.fn_name: {name!r}")
    return name

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4-nightly:nightly-2026-11-17"

# Legacy built-in synthetic fixture hashes (preserved for backward compatibility)
SOURCE_SPECS = {
    "vault": "ea9749455cda64e2f97da0917daecebc8465b6e8e524c938d35e095df5480b47",
    "queue": "bdcfcbea396f09ae1e98c1b9138779c2b6a2dd9e11a65e254064834d12479af3",
}
MODELS = {
    "vault": ("examples/vault/Vault.lean", "bec630983e229e7ce316dbab209b0ac439012c3a35ee6e983bfc759247ecafd5"),
    "queue": ("examples/queue/Queue.lean", "32e2bac9d20c563c50f4403d259afd8ac46c4aa10ae4042ef2093934953ced19"),
}
FIXTURES = {
    "2057428597569facd7a4d11f0f4f0221faa9a5fae5a60a8ea25473942190ee78": ("vault", (
        ("LeanCat.baseline_only_owner", "authorization_holds_vacuously"),
        ("LeanCat.baseline_missing_progress", "eligible_withdrawal_is_not_available"),
    )),
    "b435604d1d6ff903f66877f5debe9f0d30b87775a63f0c61a82948dd8cabe773": ("vault", (
        ("LeanCat.revised_only_owner", "only_owner_can_withdraw"),
        ("LeanCat.revised_eligible_withdraws", "eligible_withdrawal_succeeds_with_correct_balance"),
    )),
    "4bd11b114830b74bc8f6d75da9f218b10d82d9aeb5805eef9abeca8730059c17": ("queue", (
        ("LeanCat.optional_some_schedule", "some_schedule_finishes"),
        ("LeanCat.optional_not_every_schedule", "bounded_completion_not_guaranteed"),
        ("LeanCat.queue_only_released", "only_released_jobs_can_finish"),
    )),
    "2003c100bf753ce60a3b13443ab0c738aed1a6113cb70a0e78cfac7d3000920e": ("queue", (
        ("LeanCat.required_every_schedule", "every_schedule_finishes_by_deadline"),
        ("LeanCat.queue_only_released", "only_released_jobs_can_finish"),
    )),
}


def find_lean_command() -> Tuple[List[str], str]:
    """Locate a preinstalled Lean 4 toolchain via elan or PATH without downloading."""
    env_path = os.environ.get("PATH", "")
    elan_bin = Path.home() / ".elan" / "bin"
    search_path = f"{elan_bin}:{env_path}" if elan_bin.is_dir() else env_path
    elan = shutil.which("elan", path=search_path)
    toolchain_file = ROOT / "lean-toolchain"
    pinned = (
        toolchain_file.read_text(encoding="utf-8").strip()
        if toolchain_file.is_file()
        else DEFAULT_LEAN_TOOLCHAIN
    ) or DEFAULT_LEAN_TOOLCHAIN

    if elan and pinned:
        listed = subprocess.run(
            [elan, "toolchain", "list"],
            env=sanitized_lean_env(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        if listed.returncode == 0:
            installed = {line.split()[0] for line in listed.stdout.splitlines() if line.strip()}
            if pinned in installed:
                return [elan, "run", pinned, "lean", "-DwarningAsError=true"], pinned

    lean = shutil.which("lean", path=search_path)
    if lean:
        ver = subprocess.run(
            [lean, "--version"],
            env=sanitized_lean_env(),
            capture_output=True,
            text=True,
            timeout=15,
        )
        label = ver.stdout.splitlines()[0].strip() if ver.returncode == 0 and ver.stdout else "lean"
        return [lean, "-DwarningAsError=true"], label

    raise ValueError(
        f"Lean 4 toolchain not found (expected {pinned or 'lean'} via elan or PATH)."
    )


def parse_axiom_output(stdout: str) -> Dict[str, List[str]]:
    reports: Dict[str, List[str]] = {}
    for match in re.finditer(
        r"^'([A-Za-z0-9_.]+)' depends on axioms:\s*\[([^\]]*)\]\s*$",
        stdout,
        re.MULTILINE,
    ):
        reports[match.group(1)] = [
            w.strip() for w in match.group(2).split(",") if w.strip()
        ]
    for empty in re.finditer(
        r"^'([A-Za-z0-9_.]+)' does not depend on any axioms\s*$",
        stdout,
        re.MULTILINE,
    ):
        reports[empty.group(1)] = []
    return reports


def audit_lean_source_safety(lean_source: str) -> None:
    """Forbid sneaking in custom axioms, sorry/sorryAx, admit, unsafe, native_decide, extern, implemented_by, csimp, metaprogramming/IO escapes, #eval, run_cmd/run_elab/run_meta, import, set_option, or partial defs."""
    masked = mask_lean_code(lean_source)
    forbidden = (
        (r"\bsorry\b", "sorry"),
        (r"\bsorryAx\b", "sorryAx"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "custom axiom"),
        (r"\bunsafe\b", "unsafe declaration"),
        (r"\bnative_decide\b", "native_decide kernel escape"),
        (r"(?:@|\battribute\s+(?:(?:local|scoped)\s+)?)\[[^\]]*\bextern\b", "extern FFI override"),
        (r"\bextern\b", "extern FFI override"),
        (r"implemented_by", "implemented_by override"),
        (r"\bcsimp\b", "csimp compiler override"),
        (r"\bimport\b", "import directive"),
        (r"\bopen\b", "open directive"),
        (r"\belab_rules\b", "elab_rules declaration"),
        (r"\bcommand_elab\b", "command_elab declaration"),
        (r"\bterm_elab\b", "term_elab declaration"),
        (r"\btactic_elab\b", "tactic_elab declaration"),
        (r"\bbuiltin_elab\b", "builtin_elab declaration"),
        (r"\b(?:builtin_)?(?:term_|command_|tactic_)?elab\b", "elab declaration"),
        (r"\bmacro_rules\b", "macro_rules declaration"),
        (r"\bmacro\b", "macro declaration"),
        (r"\bsyntax\b", "syntax declaration"),
        (r"\bdeclare_syntax_cat\b", "declare_syntax_cat declaration"),
        (r"\bnotation\b", "notation override"),
        (r"\bprefix\b", "prefix notation override"),
        (r"\binfix[lr]?\b", "infix notation override"),
        (r"\bpostfix\b", "postfix notation override"),
        (r"\bbuiltin_initialize\b", "builtin_initialize hook"),
        (r"\binitialize\b", "initialize hook"),
        (r"\brun_cmd\b", "run_cmd command"),
        (r"\brun_elab\b", "run_elab command"),
        (r"\brun_meta\b", "run_meta command"),
        (r"\bIO\.", "IO namespace access"),
        (r"#\s*eval\b", "#eval command"),
        (r"#\s*(?:reduce|guard_msgs|synth|check_tactic)\b", "hash command"),
        (r"#\s*(?!print[ \t]+axioms\b)[A-Za-z_][A-Za-z0-9_]*!?", "hash command"),
        (r"\bpartial\s+(?:def|instance)\b", "partial def"),
        (r"\bset_option\b", "set_option override"),
    )
    for pattern, label in forbidden:
        if re.search(pattern, masked):
            raise ValueError(f"generated Lean module rejected: contains forbidden {label}")


def _emit_bounded_authority_update(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    lo = int(spec.get("lo", 1))
    hi = int(spec.get("hi", 100))
    has_signer = bool(spec.get("has_signer", False))
    has_binding = bool(spec.get("has_authority_binding", False))
    has_range = bool(spec.get("has_range_guard", True))
    vacuous = bool(spec.get("vacuous", False))
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "update")
    valid_bounds = lo <= hi
    effective_vacuous = vacuous or (has_range and not valid_bounds)

    cond_parts: List[str] = []
    if has_signer:
        cond_parts.append("signed = true")
    if has_binding:
        cond_parts.append("caller = cfg.authority")
    if has_range:
        cond_parts.append(f"{lo} ≤ next ∧ next ≤ {hi}")
    cond_expr = " ∧ ".join(cond_parts) if cond_parts else "True"

    if effective_vacuous:
        fn_body = "none"
    else:
        fn_body = f"if {cond_expr} then some {{ cfg with value := next }} else none"

    cfg_param = "_cfg" if effective_vacuous else "cfg"
    caller_param = "caller" if (not effective_vacuous and has_binding) else "_caller"
    signed_param = "signed" if (not effective_vacuous and has_signer) else "_signed"
    next_param = "_next" if effective_vacuous else "next"

    code_lines = [
        f"namespace {ns}",
        "structure State where",
        "  authority : Nat",
        "  value : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn_name} ({cfg_param} : State) ({caller_param} : Nat) ({signed_param} : Bool) ({next_param} : Nat) : Option State :=",
        f"  {fn_body}",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if effective_vacuous:
        t1 = f"{ns}.{fn_name}_auth_vacuous"
        t2 = f"{ns}.{fn_name}_missing_progress"
        w_lo, w_hi = (lo, hi) if lo <= hi else (hi, lo)
        code_lines.extend([
            f"theorem {fn_name}_auth_vacuous (cfg cfg' : State) (caller next : Nat) (signed : Bool)",
            f"    (h : {fn_name} cfg caller signed next = some cfg') : caller = cfg.authority := by",
            f"  simp [{fn_name}] at h",
            "",
            f"theorem {fn_name}_missing_progress :",
            f"    ∃ cfg : State, ∃ caller next : Nat, caller = cfg.authority ∧ {w_lo} ≤ next ∧ next ≤ {w_hi} ∧",
            f"      ¬ ∃ cfg', {fn_name} cfg caller true next = some cfg' := by",
            f"  refine ⟨⟨1, {w_lo}⟩, 1, {w_lo}, rfl, Nat.le_refl _, by decide, ?_⟩",
            f"  simp [{fn_name}]",
            "",
            f"#print axioms {fn_name}_auth_vacuous",
            f"#print axioms {fn_name}_missing_progress",
        ])
        theorems.append((t1, "proved", "Authorization holds only vacuously because no call ever succeeds"))
        theorems.append((t2, "disproved_in_model", "Counterexample proved: an eligible authorized update cannot succeed"))
    elif has_signer and has_binding:
        t1 = f"{ns}.{fn_name}_only_authority"
        t2 = f"{ns}.{fn_name}_stores_bounded_value"
        t3 = f"{ns}.{fn_name}_eligible_succeeds"
        code_lines.extend([
            f"theorem {fn_name}_only_authority (cfg cfg' : State) (caller next : Nat) (signed : Bool)",
            f"    (h : {fn_name} cfg caller signed next = some cfg') :",
            "    signed = true ∧ caller = cfg.authority := by",
            f"  unfold {fn_name} at h",
            "  split at h",
            "  · rename_i hcond",
            "    exact ⟨hcond.1, hcond.2.1⟩" if has_range else "    exact ⟨hcond.1, hcond.2⟩",
            "  · cases h",
            "",
        ])
        theorems.append((t1, "proved", "Only a signing stored authority can succeed"))
        if has_range:
            code_lines.extend([
                f"theorem {fn_name}_stores_bounded_value (cfg cfg' : State) (caller next : Nat) (signed : Bool)",
                f"    (h : {fn_name} cfg caller signed next = some cfg') :",
                f"    cfg'.value = next ∧ {lo} ≤ cfg'.value ∧ cfg'.value ≤ {hi} := by",
                f"  unfold {fn_name} at h",
                "  split at h",
                "  · rename_i hcond",
                "    cases h",
                "    exact ⟨rfl, hcond.2.2.1, hcond.2.2.2⟩",
                "  · cases h",
                "",
                f"theorem {fn_name}_eligible_succeeds (cfg : State) (next : Nat)",
                f"    (hlo : {lo} ≤ next) (hhi : next ≤ {hi}) :",
                f"    {fn_name} cfg cfg.authority true next = some {{ cfg with value := next }} := by",
                f"  simp [{fn_name}, hlo, hhi]",
                "",
                f"#print axioms {fn_name}_only_authority",
                f"#print axioms {fn_name}_stores_bounded_value",
                f"#print axioms {fn_name}_eligible_succeeds",
            ])
            theorems.append((t2, "proved", f"Successful update stores exact requested value within [{lo}, {hi}]"))
            theorems.append((t3, "proved", "Non-vacuous progress: every authorized in-range update succeeds"))
        else:
            code_lines.extend([
                f"theorem {fn_name}_eligible_succeeds (cfg : State) (next : Nat) :",
                f"    {fn_name} cfg cfg.authority true next = some {{ cfg with value := next }} := by",
                f"  simp [{fn_name}]",
                "",
                f"#print axioms {fn_name}_only_authority",
                f"#print axioms {fn_name}_eligible_succeeds",
            ])
            theorems.append((t3, "proved", "Non-vacuous progress: every authorized update succeeds"))
    else:
        # Counterexample: unauthorized caller or non-signer can mutate state!
        t1 = f"{ns}.{fn_name}_unauthorized_counterexample"
        bad_caller = "2" if not has_binding else "1"
        bad_signed = "false" if not has_signer else "true"
        val = lo if valid_bounds else 1
        code_lines.extend([
            f"theorem {fn_name}_unauthorized_counterexample :",
            f"    ∃ cfg : State, ∃ caller : Nat, ∃ signed : Bool, ∃ cfg' : State,",
            f"      (signed = false ∨ caller ≠ cfg.authority) ∧ {fn_name} cfg caller signed {val} = some cfg' := by",
            f"  refine ⟨⟨1, {val}⟩, {bad_caller}, {bad_signed}, ⟨1, {val}⟩, ?_, ?_⟩",
            "  · decide",
            f"  · simp [{fn_name}]",
            "",
            f"#print axioms {fn_name}_unauthorized_counterexample",
        ])
        theorems.append((t1, "disproved_in_model", "Counterexample proved: unprivileged or non-signing caller can mutate state"))

    code_lines.append(f"end {ns}")
    return "\n".join(code_lines), theorems


def _emit_vault_accounting(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "withdraw")
    has_signer = bool(spec.get("has_signer", False))
    has_binding = bool(spec.get("has_authority_binding", False))
    vacuous = bool(spec.get("vacuous", False))
    checked = bool(spec.get("uses_checked_math", True))

    conds: List[str] = []
    if has_signer:
        conds.append("signed = true")
    if has_binding:
        conds.append("caller = v.owner")
    if checked:
        conds.append("0 < amt ∧ amt ≤ v.balance")
    else:
        conds.append("0 < amt")
    cond_expr = " ∧ ".join(conds)

    if vacuous:
        fn_body = "none"
    else:
        fn_body = f"if {cond_expr} then some {{ v with balance := v.balance - amt }} else none"

    v_param = "_v" if vacuous else "v"
    caller_param = "caller" if (not vacuous and has_binding) else "_caller"
    signed_param = "signed" if (not vacuous and has_signer) else "_signed"
    amt_param = "_amt" if vacuous else "amt"

    code_lines = [
        f"namespace {ns}",
        "structure Vault where",
        "  owner : Nat",
        "  balance : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn_name} ({v_param} : Vault) ({caller_param} : Nat) ({signed_param} : Bool) ({amt_param} : Nat) : Option Vault :=",
        f"  {fn_body}",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if vacuous:
        t1 = f"{ns}.{fn_name}_auth_vacuous"
        t2 = f"{ns}.{fn_name}_missing_progress"
        code_lines.extend([
            f"theorem {fn_name}_auth_vacuous (v v' : Vault) (caller amt : Nat) (signed : Bool)",
            f"    (h : {fn_name} v caller signed amt = some v') : caller = v.owner := by",
            f"  simp [{fn_name}] at h",
            "",
            f"theorem {fn_name}_missing_progress :",
            f"    ∃ v : Vault, ∃ caller amt : Nat, caller = v.owner ∧ 0 < amt ∧ amt ≤ v.balance ∧",
            f"      ¬ ∃ v', {fn_name} v caller true amt = some v' := by",
            "  refine ⟨⟨1, 10⟩, 1, 5, rfl, by decide, by decide, ?_⟩",
            f"  simp [{fn_name}]",
            "",
            f"#print axioms {fn_name}_auth_vacuous",
            f"#print axioms {fn_name}_missing_progress",
        ])
        theorems.append((t1, "proved", "Authorization holds only vacuously (all withdrawals fail)"))
        theorems.append((t2, "disproved_in_model", "Counterexample proved: eligible withdrawal cannot succeed"))
    elif has_signer and has_binding and checked:
        t1 = f"{ns}.{fn_name}_only_owner"
        t2 = f"{ns}.{fn_name}_eligible_succeeds"
        code_lines.extend([
            f"theorem {fn_name}_only_owner (v v' : Vault) (caller amt : Nat) (signed : Bool)",
            f"    (h : {fn_name} v caller signed amt = some v') :",
            "    signed = true ∧ caller = v.owner ∧ amt ≤ v.balance := by",
            f"  unfold {fn_name} at h",
            "  split at h",
            "  · rename_i hcond",
            "    exact ⟨hcond.1, hcond.2.1, hcond.2.2.2⟩",
            "  · cases h",
            "",
            f"theorem {fn_name}_eligible_succeeds (v : Vault) (amt : Nat)",
            "    (hpos : 0 < amt) (hle : amt ≤ v.balance) :",
            f"    {fn_name} v v.owner true amt = some {{ v with balance := v.balance - amt }} := by",
            f"  simp [{fn_name}, hpos, hle]",
            "",
            f"#print axioms {fn_name}_only_owner",
            f"#print axioms {fn_name}_eligible_succeeds",
        ])
        theorems.append((t1, "proved", "Only signing owner can withdraw and never exceeds balance"))
        theorems.append((t2, "proved", "Non-vacuous progress: every eligible owner withdrawal succeeds"))
    else:
        t1 = f"{ns}.{fn_name}_security_counterexample"
        bad_caller = "2" if not has_binding else "1"
        bad_signed = "false" if not has_signer else "true"
        bad_amt = "20" if not checked else "5"
        code_lines.extend([
            f"theorem {fn_name}_security_counterexample :",
            "    ∃ v : Vault, ∃ caller amt : Nat, ∃ signed : Bool, ∃ v' : Vault,",
            f"      (signed = false ∨ caller ≠ v.owner ∨ amt > v.balance) ∧ {fn_name} v caller signed amt = some v' := by",
            f"  refine ⟨⟨1, 10⟩, {bad_caller}, {bad_amt}, {bad_signed}, ⟨1, 10 - {bad_amt}⟩, ?_, ?_⟩",
            "  · decide",
            f"  · simp [{fn_name}]",
            "",
            f"#print axioms {fn_name}_security_counterexample",
        ])
        theorems.append((t1, "disproved_in_model", "Counterexample proved: unauthorized or over-balance withdrawal succeeds in model"))

    code_lines.append(f"end {ns}")
    return "\n".join(code_lines), theorems


def _emit_transfer_conservation(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "transfer")
    guards_distinct = bool(spec.get("guards_distinct", False))
    checked = bool(spec.get("uses_checked_math", True))
    vacuous = bool(spec.get("vacuous", False))

    code_lines = [
        f"namespace {ns}",
        "-- Models Solana/Anchor serialization when two mutable accounts alias the same pubkey:",
        "-- each account is deserialized into a separate copy and serialized back in order,",
        "-- so aliasing overwrites the debited copy with the credited copy.",
    ]
    theorems: List[Tuple[str, str, str]] = []
    if vacuous:
        t1 = f"{ns}.{fn_name}_conserves_vacuous"
        t2 = f"{ns}.{fn_name}_missing_progress"
        code_lines.extend([
            f"def {fn_name} (_sameAccount : Bool) (_fromBal _toBal _amt : Nat) : Option (Nat × Nat) := none",
            "",
            f"theorem {fn_name}_conserves_vacuous (same : Bool) (a b amt a' b' : Nat)",
            f"    (h : {fn_name} same a b amt = some (a', b')) : a' + b' = a + b := by",
            f"  simp [{fn_name}] at h",
            "",
            f"theorem {fn_name}_missing_progress :",
            f"    ∃ a b amt : Nat, 0 < amt ∧ amt ≤ a ∧ ¬ ∃ a' b', {fn_name} false a b amt = some (a', b') := by",
            "  refine ⟨10, 0, 5, by decide, by decide, ?_⟩",
            "  intro ⟨a', b', h⟩",
            f"  simp [{fn_name}] at h",
            "",
            f"#print axioms {fn_name}_conserves_vacuous",
            f"#print axioms {fn_name}_missing_progress",
        ])
        theorems.append((t1, "proved", "Conservation holds only vacuously because no transfer ever succeeds"))
        theorems.append((t2, "disproved_in_model", "Counterexample proved: an eligible distinct-account transfer cannot succeed"))
    elif guards_distinct and checked:
        t1 = f"{ns}.{fn_name}_conserves_total"
        code_lines.extend([
            f"def {fn_name} (sameAccount : Bool) (fromBal toBal amt : Nat) : Option (Nat × Nat) :=",
            "  if !sameAccount ∧ amt ≤ fromBal then some (fromBal - amt, toBal + amt) else none",
            "",
            f"theorem {fn_name}_conserves_total (same : Bool) (a b amt a' b' : Nat)",
            f"    (h : {fn_name} same a b amt = some (a', b')) : same = false ∧ a' + b' = a + b := by",
            f"  unfold {fn_name} at h",
            "  split at h",
            "  · rename_i hcond",
            "    cases h",
            "    refine ⟨by simpa using hcond.1, ?_⟩",
            "    have hle : amt ≤ a := hcond.2",
            "    omega",
            "  · cases h",
            "",
            f"#print axioms {fn_name}_conserves_total",
        ])
        theorems.append((t1, "proved", "Distinct-account transfer strictly conserves total balance (a' + b' = a + b)"))
    else:
        t1 = f"{ns}.{fn_name}_aliasing_inflates_balance"
        code_lines.extend([
            f"def {fn_name}SelfAlias (bal amt : Nat) : Nat := bal + amt",
            "",
            f"theorem {fn_name}_aliasing_inflates_balance :",
            f"    ∃ bal amt : Nat, 0 < amt ∧ amt ≤ bal ∧ {fn_name}SelfAlias bal amt > bal := by",
            "  refine ⟨10, 5, by decide, by decide, by decide⟩",
            "",
            f"#print axioms {fn_name}_aliasing_inflates_balance",
        ])
        theorems.append((t1, "disproved_in_model", "Counterexample proved: passing the same mutable account twice inflates balance"))

    code_lines.append(f"end {ns}")
    return "\n".join(code_lines), theorems


def _emit_math_bounds(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "compute")
    checked = bool(spec.get("uses_checked_math", False))
    lossy = bool(spec.get("has_lossy_cast", False))

    code_lines = [f"namespace {ns}"]
    theorems: List[Tuple[str, str, str]] = []
    if checked and not lossy:
        t1 = f"{ns}.{fn_name}_checked_u64_safe"
        code_lines.extend([
            "def U64_MAX : Nat := 18446744073709551615",
            f"def {fn_name}Checked (x y : Nat) : Option Nat :=",
            "  if x + y ≤ U64_MAX then some (x + y) else none",
            "",
            f"theorem {fn_name}_checked_u64_safe (x y out : Nat)",
            f"    (h : {fn_name}Checked x y = some out) : out ≤ U64_MAX := by",
            f"  unfold {fn_name}Checked at h",
            "  split at h",
            "  · cases h; assumption",
            "  · cases h",
            "",
            f"#print axioms {fn_name}_checked_u64_safe",
        ])
        theorems.append((t1, "proved", "Checked arithmetic enforces u64 upper bound (Aeneas-ready core candidate)"))
    else:
        t1 = f"{ns}.{fn_name}_truncation_counterexample"
        code_lines.extend([
            "def U64_MOD : Nat := 18446744073709551616",
            f"theorem {fn_name}_truncation_counterexample :",
            "    ∃ x : Nat, x ≥ U64_MOD ∧ x % U64_MOD < x := by",
            "  refine ⟨U64_MOD, Nat.le_refl _, by decide⟩",
            "",
            f"#print axioms {fn_name}_truncation_counterexample",
        ])
        theorems.append((t1, "disproved_in_model", "Counterexample proved: unchecked/lossy u64 arithmetic silently wraps modulo 2^64"))

    code_lines.append(f"end {ns}")
    return "\n".join(code_lines), theorems


def _emit_vacuous_check(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "handler")
    t1 = f"{ns}.{fn_name}_unreachable_ok"
    code = "\n".join([
        f"namespace {ns}",
        f"def {fn_name}Model (_input : Nat) : Option Nat := none",
        f"theorem {fn_name}_unreachable_ok : ¬ ∃ x y, {fn_name}Model x = some y := by",
        f"  intro ⟨x, y, h⟩; simp [{fn_name}Model] at h",
        f"#print axioms {fn_name}_unreachable_ok",
        f"end {ns}",
    ])
    return code, [(t1, "disproved_in_model", "Counterexample proved: no input reaches Ok(())")]


def _emit_lean_repo_audit(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    sorry_cnt = int(spec.get("sorry_count", 0))
    ax_cnt = int(spec.get("custom_axiom_count", 0))
    esc_cnt = int(spec.get("escape_count", 0))
    thm_cnt = int(spec.get("theorem_count", 0))

    code_lines = [
        f"namespace {ns}",
        "structure AuditMetrics where",
        "  theoremCount : Nat",
        "  sorryCount : Nat",
        "  customAxiomCount : Nat",
        "  kernelEscapeCount : Nat",
        "  deriving DecidableEq",
        "",
        f"def repoMetrics : AuditMetrics := ⟨{thm_cnt}, {sorry_cnt}, {ax_cnt}, {esc_cnt}⟩",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if sorry_cnt == 0 and esc_cnt == 0:
        t1 = f"{ns}.no_sorry_or_kernel_escapes"
        code_lines.extend([
            "theorem no_sorry_or_kernel_escapes :",
            "    repoMetrics.sorryCount = 0 ∧ repoMetrics.kernelEscapeCount = 0 := by",
            "  decide",
            "",
            "#print axioms no_sorry_or_kernel_escapes",
        ])
        theorems.append(
            (t1, "proved", f"Zero sorry/admit and zero kernel escapes across {thm_cnt} theorems")
        )
    else:
        t1 = f"{ns}.soundness_gaps_detected"
        code_lines.extend([
            "theorem soundness_gaps_detected :",
            "    repoMetrics.sorryCount > 0 ∨ repoMetrics.kernelEscapeCount > 0 := by",
            "  decide",
            "",
            "#print axioms soundness_gaps_detected",
        ])
        theorems.append(
            (
                t1,
                "disproved_in_model",
                f"Soundness gaps present: {sorry_cnt} sorry/admit, {esc_cnt} kernel escape(s)",
            )
        )

    if ax_cnt == 0:
        t2 = f"{ns}.no_custom_axioms"
        code_lines.extend([
            "theorem no_custom_axioms : repoMetrics.customAxiomCount = 0 := by",
            "  decide",
            "",
            "#print axioms no_custom_axioms",
        ])
        theorems.append((t2, "proved", "Zero custom axiom declarations in audited Lean sources"))
    else:
        t2 = f"{ns}.custom_axioms_require_review"
        code_lines.extend([
            "theorem custom_axioms_require_review : repoMetrics.customAxiomCount > 0 := by",
            "  decide",
            "",
            "#print axioms custom_axioms_require_review",
        ])
        theorems.append(
            (t2, "disproved_in_model", f"{ax_cnt} custom axiom(s) expand the trust boundary and require review")
        )

    code_lines.append(f"end {ns}")
    return "\n".join(code_lines), theorems


def _emit_lean_svm_boundary(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    partial_cnt = int(spec.get("partial_def_count", 0))
    esc_cnt = int(spec.get("escape_count", 0))
    print_ax_cnt = int(spec.get("print_axioms_count", 0))
    thm_cnt = int(spec.get("theorem_count", 0))

    code_lines = [
        f"namespace {ns}",
        "structure SvmBoundaryMetrics where",
        "  theoremCount : Nat",
        "  partialDefCount : Nat",
        "  kernelEscapeCount : Nat",
        "  printAxiomsCount : Nat",
        "  deriving DecidableEq",
        "",
        f"def svmBoundary : SvmBoundaryMetrics := ⟨{thm_cnt}, {partial_cnt}, {esc_cnt}, {print_ax_cnt}⟩",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if partial_cnt == 0:
        t1 = f"{ns}.svm_total_termination"
        code_lines.extend([
            "theorem svm_total_termination : svmBoundary.partialDefCount = 0 := by",
            "  decide",
            "",
            "#print axioms svm_total_termination",
        ])
        theorems.append((t1, "proved", "Zero partial defs: all Lean-SVM definitions are total and terminating"))
    else:
        t1 = f"{ns}.svm_partial_defs_detected"
        code_lines.extend([
            "theorem svm_partial_defs_detected : svmBoundary.partialDefCount > 0 := by",
            "  decide",
            "",
            "#print axioms svm_partial_defs_detected",
        ])
        theorems.append(
            (t1, "disproved_in_model", f"{partial_cnt} partial def(s) bypass termination checking in Lean-SVM sources")
        )

    if esc_cnt == 0 and (print_ax_cnt > 0 or thm_cnt == 0):
        t2 = f"{ns}.svm_axiom_hygiene_and_escape_free"
        code_lines.extend([
            "theorem svm_axiom_hygiene_and_escape_free :",
            "    svmBoundary.kernelEscapeCount = 0 ∧ (svmBoundary.printAxiomsCount > 0 ∨ svmBoundary.theoremCount = 0) := by",
            "  decide",
            "",
            "#print axioms svm_axiom_hygiene_and_escape_free",
        ])
        theorems.append(
            (
                t2,
                "proved",
                f"Zero kernel escapes and {print_ax_cnt} #print axioms verification gate(s) present",
            )
        )
    else:
        t2 = f"{ns}.svm_boundary_hygiene_gap"
        code_lines.extend([
            "theorem svm_boundary_hygiene_gap :",
            "    svmBoundary.kernelEscapeCount > 0 ∨ (svmBoundary.theoremCount > 0 ∧ svmBoundary.printAxiomsCount = 0) := by",
            "  decide",
            "",
            "#print axioms svm_boundary_hygiene_gap",
        ])
        theorems.append(
            (
                t2,
                "disproved_in_model",
                f"SVM boundary hygiene gap: {esc_cnt} kernel escape(s), {print_ax_cnt} #print axioms gate(s) for {thm_cnt} theorem(s)",
            )
        )

    code_lines.append(f"end {ns}")
    return "\n".join(code_lines), theorems


def _emit_div_before_mul_precision(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "div_mul_calc")
    has_vuln = bool(spec.get("has_div_before_mul", True))

    code_lines = [
        f"namespace {ns}",
        f"def {fn_name}DivFirst (a b c : Nat) : Nat := (a / b) * c",
        f"def {fn_name}MulFirst (a b c : Nat) : Nat := (a * c) / b",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if has_vuln:
        t1 = f"{ns}.{fn_name}_div_before_mul_precision_loss"
        code_lines.extend([
            f"theorem {fn_name}_div_before_mul_precision_loss :",
            f"    ∃ a b c : Nat, b > 0 ∧ {fn_name}DivFirst a b c < {fn_name}MulFirst a b c := by",
            "  refine ⟨99, 100, 100, by decide, by decide⟩",
            "",
            f"#print axioms {fn_name}_div_before_mul_precision_loss",
            "",
        ])
        theorems.append(
            (
                t1,
                "disproved_in_model",
                "Counterexample proved: division before multiplication truncates (99/100)*100 = 0 vs (99*100)/100 = 99",
            )
        )

    t2 = f"{ns}.{fn_name}_mul_before_div_dominates"
    code_lines.extend([
        f"theorem {fn_name}_mul_before_div_dominates (a b c : Nat) :",
        f"    {fn_name}DivFirst a b c ≤ {fn_name}MulFirst a b c := by",
        f"  unfold {fn_name}DivFirst {fn_name}MulFirst",
        "  by_cases hb : b = 0",
        "  · subst hb; simp",
        "  · have hpos : 0 < b := Nat.pos_of_ne_zero hb",
        "    rw [Nat.le_div_iff_mul_le hpos]",
        "    have hle : (a / b) * b ≤ a := Nat.div_mul_le_self a b",
        "    calc",
        "      (a / b) * c * b = (a / b) * b * c := by rw [Nat.mul_right_comm]",
        "      _ ≤ a * c := Nat.mul_le_mul_right c hle",
        "",
        f"#print axioms {fn_name}_mul_before_div_dominates",
        f"end {ns}",
    ])
    theorems.append((t2, "proved", "Multiplying before dividing universally preserves precision: (a / b) * c ≤ (a * c) / b"))
    return "\n".join(code_lines), theorems


def _emit_share_inflation_guard(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "vault_deposit")
    has_vuln = bool(spec.get("has_inflation_vuln", True))

    code_lines = [
        f"namespace {ns}",
        f"def {fn_name}UnprotectedShares (deposit totalSupply totalAssets : Nat) : Nat :=",
        "  (deposit * totalSupply) / totalAssets",
        "",
        f"def {fn_name}ProtectedShares (deposit totalSupply totalAssets virtualOffset : Nat) : Option Nat :=",
        "  let shares := (deposit * (totalSupply + virtualOffset)) / (totalAssets + virtualOffset)",
        "  if shares > 0 then some shares else none",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if has_vuln:
        t1 = f"{ns}.{fn_name}_first_depositor_zero_shares"
        code_lines.extend([
            f"theorem {fn_name}_first_depositor_zero_shares :",
            "    ∃ deposit totalSupply totalAssets : Nat,",
            "      deposit > 0 ∧ totalSupply > 0 ∧ totalAssets > 0 ∧",
            f"      {fn_name}UnprotectedShares deposit totalSupply totalAssets = 0 := by",
            "  refine ⟨1000, 1, 1001, by decide, by decide, by decide, by decide⟩",
            "",
            f"#print axioms {fn_name}_first_depositor_zero_shares",
            "",
        ])
        theorems.append(
            (
                t1,
                "disproved_in_model",
                "Counterexample proved: after a 1-share donation attack, a positive deposit of 1000 mints 0 shares",
            )
        )

    t2 = f"{ns}.{fn_name}_protected_shares_nonzero"
    code_lines.extend([
        f"theorem {fn_name}_protected_shares_nonzero (deposit totalSupply totalAssets virtualOffset out : Nat)",
        f"    (h : {fn_name}ProtectedShares deposit totalSupply totalAssets virtualOffset = some out) :",
        "    0 < out := by",
        f"  unfold {fn_name}ProtectedShares at h",
        "  dsimp at h",
        "  split at h",
        "  · rename_i hpos",
        "    cases h",
        "    exact hpos",
        "  · cases h",
        "",
        f"#print axioms {fn_name}_protected_shares_nonzero",
        f"end {ns}",
    ])
    theorems.append((t2, "proved", "Virtual-offset + non-zero share guard rejects every zero-share rounding outcome"))
    return "\n".join(code_lines), theorems


def _emit_token2022_fee_conservation(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "token2022_deposit")
    credits_nominal = bool(spec.get("credits_nominal", True))

    code_lines = [
        f"namespace {ns}",
        f"def {fn_name}NetReceived (gross fee : Nat) : Nat := gross - fee",
        "",
        f"def {fn_name}DeltaCredit (preBal postBal : Nat) : Option Nat :=",
        "  if preBal ≤ postBal then some (postBal - preBal) else none",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if credits_nominal:
        t1 = f"{ns}.{fn_name}_nominal_credit_exceeds_vault"
        code_lines.extend([
            f"theorem {fn_name}_nominal_credit_exceeds_vault :",
            f"    ∃ gross fee : Nat, 0 < fee ∧ fee ≤ gross ∧ gross > {fn_name}NetReceived gross fee := by",
            "  refine ⟨1000, 25, by decide, by decide, by decide⟩",
            "",
            f"#print axioms {fn_name}_nominal_credit_exceeds_vault",
            "",
        ])
        theorems.append(
            (
                t1,
                "disproved_in_model",
                "Counterexample proved: crediting nominal 1000 under a Token-2022 fee of 25 over-credits vault by 25",
            )
        )

    t2 = f"{ns}.{fn_name}_delta_credit_conserves_solvency"
    code_lines.extend([
        f"theorem {fn_name}_delta_credit_conserves_solvency (preBal postBal credited : Nat)",
        f"    (h : {fn_name}DeltaCredit preBal postBal = some credited) :",
        "    preBal + credited = postBal := by",
        f"  unfold {fn_name}DeltaCredit at h",
        "  split at h",
        "  · rename_i hle",
        "    cases h",
        "    omega",
        "  · cases h",
        "",
        f"#print axioms {fn_name}_delta_credit_conserves_solvency",
        f"end {ns}",
    ])
    theorems.append((t2, "proved", "Post-minus-pre balance delta credit strictly conserves vault solvency (preBal + credited = postBal)"))
    return "\n".join(code_lines), theorems


def _emit_cross_instruction_pause(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "paused_handler")
    missing_guard = bool(spec.get("missing_pause_guard", True))

    code_lines = [
        f"namespace {ns}",
        "structure ProtocolState where",
        "  paused : Bool",
        "  balance : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn_name}Guarded (s : ProtocolState) (amt : Nat) : Option ProtocolState :=",
        "  if s.paused = false ∧ amt ≤ s.balance then some { s with balance := s.balance - amt } else none",
        "",
        f"def {fn_name}Unguarded (s : ProtocolState) (amt : Nat) : Option ProtocolState :=",
        "  if amt ≤ s.balance then some { s with balance := s.balance - amt } else none",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if missing_guard:
        t1 = f"{ns}.{fn_name}_bypasses_pause_invariant"
        code_lines.extend([
            f"theorem {fn_name}_bypasses_pause_invariant :",
            "    ∃ s : ProtocolState, ∃ amt : Nat, ∃ s' : ProtocolState,",
            f"      s.paused = true ∧ {fn_name}Unguarded s amt = some s' := by",
            "  refine ⟨⟨true, 100⟩, 10, ⟨true, 90⟩, rfl, by decide⟩",
            "",
            f"#print axioms {fn_name}_bypasses_pause_invariant",
            "",
        ])
        theorems.append(
            (
                t1,
                "disproved_in_model",
                "Counterexample proved: unguarded instruction mutates protocol balance while paused = true",
            )
        )

    t2 = f"{ns}.{fn_name}_guarded_blocks_when_paused"
    code_lines.extend([
        f"theorem {fn_name}_guarded_blocks_when_paused (s s' : ProtocolState) (amt : Nat)",
        f"    (h : {fn_name}Guarded s amt = some s') : s.paused = false := by",
        f"  unfold {fn_name}Guarded at h",
        "  split at h",
        "  · rename_i hcond",
        "    exact hcond.1",
        "  · cases h",
        "",
        f"#print axioms {fn_name}_guarded_blocks_when_paused",
        f"end {ns}",
    ])
    theorems.append((t2, "proved", "Guarded instruction strictly rejects execution whenever protocol paused = true"))
    return "\n".join(code_lines), theorems


def _emit_spot_oracle_manipulation(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "spot_price_quote")
    uses_spot = bool(spec.get("uses_spot_reserves", True))

    code_lines = [
        f"namespace {ns}",
        f"def {fn_name}SpotPrice (quoteReserve baseReserve scale : Nat) : Nat :=",
        "  (quoteReserve * scale) / baseReserve",
        "",
        f"def {fn_name}GuardedPrice (spot twap maxBps : Nat) : Option Nat :=",
        "  if twap > 0 ∧",
        "     spot * 10000 ≤ twap * (10000 + maxBps) ∧",
        "     twap * 10000 ≤ spot * (10000 + maxBps) then",
        "    some twap",
        "  else",
        "    none",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if uses_spot:
        t1 = f"{ns}.{fn_name}_flash_loan_spot_skew"
        code_lines.extend([
            f"theorem {fn_name}_flash_loan_spot_skew :",
            "    ∃ quoteRes baseRes flashIn scale : Nat,",
            "      baseRes > 0 ∧ flashIn > 0 ∧",
            f"      {fn_name}SpotPrice (quoteRes + flashIn) baseRes scale >",
            f"        2 * {fn_name}SpotPrice quoteRes baseRes scale := by",
            "  refine ⟨1000, 1000, 5000, 10000, by decide, by decide, by decide⟩",
            "",
            f"#print axioms {fn_name}_flash_loan_spot_skew",
            "",
        ])
        theorems.append(
            (
                t1,
                "disproved_in_model",
                "Counterexample proved: single-tx flash loan of 5000 into 1000/1000 reserves inflates spot price 6x (> 2x baseline)",
            )
        )

    t2 = f"{ns}.{fn_name}_guarded_price_within_band"
    t3 = f"{ns}.{fn_name}_guarded_price_accepts_aligned"
    code_lines.extend([
        f"theorem {fn_name}_guarded_price_within_band (spot twap maxBps out : Nat)",
        f"    (h : {fn_name}GuardedPrice spot twap maxBps = some out) :",
        "    0 < out ∧ out = twap ∧ spot * 10000 ≤ out * (10000 + maxBps) := by",
        f"  unfold {fn_name}GuardedPrice at h",
        "  split at h",
        "  · rename_i hcond",
        "    cases h",
        "    exact ⟨hcond.1, rfl, hcond.2.1⟩",
        "  · cases h",
        "",
        f"theorem {fn_name}_guarded_price_accepts_aligned (twap maxBps : Nat) (hpos : 0 < twap) :",
        f"    {fn_name}GuardedPrice twap twap maxBps = some twap := by",
        f"  unfold {fn_name}GuardedPrice",
        "  have hle : twap * 10000 ≤ twap * (10000 + maxBps) :=",
        "    Nat.mul_le_mul_left twap (Nat.le_add_right 10000 maxBps)",
        "  simp [hpos, hle]",
        "",
        f"#print axioms {fn_name}_guarded_price_within_band",
        f"#print axioms {fn_name}_guarded_price_accepts_aligned",
        f"end {ns}",
    ])
    theorems.append((t2, "proved", "TWAP/oracle-guarded valuation enforces positive price and bounded deviation from spot"))
    theorems.append((t3, "proved", "Non-vacuous progress: aligned spot and positive TWAP prices are accepted"))
    return "\n".join(code_lines), theorems


def _emit_bounded_vec_liveness(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "vec_handler")
    unbounded = bool(spec.get("unbounded_vec", True))

    code_lines = [
        f"namespace {ns}",
        f"def {fn_name}UnboundedPush (len : Nat) : Nat := len + 1",
        "",
        f"def {fn_name}BoundedPush (len maxLen : Nat) : Option Nat :=",
        "  if len < maxLen then some (len + 1) else none",
        "",
        f"def {fn_name}LoopCost (len stepCu : Nat) : Nat := len * stepCu",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    if unbounded:
        t1 = f"{ns}.{fn_name}_unbounded_vec_exhausts_cu"
        code_lines.extend([
            f"theorem {fn_name}_unbounded_vec_exhausts_cu :",
            "    ∃ len stepCu maxCu : Nat,",
            f"      {fn_name}LoopCost len stepCu ≤ maxCu ∧",
            f"      {fn_name}LoopCost ({fn_name}UnboundedPush len) stepCu > maxCu := by",
            "  refine ⟨40, 5000, 200000, by decide, by decide⟩",
            "",
            f"#print axioms {fn_name}_unbounded_vec_exhausts_cu",
            "",
        ])
        theorems.append(
            (
                t1,
                "disproved_in_model",
                "Counterexample proved: unbounded Vec push grows loop cost from 200000 CU to 205000 CU, exceeding the 200000 CU budget",
            )
        )

    t2 = f"{ns}.{fn_name}_bounded_push_preserves_cu_budget"
    t3 = f"{ns}.{fn_name}_bounded_push_allows_below_cap"
    code_lines.extend([
        f"theorem {fn_name}_bounded_push_preserves_cu_budget",
        "    (len maxLen stepCu maxCu len' : Nat)",
        f"    (hcap : {fn_name}LoopCost maxLen stepCu ≤ maxCu)",
        f"    (hpush : {fn_name}BoundedPush len maxLen = some len') :",
        f"    len' ≤ maxLen ∧ {fn_name}LoopCost len' stepCu ≤ maxCu := by",
        f"  unfold {fn_name}BoundedPush at hpush",
        "  split at hpush",
        "  · rename_i hlt",
        "    cases hpush",
        "    have hle : len + 1 ≤ maxLen := hlt",
        "    refine ⟨hle, ?_⟩",
        f"    unfold {fn_name}LoopCost at hcap ⊢",
        "    exact Nat.le_trans (Nat.mul_le_mul_right stepCu hle) hcap",
        "  · cases hpush",
        "",
        f"theorem {fn_name}_bounded_push_allows_below_cap (len maxLen : Nat) (hlt : len < maxLen) :",
        f"    {fn_name}BoundedPush len maxLen = some (len + 1) := by",
        f"  simp [{fn_name}BoundedPush, hlt]",
        "",
        f"#print axioms {fn_name}_bounded_push_preserves_cu_budget",
        f"#print axioms {fn_name}_bounded_push_allows_below_cap",
        f"end {ns}",
    ])
    theorems.append((t2, "proved", "Capacity-bounded Vec push preserves len' ≤ maxLen and keeps loop cost within the Solana CU budget"))
    theorems.append((t3, "proved", "Non-vacuous progress: every push strictly below maxLen succeeds"))
    return "\n".join(code_lines), theorems


def _and_projections(count: int) -> List[str]:
    """Return Lean 4 right-associated conjunction projections for `hcond`."""
    if count <= 0:
        return []
    if count == 1:
        return ["hcond"]
    out: List[str] = []
    for idx in range(count):
        if idx < count - 1:
            out.append("hcond" + ".2" * idx + ".1")
        else:
            out.append("hcond" + ".2" * (count - 1))
    return out


def _emit_inline_contract(idx: int, spec: Dict[str, Any]) -> Tuple[str, List[Tuple[str, str, str]]]:
    """Emit Lean 4 safety + progress/counterexample theorems faithfully matching an inline `@leancat` contract."""
    ns = f"LeanCat.C{idx}"
    fn_name = _validate_lean_fn_name(spec.get("fn_name"), "contract_fn")
    target_kind = str(spec.get("target_kind", "instruction"))
    has_auth = bool(spec.get("has_auth_contract", False))
    has_signer = bool(spec.get("has_signer", False))
    has_binding = bool(spec.get("has_authority_binding", False))
    has_balance_sub = bool(spec.get("has_balance_sub", False))
    uses_checked = bool(spec.get("uses_checked_math", True))
    vacuous = bool(spec.get("vacuous", False))
    is_total = bool(spec.get("is_total", False))
    has_unbounded_loop = bool(spec.get("has_unbounded_loop", False))

    raw_bounds = spec.get("bounds")
    has_bounds = False
    lo, hi = 0, 0
    if isinstance(raw_bounds, (list, tuple)) and len(raw_bounds) == 2:
        lo, hi = int(raw_bounds[0]), int(raw_bounds[1])
        has_bounds = True
    if has_bounds:
        if target_kind == "state_struct":
            has_range_guard = lo <= hi
        else:
            has_range_guard = bool(spec.get("has_range_guard", True))
    else:
        has_range_guard = False

    valid_bounds = (not has_bounds) or (lo <= hi)
    effective_vacuous = (
        vacuous
        or (is_total and has_unbounded_loop)
        or (has_bounds and has_range_guard and not valid_bounds)
        or (has_balance_sub and has_bounds and has_range_guard and hi == 0)
    )

    cond_pairs: List[Tuple[str, str]] = []
    if has_auth:
        if has_signer:
            cond_pairs.append(("signed", "signed = true"))
        if has_binding:
            cond_pairs.append(("auth", "caller = s.authority"))
    if has_balance_sub:
        if uses_checked:
            cond_pairs.append(("pos", "0 < amt"))
            cond_pairs.append(("bal", "amt ≤ s.balance"))
        else:
            cond_pairs.append(("pos", "0 < amt"))
    if has_bounds and has_range_guard:
        cond_pairs.append(("lo", f"{lo} ≤ amt"))
        cond_pairs.append(("hi", f"amt ≤ {hi}"))

    if has_balance_sub and has_bounds:
        updated_state = "{ s with balance := s.balance - amt, value := amt }"
    elif has_balance_sub:
        updated_state = "{ s with balance := s.balance - amt }"
    else:
        updated_state = "{ s with value := amt }"

    if effective_vacuous:
        fn_body = "none"
    elif cond_pairs:
        cond_expr = " ∧ ".join(expr for _, expr in cond_pairs)
        fn_body = f"if {cond_expr} then some {updated_state} else none"
    else:
        fn_body = f"some {updated_state}"

    s_param = "_s" if effective_vacuous else "s"
    caller_param = "caller" if (not effective_vacuous and has_auth and has_binding) else "_caller"
    signed_param = "signed" if (not effective_vacuous and has_auth and has_signer) else "_signed"
    amt_param = "_amt" if effective_vacuous else "amt"

    code_lines = [
        f"namespace {ns}",
        "structure ContractState where",
        "  authority : Nat",
        "  balance : Nat",
        "  value : Nat",
        "  deriving DecidableEq",
        "",
        f"def {fn_name} ({s_param} : ContractState) ({caller_param} : Nat) ({signed_param} : Bool) ({amt_param} : Nat) : Option ContractState :=",
        f"  {fn_body}",
        "",
    ]
    theorems: List[Tuple[str, str, str]] = []

    def _expected_state(bal_w: int, amt_w: int) -> str:
        if has_balance_sub and has_bounds:
            return f"⟨1, {bal_w} - {amt_w}, {amt_w}⟩"
        if has_balance_sub:
            return f"⟨1, {bal_w} - {amt_w}, 0⟩"
        return f"⟨1, {bal_w}, {amt_w}⟩"

    auth_ok = (not has_auth) or (has_signer and has_binding)
    bal_ok = (not has_balance_sub) or uses_checked
    bounds_ok = (not has_bounds) or (has_range_guard and valid_bounds)

    if effective_vacuous:
        t1 = f"{ns}.{fn_name}_contract_vacuous"
        t2 = f"{ns}.{fn_name}_contract_missing_progress"
        code_lines.extend([
            f"theorem {fn_name}_contract_vacuous (s s' : ContractState) (caller amt : Nat) (signed : Bool)",
            f"    (h : {fn_name} s caller signed amt = some s') : False := by",
            f"  simp [{fn_name}] at h",
            "",
            f"theorem {fn_name}_contract_missing_progress :",
            "    ∃ s : ContractState, ∃ caller amt : Nat,",
            f"      caller = s.authority ∧ ¬ ∃ s', {fn_name} s caller true amt = some s' := by",
            "  refine ⟨⟨1, 100, 0⟩, 1, 1, rfl, ?_⟩",
            f"  simp [{fn_name}]",
            "",
            f"#print axioms {fn_name}_contract_vacuous",
            f"#print axioms {fn_name}_contract_missing_progress",
        ])
        theorems.append((t1, "proved", "Contract safety holds only vacuously because no transition succeeds"))
        total_note = " (@leancat total violated)" if is_total else ""
        theorems.append(
            (t2, "disproved_in_model", f"Counterexample proved: eligible contract call cannot succeed{total_note}")
        )
    elif auth_ok and bal_ok and bounds_ok:
        proj = dict(zip([name for name, _ in cond_pairs], _and_projections(len(cond_pairs))))
        printed: List[str] = []

        if has_auth:
            t_auth = f"{ns}.{fn_name}_contract_requires_auth"
            code_lines.extend([
                f"theorem {fn_name}_contract_requires_auth (s s' : ContractState) (caller amt : Nat) (signed : Bool)",
                f"    (h : {fn_name} s caller signed amt = some s') :",
                "    signed = true ∧ caller = s.authority := by",
                f"  unfold {fn_name} at h",
                "  split at h",
                "  · rename_i hcond",
                f"    exact ⟨{proj['signed']}, {proj['auth']}⟩",
                "  · cases h",
                "",
            ])
            printed.append(f"{fn_name}_contract_requires_auth")
            theorems.append((t_auth, "proved", "Inline @leancat requires holds: only signing stored authority succeeds"))

        if has_balance_sub:
            t_bal = f"{ns}.{fn_name}_contract_ensures_balance"
            code_lines.extend([
                f"theorem {fn_name}_contract_ensures_balance (s s' : ContractState) (caller amt : Nat) (signed : Bool)",
                f"    (h : {fn_name} s caller signed amt = some s') :",
                "    amt ≤ s.balance ∧ s'.balance = s.balance - amt ∧ s'.balance + amt = s.balance := by",
                f"  unfold {fn_name} at h",
                "  split at h",
                "  · rename_i hcond",
                "    cases h",
                f"    have hle : amt ≤ s.balance := {proj['bal']}",
                "    exact ⟨hle, rfl, Nat.sub_add_cancel hle⟩",
                "  · cases h",
                "",
            ])
            printed.append(f"{fn_name}_contract_ensures_balance")
            theorems.append(
                (t_bal, "proved", "Inline @leancat ensures holds: subtraction never underflows and conserves balance")
            )

        if has_bounds:
            t_bnd = f"{ns}.{fn_name}_contract_ensures_bounds"
            code_lines.extend([
                f"theorem {fn_name}_contract_ensures_bounds (s s' : ContractState) (caller amt : Nat) (signed : Bool)",
                f"    (h : {fn_name} s caller signed amt = some s') :",
                f"    s'.value = amt ∧ {lo} ≤ s'.value ∧ s'.value ≤ {hi} := by",
                f"  unfold {fn_name} at h",
                "  split at h",
                "  · rename_i hcond",
                "    cases h",
                f"    exact ⟨rfl, {proj['lo']}, {proj['hi']}⟩",
                "  · cases h",
                "",
            ])
            printed.append(f"{fn_name}_contract_ensures_bounds")
            theorems.append(
                (t_bnd, "proved", f"Inline @leancat ensures holds: updated value stays within [{lo}, {hi}]")
            )

        if not has_auth and not has_balance_sub and not has_bounds:
            t_inv = f"{ns}.{fn_name}_contract_preserves_authority"
            code_lines.extend([
                f"theorem {fn_name}_contract_preserves_authority (s s' : ContractState) (caller amt : Nat) (signed : Bool)",
                f"    (h : {fn_name} s caller signed amt = some s') :",
                "    s'.authority = s.authority := by",
                f"  unfold {fn_name} at h",
                "  cases h",
                "  rfl",
                "",
            ])
            printed.append(f"{fn_name}_contract_preserves_authority")
            theorems.append((t_inv, "proved", "Inline @leancat invariant holds: state authority is preserved"))

        t_prog = f"{ns}.{fn_name}_contract_progress"
        prog_binders: List[str] = ["(s : ContractState)", "(amt : Nat)"]
        simp_args: List[str] = [fn_name]
        if has_balance_sub:
            prog_binders.extend(["(hpos : 0 < amt)", "(hle : amt ≤ s.balance)"])
            simp_args.extend(["hpos", "hle"])
        if has_bounds:
            prog_binders.extend([f"(hlo : {lo} ≤ amt)", f"(hhi : amt ≤ {hi})"])
            simp_args.extend(["hlo", "hhi"])

        code_lines.extend([
            f"theorem {fn_name}_contract_progress {' '.join(prog_binders)} :",
            f"    {fn_name} s s.authority true amt = some {updated_state} := by",
            f"  simp [{', '.join(simp_args)}]",
            "",
        ])
        printed.append(f"{fn_name}_contract_progress")
        prog_desc = (
            "Non-vacuous @leancat total progress: every eligible input succeeds"
            if is_total
            else "Non-vacuous progress: every input satisfying the @leancat contract succeeds"
        )
        theorems.append((t_prog, "proved", prog_desc))

        for pname in printed:
            code_lines.append(f"#print axioms {pname}")
    else:
        printed_ce: List[str] = []
        if has_auth and not auth_ok:
            t_ce_auth = f"{ns}.{fn_name}_contract_auth_violation"
            bad_caller = "2" if not has_binding else "1"
            bad_signed = "false" if not has_signer else "true"
            if has_bounds and has_range_guard and valid_bounds:
                amt_w = max(1, lo) if has_balance_sub else lo
            else:
                amt_w = 1
            bal_w = max(amt_w + 10, 100)
            exp_s = _expected_state(bal_w, amt_w)
            code_lines.extend([
                f"theorem {fn_name}_contract_auth_violation :",
                "    ∃ s : ContractState, ∃ caller amt : Nat, ∃ signed : Bool, ∃ s' : ContractState,",
                f"      (signed = false ∨ caller ≠ s.authority) ∧ {fn_name} s caller signed amt = some s' := by",
                f"  refine ⟨⟨1, {bal_w}, 0⟩, {bad_caller}, {amt_w}, {bad_signed}, {exp_s}, by decide, by decide⟩",
                "",
            ])
            printed_ce.append(f"{fn_name}_contract_auth_violation")
            theorems.append(
                (t_ce_auth, "disproved_in_model", "Counterexample proved: @leancat requires authority check is violated")
            )

        if has_balance_sub and not bal_ok:
            t_ce_bal = f"{ns}.{fn_name}_contract_underflow_violation"
            if has_bounds and has_range_guard and valid_bounds:
                amt_w = max(1, lo)
            else:
                amt_w = 20
            bal_w = amt_w - 1
            exp_s = _expected_state(bal_w, amt_w)
            code_lines.extend([
                f"theorem {fn_name}_contract_underflow_violation :",
                "    ∃ s : ContractState, ∃ caller amt : Nat, ∃ signed : Bool, ∃ s' : ContractState,",
                f"      amt > s.balance ∧ {fn_name} s caller signed amt = some s' := by",
                f"  refine ⟨⟨1, {bal_w}, 0⟩, 1, {amt_w}, true, {exp_s}, by decide, by decide⟩",
                "",
            ])
            printed_ce.append(f"{fn_name}_contract_underflow_violation")
            theorems.append(
                (t_ce_bal, "disproved_in_model", "Counterexample proved: @leancat ensures balance subtraction underflows")
            )

        if has_bounds and not bounds_ok:
            t_ce_bnd = f"{ns}.{fn_name}_contract_bounds_violation"
            amt_w = hi + 1 if valid_bounds else max(1, hi + 1)
            bal_w = amt_w + 10
            exp_s = _expected_state(bal_w, amt_w)
            code_lines.extend([
                f"theorem {fn_name}_contract_bounds_violation :",
                "    ∃ s : ContractState, ∃ caller amt : Nat, ∃ signed : Bool, ∃ s' : ContractState,",
                f"      (amt < {lo} ∨ amt > {hi}) ∧ {fn_name} s caller signed amt = some s' := by",
                f"  refine ⟨⟨1, {bal_w}, 0⟩, 1, {amt_w}, true, {exp_s}, by decide, by decide⟩",
                "",
            ])
            printed_ce.append(f"{fn_name}_contract_bounds_violation")
            theorems.append(
                (t_ce_bnd, "disproved_in_model", f"Counterexample proved: @leancat ensures range [{lo}, {hi}] is violated")
            )

        for pname in printed_ce:
            code_lines.append(f"#print axioms {pname}")

    code_lines.append(f"end {ns}")
    return "\n".join(code_lines), theorems


def synthesize_lean_module(candidates: Sequence[Dict[str, Any]]) -> Tuple[str, List[Tuple[str, str, str, str]]]:
    """Synthesize a self-contained Lean 4 verification file for approved candidates."""
    blocks = [
        "-- Auto-generated by LEAN CAT from approved leancat.fv-plan.v1.",
        "-- Scope: Abstract state/arithmetic model derived from parsed Solana Program IR.",
        "-- Not a compiler-verified Rust-to-Lean extraction unless Charon/Aeneas is enabled.",
        "",
    ]
    manifest: List[Tuple[str, str, str, str]] = []  # (candidate_id, theorem, expected_status, summary)

    emitters = {
        "inline_contract": _emit_inline_contract,
        "bounded_authority_update": _emit_bounded_authority_update,
        "vault_accounting": _emit_vault_accounting,
        "transfer_conservation": _emit_transfer_conservation,
        "math_bounds": _emit_math_bounds,
        "vacuous_check": _emit_vacuous_check,
        "lean_repo_audit": _emit_lean_repo_audit,
        "lean_svm_boundary": _emit_lean_svm_boundary,
        "div_before_mul_precision": _emit_div_before_mul_precision,
        "share_inflation_guard": _emit_share_inflation_guard,
        "token2022_fee_conservation": _emit_token2022_fee_conservation,
        "cross_instruction_pause": _emit_cross_instruction_pause,
        "spot_oracle_manipulation": _emit_spot_oracle_manipulation,
        "bounded_vec_liveness": _emit_bounded_vec_liveness,
    }

    for idx, cand in enumerate(candidates, 1):
        spec = cand.get("model_spec", {})
        kind = spec.get("kind") if isinstance(spec, dict) else None
        template = cand.get("template") or kind
        if template in ROOTBIT_TEMPLATES or kind in ROOTBIT_TEMPLATES:
            code, thm_specs, _meta = synthesize_rootbit_lean_model(cand, index=idx)
            thms = [
                (str(t["theorem"]), str(t["status"]), str(t["summary"]))
                for t in thm_specs
            ]
        elif template in RATTLE_TEMPLATES or kind in RATTLE_TEMPLATES:
            code, thm_specs, _meta = synthesize_rattle_lean_model(cand, index=idx)
            thms = [
                (str(t["theorem"]), str(t["status"]), str(t["summary"]))
                for t in thm_specs
            ]
        else:
            emitter = emitters.get(kind)
            if emitter is None:
                continue
            code, thms = emitter(idx, spec)
        safe_id = " ".join(str(cand.get("id", "")).split())
        safe_title = " ".join(str(cand.get("title", "")).split())
        blocks.append(f"-- Candidate {safe_id}: {safe_title}")
        blocks.append(code)
        blocks.append("")
        for thm_name, status, desc in thms:
            manifest.append((cand["id"], thm_name, status, desc))

    if not manifest:
        raise ValueError("none of the approved candidates have a synthesizable Lean 4 model")

    full_source = "\n".join(blocks).rstrip() + "\n"
    audit_lean_source_safety(full_source)
    return full_source, manifest


def _attach_verdict_receipt(
    result: Dict[str, Any],
    proposal: Dict[str, Any],
    verdict_out: Optional[Path] = None,
) -> Dict[str, Any]:
    verdict_text = render_verdict_axioms(result, proposal=proposal)
    result["verdict"] = classify_verdict(result)
    result["verdict_axioms_text"] = verdict_text
    if verdict_out is not None:
        written_path = write_verdict_axioms(verdict_text, Path(verdict_out), overwrite=True)
        result["verdict_axioms_path"] = str(written_path)
    else:
        result["verdict_axioms_path"] = None
    return result


def verify_proposal(
    proposal: Dict[str, Any],
    approval: Dict[str, Any],
    current_source_hashes: Dict[str, str],
    *,
    lean_out: Optional[Path] = None,
    use_llm_repair: bool = False,
    prover_provider: Optional[str] = None,
    prover_model: Optional[str] = None,
    max_repair_attempts: int = 3,
    only_theorems: Optional[Sequence[str]] = None,
    verdict_out: Optional[Path] = None,
    implementation_link: Optional[str] = None,
    core_crate_sha256: Optional[str] = None,
    extracted_lean_sha256: Optional[str] = None,
) -> Dict[str, Any]:
    """Run real Lean 4 typechecking and axiom auditing for an approved verification proposal."""
    approved_ids = set(verify_fv_approval(proposal, approval, current_source_hashes))
    chosen = [c for c in proposal.get("candidates", []) if c["id"] in approved_ids]
    only_prefixes = (
        [str(p).strip() for p in only_theorems if str(p).strip()]
        if only_theorems is not None
        else []
    )
    resolved_core_sha = (
        str(core_crate_sha256).strip()
        if core_crate_sha256 is not None and str(core_crate_sha256).strip()
        else (
            str(proposal.get("core_crate_sha256")).strip()
            if proposal.get("core_crate_sha256")
            else None
        )
    )
    resolved_extracted_sha = (
        str(extracted_lean_sha256).strip()
        if extracted_lean_sha256 is not None and str(extracted_lean_sha256).strip()
        else (
            str(proposal.get("extracted_lean_sha256")).strip()
            if proposal.get("extracted_lean_sha256")
            else None
        )
    )
    explicit_impl_link = (
        str(implementation_link).strip()
        if implementation_link is not None and str(implementation_link).strip()
        else (
            str(proposal.get("implementation_link")).strip()
            if proposal.get("implementation_link")
            else None
        )
    )

    all_rattle_candidates = bool(chosen) and all(
        (
            c.get("template") in RATTLE_TEMPLATES
            or (
                isinstance(c.get("model_spec"), dict)
                and c["model_spec"].get("kind") in RATTLE_TEMPLATES
            )
        )
        for c in chosen
    )

    if not use_llm_repair:
        lean_source, manifest = synthesize_lean_module(chosen)
        if only_prefixes:
            manifest = [
                entry for entry in manifest if _matches_only_filter(entry[1], only_prefixes)
            ]
            if not manifest:
                raise ValueError(
                    "no theorems matched --only filter: " + ", ".join(only_prefixes)
                )
        lean_sha = digest(lean_source.encode("utf-8"))
        lean_cmd, toolchain_label = find_lean_command()

        tmp_dir: Optional[Path] = None
        try:
            if lean_out is not None:
                lean_file = Path(lean_out)
            else:
                tmp_dir = Path(tempfile.mkdtemp(prefix="leancat-lean-"))
                lean_file = tmp_dir / "Verification.lean"
            write_text_nosymlink(lean_file, lean_source, overwrite=True)

            checked = subprocess.run(
                [*lean_cmd, str(lean_file)],
                env=sanitized_lean_env(),
                capture_output=True,
                text=True,
                timeout=90,
            )
            if checked.returncode != 0:
                err_lines = (checked.stderr or checked.stdout).strip().splitlines()[:8]
                raise ValueError("Lean 4 verification failed: " + " | ".join(err_lines))

            axiom_map = parse_axiom_output(checked.stdout)
            results: List[Dict[str, Any]] = []
            for cand_id, thm_name, status, summary in manifest:
                if thm_name not in axiom_map:
                    raise ValueError(f"missing Lean axiom audit output for {thm_name}")
                used_axioms = axiom_map[thm_name]
                if not set(used_axioms).issubset(ALLOWED_AXIOMS):
                    raise ValueError(f"unapproved axioms in {thm_name}: {used_axioms}")
                results.append({
                    "candidate_id": cand_id,
                    "theorem": thm_name,
                    "status": status,
                    "conclusion": summary,
                    "axioms": used_axioms,
                })

            resolved_impl_link = explicit_impl_link or (
                "rattle_direct_lean_translation"
                if all_rattle_candidates
                else "abstract_model_synthesized_from_ir"
            )
            if resolved_impl_link == "aeneas_extracted_rust_implementation":
                not_claimed = [
                    "charon_aeneas_mir_to_lean_translator_soundness",
                    "solana_sbpf_and_anchor_wrapper_verification",
                    "on_chain_deployment_certification",
                ]
            elif resolved_impl_link == "rattle_direct_lean_translation":
                not_claimed = [
                    "rattle_mir_to_sbpf_compiler_lowering",
                    "solana_extern_syscall_and_bpf_runtime_verification",
                    "on_chain_deployment_certification",
                ]
            else:
                not_claimed = [
                    "compiler_verified_rust_to_lean_equivalence",
                    "solana_bpf_runtime_verification",
                    "on_chain_deployment_certification",
                ]
            out_result: Dict[str, Any] = {
                "format": "leancat.verify-result.v1",
                "scope": "abstract_model_verified_in_lean4",
                "implementation_link": resolved_impl_link,
                "proposal_sha256": proposal["proposal_sha256"],
                "audit_sha256": proposal["audit_sha256"],
                "source_sha256": current_source_hashes,
                "lean_toolchain": toolchain_label,
                "lean_model_sha256": lean_sha,
                "lean_model_path": str(lean_out) if lean_out else None,
                "results": results,
                "not_claimed": not_claimed,
            }
            if resolved_core_sha:
                out_result["core_crate_sha256"] = resolved_core_sha
            if resolved_extracted_sha:
                out_result["extracted_lean_sha256"] = resolved_extracted_sha
            return _attach_verdict_receipt(out_result, proposal, verdict_out=verdict_out)
        finally:
            if tmp_dir and tmp_dir.exists():
                shutil.rmtree(tmp_dir, ignore_errors=True)

    # LLM proof-repair enabled path
    from leancat.config import resolve_role_route
    from leancat.harness import run_lean_proof_repair

    resolved_provider, resolved_model = resolve_role_route(
        "prover", provider=prover_provider, model=prover_model
    )
    lean_cmd, toolchain_label = find_lean_command()

    custom_candidates: List[Dict[str, Any]] = []
    synth_candidates: List[Dict[str, Any]] = []
    for cand in chosen:
        spec = cand.get("model_spec") or {}
        if isinstance(spec, dict) and spec.get("frozen_spec_lean"):
            custom_candidates.append(cand)
        else:
            synth_candidates.append(cand)

    results = []
    combined_sources: List[str] = []
    repair_runs: List[Dict[str, Any]] = []

    if synth_candidates:
        try:
            lean_source, manifest = synthesize_lean_module(synth_candidates)
        except ValueError:
            if not custom_candidates:
                raise
            lean_source, manifest = "", []

        if manifest and only_prefixes:
            manifest = [
                entry for entry in manifest if _matches_only_filter(entry[1], only_prefixes)
            ]

        if manifest:
            tmp_dir = Path(tempfile.mkdtemp(prefix="leancat-lean-"))
            try:
                lean_file = tmp_dir / "Verification.lean"
                write_text_nosymlink(lean_file, lean_source, overwrite=True)
                checked = subprocess.run(
                    [*lean_cmd, str(lean_file)],
                    env=sanitized_lean_env(),
                    capture_output=True,
                    text=True,
                    timeout=90,
                )
            finally:
                shutil.rmtree(tmp_dir, ignore_errors=True)

            if checked.returncode == 0:
                axiom_map = parse_axiom_output(checked.stdout)
                for cand_id, thm_name, status, summary in manifest:
                    if thm_name not in axiom_map:
                        raise ValueError(f"missing Lean axiom audit output for {thm_name}")
                    used_axioms = axiom_map[thm_name]
                    if not set(used_axioms).issubset(ALLOWED_AXIOMS):
                        raise ValueError(f"unapproved axioms in {thm_name}: {used_axioms}")
                    results.append({
                        "candidate_id": cand_id,
                        "theorem": thm_name,
                        "status": status,
                        "conclusion": summary,
                        "axioms": used_axioms,
                    })
                combined_sources.append(lean_source)
            else:
                target_thms = [thm for _, thm, _, _ in manifest]
                repaired = run_lean_proof_repair(
                    lean_source,
                    target_thms,
                    provider=resolved_provider,
                    model=resolved_model,
                    max_attempts=max_repair_attempts,
                    only_theorems=only_prefixes or None,
                )
                repair_runs.append({
                    "candidate_id": ",".join(sorted({cid for cid, _, _, _ in manifest})),
                    "status": repaired["status"],
                    "attempts": repaired["attempts"],
                    "provider": repaired["provider"],
                    "model": repaired["model"],
                    "spec_sha256": repaired["spec_sha256"],
                    "lean_sha256": repaired["lean_sha256"],
                    "last_error": repaired["last_error"],
                    "goal_trace": repaired.get("goal_trace", []),
                })
                if repaired["status"] != "proved":
                    raise ValueError(
                        "Lean 4 verification failed after LLM proof repair: "
                        + str(repaired.get("last_error") or "unknown error")
                    )
                for cand_id, thm_name, status, summary in manifest:
                    results.append({
                        "candidate_id": cand_id,
                        "theorem": thm_name,
                        "status": status,
                        "conclusion": f"{summary} (repaired via {repaired['provider']}:{repaired['model']})",
                        "axioms": repaired["axioms"][thm_name],
                        "prover": {
                            "provider": repaired["provider"],
                            "model": repaired["model"],
                            "attempts": repaired["attempts"],
                            "spec_sha256": repaired["spec_sha256"],
                        },
                    })
                combined_sources.append(repaired["lean_source"])

    for cand in custom_candidates:
        spec = cand.get("model_spec") or {}
        frozen_spec = str(spec.get("frozen_spec_lean", ""))
        thm_names = [str(t) for t in (spec.get("theorem_names") or []) if str(t).strip()]
        if only_prefixes:
            thm_names = [t for t in thm_names if _matches_only_filter(t, only_prefixes)]
            if not thm_names:
                continue
        repaired = run_lean_proof_repair(
            frozen_spec,
            thm_names,
            provider=resolved_provider,
            model=resolved_model,
            max_attempts=max_repair_attempts,
            only_theorems=only_prefixes or None,
        )
        repair_runs.append({
            "candidate_id": cand["id"],
            "status": repaired["status"],
            "attempts": repaired["attempts"],
            "provider": repaired["provider"],
            "model": repaired["model"],
            "spec_sha256": repaired["spec_sha256"],
            "lean_sha256": repaired["lean_sha256"],
            "last_error": repaired["last_error"],
            "goal_trace": repaired.get("goal_trace", []),
        })
        if repaired["status"] == "proved":
            combined_sources.append(repaired["lean_source"])
            for thm_name in thm_names:
                results.append({
                    "candidate_id": cand["id"],
                    "theorem": thm_name,
                    "status": "proved",
                    "conclusion": (
                        f"Frozen specification theorem proved in Lean 4 "
                        f"(repaired via {repaired['provider']}:{repaired['model']}, "
                        f"attempts={repaired['attempts']})"
                    ),
                    "axioms": repaired["axioms"][thm_name],
                    "prover": {
                        "provider": repaired["provider"],
                        "model": repaired["model"],
                        "attempts": repaired["attempts"],
                        "spec_sha256": repaired["spec_sha256"],
                    },
                })
        else:
            for thm_name in thm_names:
                results.append({
                    "candidate_id": cand["id"],
                    "theorem": thm_name,
                    "status": "failed",
                    "conclusion": f"LLM proof repair failed: {repaired['last_error']}",
                    "axioms": [],
                    "prover": {
                        "provider": repaired["provider"],
                        "model": repaired["model"],
                        "attempts": repaired["attempts"],
                        "spec_sha256": repaired["spec_sha256"],
                    },
                })

    if not results:
        if only_prefixes:
            raise ValueError("no theorems matched --only filter: " + ", ".join(only_prefixes))
        raise ValueError("none of the approved candidates have a synthesizable or repairable Lean 4 model")

    final_lean = "\n\n".join(src.rstrip() for src in combined_sources if src.strip()) + "\n"
    lean_sha = digest(final_lean.encode("utf-8")) if combined_sources else ""
    if lean_out is not None and combined_sources:
        write_text_nosymlink(Path(lean_out), final_lean, overwrite=True)

    default_repair_link = (
        "abstract_model_with_llm_proof_repair"
        if repair_runs
        else (
            "rattle_direct_lean_translation"
            if all_rattle_candidates
            else "abstract_model_synthesized_from_ir"
        )
    )
    resolved_repair_link = explicit_impl_link or default_repair_link
    if resolved_repair_link == "aeneas_extracted_rust_implementation":
        repair_not_claimed = [
            "charon_aeneas_mir_to_lean_translator_soundness",
            "solana_sbpf_and_anchor_wrapper_verification",
            "on_chain_deployment_certification",
        ]
    elif resolved_repair_link == "rattle_direct_lean_translation":
        repair_not_claimed = [
            "rattle_mir_to_sbpf_compiler_lowering",
            "solana_extern_syscall_and_bpf_runtime_verification",
            "on_chain_deployment_certification",
        ]
    else:
        repair_not_claimed = [
            "compiler_verified_rust_to_lean_equivalence",
            "solana_bpf_runtime_verification",
            "on_chain_deployment_certification",
        ]
    out_repair_result: Dict[str, Any] = {
        "format": "leancat.verify-result.v1",
        "scope": "abstract_model_verified_in_lean4",
        "implementation_link": resolved_repair_link,
        "proposal_sha256": proposal["proposal_sha256"],
        "audit_sha256": proposal["audit_sha256"],
        "source_sha256": current_source_hashes,
        "lean_toolchain": toolchain_label,
        "lean_model_sha256": lean_sha,
        "lean_model_path": str(lean_out) if (lean_out and combined_sources) else None,
        "results": results,
        "llm_repair": {
            "enabled": True,
            "used": bool(repair_runs),
            "provider": resolved_provider,
            "model": resolved_model,
            "max_attempts": max_repair_attempts,
            "runs": repair_runs,
        },
        "not_claimed": repair_not_claimed,
    }
    if resolved_core_sha:
        out_repair_result["core_crate_sha256"] = resolved_core_sha
    if resolved_extracted_sha:
        out_repair_result["extracted_lean_sha256"] = resolved_extracted_sha
    return _attach_verdict_receipt(out_repair_result, proposal, verdict_out=verdict_out)


def prove_fixture(hashes: Dict[str, str], plan_sha: str, runner: Any = None) -> Dict[str, Any]:
    """Legacy fixed-fixture Lean check for the 4 built-in synthetic eval cases."""
    fixture = FIXTURES.get(hashes.get("transition.txt", ""))
    if fixture is None or hashes.get("spec.md") != SOURCE_SPECS[fixture[0]]:
        raise ValueError("no trusted Lean fixture is mapped to these exact inputs")
    family, case = fixture
    model_path, expected_hash = MODELS[family]
    model_hash = digest((ROOT / model_path).read_bytes())
    if model_hash != expected_hash:
        raise ValueError("the reviewed Lean model changed; the fixture mapping must be reviewed again")
    run_fn = runner or subprocess.run
    checked = run_fn(
        ["sh", str(ROOT / "scripts/check-demo.sh"), family],
        cwd=ROOT,
        env=sanitized_lean_env(),
        timeout=60,
        capture_output=True,
        text=True,
    )
    if checked.returncode:
        raise ValueError("pinned Lean check failed; run demo-check to inspect the error")
    reports = parse_axiom_output(checked.stdout)
    if any(
        theorem not in reports or not set(reports[theorem]).issubset(ALLOWED_AXIOMS)
        for theorem, _ in case
    ):
        raise ValueError("expected theorem or approved axiom evidence is missing")
    return {
        "format": "leancat.fixture-result.v1",
        "scope": "fixed_reference_model_only",
        "plan_sha256": plan_sha,
        "source_sha256": hashes,
        "lean_model_sha256": model_hash,
        "lean_model_path": model_path,
        "implementation_link": "not_established",
        "lean_toolchain": (
            (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
            if (ROOT / "lean-toolchain").is_file()
            else DEFAULT_LEAN_TOOLCHAIN
        ),
        "results": [
            {"theorem": theorem, "conclusion": outcome, "axioms": reports[theorem]}
            for theorem, outcome in case
        ],
        "not_claimed": [
            "proof_of_all_plan_properties",
            "source_to_model_equivalence",
            "verification_of_a_solana_program",
        ],
    }
