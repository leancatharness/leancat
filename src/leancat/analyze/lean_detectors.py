"""Deterministic Lean 4 soundness, trust-boundary, and proof-audit detectors."""
from __future__ import annotations

from collections import defaultdict
from pathlib import PurePosixPath
import re
from typing import Dict, List

from leancat.analyze.detectors import AuditFinding, EvidenceRef
from leancat.analyze.lean_parser import LeanDecl, LeanIR, LeanMarker

RUNTIME_FFI_DIRS = frozenset({
    "rt",
    "runtime",
    "native",
    "ffi",
    "sys",
    "os",
    "leanc",
    "client",
    "cli",
    "bin",
    "tools",
    "scripts",
    "driver",
})

RUNTIME_FFI_STEMS = frozenset({
    "sys",
    "rt",
    "ffi",
    "host",
    "leanchost",
    "native",
    "main",
    "cli",
    "net",
    "io",
})

RAW_PTR_FFI_RE = re.compile(r"\b(?:ptr|ofptr|addr|ofaddr|rawptr|memcpy|memmove|cast)\b|_ptr\b|_ofptr\b", re.IGNORECASE)


def _is_runtime_or_ffi_path(relpath: str) -> bool:
    p = PurePosixPath(relpath)
    parts = [part.lower() for part in p.parts[:-1]]
    if any(part in RUNTIME_FFI_DIRS for part in parts):
        return True
    return p.stem.lower() in RUNTIME_FFI_STEMS


def _has_raw_pointer_ffi(items: List[LeanMarker]) -> bool:
    return any(RAW_PTR_FFI_RE.search(m.snippet) for m in items)


def _snippet(files: Dict[str, str], relpath: str, line: int) -> str:
    lines = files.get(relpath, "").splitlines()
    if 1 <= line <= len(lines):
        return lines[line - 1].strip()
    return ""


def _check_sorry_and_admit(ir: LeanIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    by_file: Dict[str, List[LeanMarker]] = defaultdict(list)
    for m in ir.markers_of("sorry", "admit"):
        by_file[m.file].append(m)

    for relpath, items in sorted(by_file.items()):
        decls = sorted({m.enclosing_decl for m in items if m.enclosing_decl})
        decl_hint = f" (affecting {', '.join(decls[:4])})" if decls else ""
        findings.append(
            AuditFinding(
                id="",
                rule_id="LEAN-001",
                title=f"Unproved `sorry`/`admit` placeholder(s) in `{relpath}` ({len(items)} occurrence(s))",
                severity="critical",
                category="Proof Soundness / Incomplete Proof",
                confidence="high",
                source="static_analyzer",
                summary=f"`{relpath}` contains {len(items)} `sorry`/`admit` placeholder(s){decl_hint}.",
                root_cause=(
                    "`sorry` and `admit` introduce the unsound axiom `sorryAx`, allowing any theorem statement "
                    "(including `False`) to typecheck without a real proof."
                ),
                attack_scenario=(
                    "A protocol invariant or safety theorem may appear proved while hiding a false statement or "
                    "unverified edge case behind `sorryAx`."
                ),
                recommendation=(
                    "Replace every `sorry`/`admit` with a complete proof and enforce `-DwarningAsError=true` plus "
                    "`#print axioms` CI checks rejecting `sorryAx`."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale="Discharge all remaining proof obligations and re-verify zero `sorryAx` via `#print axioms`.",
                evidence=[EvidenceRef(m.file, m.line, m.snippet) for m in items[:5]],
            )
        )
    return findings


def _check_custom_axioms(ir: LeanIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    by_file: Dict[str, List[LeanDecl]] = defaultdict(list)
    for ax in ir.axioms:
        by_file[ax.file].append(ax)

    for relpath, items in sorted(by_file.items()):
        names = ", ".join(f"`{a.name}`" for a in items[:5])
        extra = f" (+{len(items) - 5} more)" if len(items) > 5 else ""
        findings.append(
            AuditFinding(
                id="",
                rule_id="LEAN-002",
                title=f"Custom `axiom` declaration(s) in `{relpath}` ({len(items)} axiom(s))",
                severity="high",
                category="Trust Boundary / Unverified Axioms",
                confidence="high",
                source="static_analyzer",
                summary=f"`{relpath}` declares {len(items)} custom axiom(s): {names}{extra}.",
                root_cause=(
                    "Every custom `axiom` is accepted by the Lean 4 kernel without proof. If an axiom is inconsistent "
                    "or misaligned with the target Solana/runtime semantics, downstream proofs can become vacuous or unsound."
                ),
                attack_scenario=(
                    "An over-strong or buggy external-runtime axiom masks a real on-chain exploit that violates the "
                    "assumed precondition on Solana mainnet."
                ),
                recommendation=(
                    "Audit every custom axiom carefully: convert provable axioms into `theorem`s, keep unavoidable "
                    "external-interface axioms minimal and isolated in a dedicated trust-boundary file, and document them explicitly."
                ),
                fv_recommendation="verify_in_lean",
                fv_rationale="Inspect transitive `#print axioms` dependencies of top-level security theorems against a reviewed allowlist.",
                evidence=[EvidenceRef(a.file, a.line, a.signature) for a in items[:5]],
            )
        )
    return findings


def _check_kernel_escapes(ir: LeanIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []

    specs = (
        (
            "implemented_by",
            "`@[implemented_by]` runtime override",
            "Trust Boundary / Kernel Escape",
            "At runtime, Lean executes a different function than the one verified by the kernel — a classic formal-verification mismatch vector.",
            "Compiled or executed protocol behavior diverges from the Lean definition verified by theorems.",
            "Remove `@[implemented_by]` from verified protocol logic, or prove behavioral equivalence between the specification and runtime implementation.",
            "verify_in_lean",
            "Confirm no verified protocol function silently swaps implementations via `@[implemented_by]`.",
        ),
        (
            "extern",
            "`@[extern]` FFI binding",
            "Trust Boundary / FFI Surface",
            "Calls unverified foreign (C/native) code outside the Lean kernel; memory safety, reference counting, and functional correctness are not checked by Lean.",
            "A memory-safety, refcount, lifetime, or ABI mismatch bug in the foreign symbol can cause UB or diverge from Lean-level assumptions.",
            "Audit the underlying C/native FFI symbol(s) for memory safety, Lean object refcount/lifetime invariants, and bounds checks; isolate FFI behind minimal audited wrappers.",
            "patch_only",
            "Foreign C/native implementations sit outside the Lean kernel and must be audited at the FFI/C boundary.",
        ),
        (
            "native_decide",
            "`native_decide` compiler-trusted proof",
            "Trust Boundary / Kernel Escape",
            "`native_decide` adds `Lean.ofReduceBool` / `Lean.trustCompiler` to the trusted computing base instead of checking reduction inside the Lean kernel.",
            "A compiler or evaluator bug can allow an invalid theorem to typecheck without kernel-checked reduction.",
            "Replace `native_decide` with kernel-checked `decide`, `omega`, or `simp` tactics and verify zero `Lean.ofReduceBool` via `#print axioms`.",
            "verify_in_lean",
            "Verify whether top-level theorems depend on `Lean.ofReduceBool`/`Lean.trustCompiler` via `#print axioms`.",
        ),
    )

    for kind, label, category, risk, attack, rec, fv_rec, fv_rat in specs:
        items = ir.markers_of(kind)
        if not items:
            continue
        by_file: Dict[str, List[LeanMarker]] = defaultdict(list)
        for m in items:
            by_file[m.file].append(m)
        for relpath, fitems in sorted(by_file.items()):
            severity = "high"
            file_label = label
            file_rec = rec
            if kind == "extern" and _is_runtime_or_ffi_path(relpath):
                if _has_raw_pointer_ffi(fitems):
                    severity = "medium"
                    file_label = "`@[extern]` raw-pointer FFI binding"
                    file_rec = (
                        "Audit raw pointer/address conversions in the C/native FFI layer for reference-counting, "
                        "lifetime safety, and ensure untrusted inputs can never reach pointer-casting functions."
                    )
                else:
                    severity = "low"
                    file_label = "`@[extern]` runtime FFI binding"
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="LEAN-003",
                    title=f"{file_label} in `{relpath}` ({len(fitems)} occurrence(s))",
                    severity=severity,
                    category=category,
                    confidence="high",
                    source="static_analyzer",
                    summary=f"`{relpath}` uses {file_label} ({len(fitems)} occurrence(s)).",
                    root_cause=risk,
                    attack_scenario=attack,
                    recommendation=file_rec,
                    fv_recommendation=fv_rec,
                    fv_rationale=fv_rat,
                    evidence=[EvidenceRef(m.file, m.line, m.snippet) for m in fitems[:5]],
                )
            )

    # 2. unsafe declarations
    if ir.unsafe_decls:
        by_file_u: Dict[str, List[LeanDecl]] = defaultdict(list)
        for d in ir.unsafe_decls:
            by_file_u[d.file].append(d)
        for relpath, uitems in sorted(by_file_u.items()):
            findings.append(
                AuditFinding(
                    id="",
                    rule_id="LEAN-003",
                    title=f"`unsafe` Lean declaration(s) in `{relpath}` ({len(uitems)})",
                    severity="high",
                    category="Trust Boundary / Kernel Escape",
                    confidence="high",
                    source="static_analyzer",
                    summary=f"`{relpath}` contains {len(uitems)} `unsafe` declaration(s).",
                    root_cause="`unsafe` declarations disable Lean's termination, positivity, and type-safety soundness checks.",
                    attack_scenario="Soundness guarantees may not hold for runtime paths crossing `unsafe` definitions.",
                    recommendation="Eliminate `unsafe` from protocol and proof modules, or confine it to audited tooling/CLI code.",
                    fv_recommendation="patch_only",
                    fv_rationale="Remove `unsafe` from verified protocol modules directly.",
                    evidence=[EvidenceRef(d.file, d.line, d.signature) for d in uitems[:5]],
                )
            )
    return findings


def _check_partial_defs(ir: LeanIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    by_file: Dict[str, List[LeanDecl]] = defaultdict(list)
    for d in ir.partial_defs:
        by_file[d.file].append(d)
    for relpath, items in sorted(by_file.items()):
        names = ", ".join(f"`{d.name}`" for d in items[:4])
        is_runtime = _is_runtime_or_ffi_path(relpath) or all("IO" in d.signature for d in items)
        severity = "low" if is_runtime else "medium"
        findings.append(
            AuditFinding(
                id="",
                rule_id="LEAN-004",
                title=f"`partial def` bypasses termination checking in `{relpath}` ({len(items)})",
                severity=severity,
                category="Termination & Reduction",
                confidence="high",
                source="static_analyzer",
                summary=f"`{relpath}` defines {len(items)} `partial def`(s): {names}.",
                root_cause=(
                    "`partial def` skips Lean's termination proof and makes the definition opaque to the kernel, "
                    "preventing direct definitional reasoning and risking non-termination / compute-unit exhaustion."
                ),
                attack_scenario="Adversarial inputs could trigger unbounded recursion or prevent proving properties directly over the executable function.",
                recommendation=(
                    "Expected for IO/runtime event loops; confirm bounded iteration/timeouts for untrusted inputs."
                    if is_runtime
                    else "Convert protocol-critical `partial def`s to total definitions with explicit fuel or `termination_by` measures."
                ),
                fv_recommendation="patch_only" if is_runtime else "verify_in_lean",
                fv_rationale=(
                    "Runtime IO loops are audited operationally rather than via structural termination proofs."
                    if is_runtime
                    else "Proving termination turns `partial def` into a kernel-transparent total function."
                ),
                evidence=[EvidenceRef(d.file, d.line, d.signature) for d in items[:4]],
            )
        )
    return findings


def _check_opaques(ir: LeanIR) -> List[AuditFinding]:
    findings: List[AuditFinding] = []
    if not ir.opaques:
        return findings
    by_file: Dict[str, List[LeanDecl]] = defaultdict(list)
    for d in ir.opaques:
        by_file[d.file].append(d)
    for relpath, items in sorted(by_file.items()):
        findings.append(
            AuditFinding(
                id="",
                rule_id="LEAN-005",
                title=f"`opaque` declaration(s) in `{relpath}` ({len(items)})",
                severity="low",
                category="Proof Transparency",
                confidence="medium",
                source="static_analyzer",
                summary=f"`{relpath}` uses {len(items)} `opaque` declaration(s).",
                root_cause="`opaque` hides the definition body from the kernel; downstream proofs can only use explicitly proved interface lemmas.",
                attack_scenario="Mismatch between opaque wrapper semantics and expected runtime behavior if interface lemmas are incomplete.",
                recommendation="Confirm each `opaque` definition has complete, non-vacuous specification lemmas.",
                fv_recommendation="verify_in_lean",
                fv_rationale="Verify interface lemmas covering both safety and reachability for opaque abstractions.",
                evidence=[EvidenceRef(d.file, d.line, d.signature) for d in items[:4]],
            )
        )
    return findings


def _check_missing_axiom_audit(ir: LeanIR) -> List[AuditFinding]:
    if not ir.theorems or ir.markers_of("print_axioms"):
        return []
    first = ir.theorems[0]
    return [
        AuditFinding(
            id="",
            rule_id="LEAN-006",
            title="No `#print axioms` verification gate found in Lean 4 proof suite",
            severity="low",
            category="Verification Hygiene",
            confidence="high",
            source="static_analyzer",
            summary=(
                f"Found {len(ir.theorems)} theorem/lemma declaration(s) across {len(ir.files)} Lean file(s), "
                f"but no `#print axioms` audit commands."
            ),
            root_cause=(
                "Without checking `#print axioms` on top-level protocol theorems, transitive dependencies on "
                "`sorryAx`, `Lean.ofReduceBool`, or unexpected custom axioms can slip in unnoticed."
            ),
            attack_scenario="A refactored helper or dependency silently introduces an unverified axiom into a headline security theorem.",
            recommendation=(
                "Add a dedicated `AxiomCheck.lean` (or CI check) running `#print axioms` on every headline theorem "
                "and asserting the output is a subset of `{propext, Quot.sound, Classical.choice}`."
            ),
            fv_recommendation="verify_in_lean",
            fv_rationale="LEAN CAT can automate transitive `#print axioms` auditing across all top-level protocol theorems.",
            evidence=[EvidenceRef(first.file, first.line, first.signature)],
        )
    ]


def _check_missing_toolchain(ir: LeanIR) -> List[AuditFinding]:
    if ir.toolchain or len(ir.files) < 2:
        return []
    first_file = sorted(ir.files.keys())[0]
    return [
        AuditFinding(
            id="",
            rule_id="LEAN-007",
            title="Missing pinned `lean-toolchain` file",
            severity="low",
            category="Reproducibility",
            confidence="high",
            source="static_analyzer",
            summary=f"Multi-file Lean project ({len(ir.files)} files) has no pinned `lean-toolchain`.",
            root_cause="Lean 4 tactics, kernel flags, and standard libraries evolve between releases.",
            attack_scenario="Proofs fail to reproduce or behave differently across reviewer environments.",
            recommendation="Commit a pinned `lean-toolchain` (e.g., `leanprover/lean4:v4.x.y`) and `lake-manifest.json`.",
            fv_recommendation="patch_only",
            fv_rationale="Pin the Lean toolchain in repository configuration.",
            evidence=[EvidenceRef(first_file, 1, _snippet(ir.files, first_file, 1))],
        )
    ]


def run_lean_detectors(ir: LeanIR) -> List[AuditFinding]:
    """Run all deterministic Lean 4 soundness and trust-boundary detectors."""
    if not ir.files:
        return []
    findings: List[AuditFinding] = []
    findings.extend(_check_sorry_and_admit(ir))
    findings.extend(_check_custom_axioms(ir))
    findings.extend(_check_kernel_escapes(ir))
    findings.extend(_check_partial_defs(ir))
    findings.extend(_check_opaques(ir))
    findings.extend(_check_missing_axiom_audit(ir))
    findings.extend(_check_missing_toolchain(ir))
    return findings
