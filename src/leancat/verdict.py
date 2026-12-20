"""Rattle-inspired `.verdict.axioms` trust receipt renderer and symlink-safe writer."""
from __future__ import annotations

import errno
import os
import re
import stat
from pathlib import Path
from typing import Any, Dict, List, Optional, Set

VERDICT_FORMAT = "leancat.verdict.axioms.v1"

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})
FORBIDDEN_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})

_CONTROL_RE = re.compile(r"[\x00-\x1f\x7f]+")


def _sanitize_line(value: Any, default: str = "") -> str:
    """Collapse control characters and newlines so untrusted strings cannot forge receipt sections."""
    if value is None:
        return default
    cleaned = _CONTROL_RE.sub(" ", str(value)).strip()
    return cleaned if cleaned else default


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
    """Reject symlink targets and unsafe symlink ancestor directories."""
    if path.is_symlink() and not _is_macos_system_symlink(path):
        raise ValueError(f"refusing to write verdict receipt through symlink: {path}")
    abs_path = Path(os.path.abspath(str(path)))
    if abs_path.is_symlink() and not _is_macos_system_symlink(abs_path):
        raise ValueError(f"refusing to write verdict receipt through symlink: {path}")
    for ancestor in abs_path.parents:
        if ancestor == Path(ancestor.anchor):
            break
        if ancestor.is_symlink() and not _is_macos_system_symlink(ancestor):
            raise ValueError(
                f"refusing to traverse symlink ancestor directory: {ancestor}"
            )


def classify_verdict(verify_result: Dict[str, Any]) -> str:
    """Classify a Lean 4 verification result into VERIFIED_NO_SORRY, COUNTEREXAMPLE_PROVED, or FAILED."""
    if not isinstance(verify_result, dict):
        return "FAILED"
    top_status = str(verify_result.get("status", "")).strip().lower()
    if top_status in {"failed", "refinement_drift_detected", "toolchain_unavailable", "error"}:
        return "FAILED"
    raw_results = verify_result.get("results")
    if not isinstance(raw_results, list) or not raw_results:
        return "FAILED"

    results = [r for r in raw_results if isinstance(r, dict)]
    if not results:
        return "FAILED"

    saw_counterexample = False
    for entry in results:
        status = str(entry.get("status", "")).strip().lower()
        raw_axioms = entry.get("axioms")
        if raw_axioms is None:
            axioms: List[str] = []
        elif isinstance(raw_axioms, (list, tuple, set)):
            axioms = [str(a).strip() for a in raw_axioms if str(a).strip()]
        else:
            return "FAILED"

        for ax in axioms:
            if ax in FORBIDDEN_AXIOMS or ax not in ALLOWED_AXIOMS:
                return "FAILED"

        if status == "disproved_in_model":
            saw_counterexample = True
        elif status != "proved":
            return "FAILED"

    return "COUNTEREXAMPLE_PROVED" if saw_counterexample else "VERIFIED_NO_SORRY"


def render_verdict_axioms(
    verify_result: Dict[str, Any],
    *,
    audit_report: Optional[Dict[str, Any]] = None,
    proposal: Optional[Dict[str, Any]] = None,
) -> str:
    """Render a deterministic, human-auditable `leancat.verdict.axioms.v1` trust receipt."""
    vr = verify_result if isinstance(verify_result, dict) else {}
    prop = proposal if isinstance(proposal, dict) else {}
    audit = audit_report if isinstance(audit_report, dict) else {}

    verdict = classify_verdict(vr)
    proposal_sha = _sanitize_line(
        vr.get("proposal_sha256") or prop.get("proposal_sha256") or vr.get("plan_sha256"),
        "none",
    )
    audit_sha = _sanitize_line(
        vr.get("audit_sha256") or audit.get("audit_sha256") or prop.get("audit_sha256"),
        "none",
    )
    lean_model_sha = _sanitize_line(vr.get("lean_model_sha256"), "none")
    lean_toolchain = _sanitize_line(vr.get("lean_toolchain"), "unknown")
    implementation_link = _sanitize_line(vr.get("implementation_link"), "unknown")
    core_crate_sha = _sanitize_line(vr.get("core_crate_sha256") or prop.get("core_crate_sha256"))
    extracted_lean_sha = _sanitize_line(
        vr.get("extracted_lean_sha256") or prop.get("extracted_lean_sha256")
    )

    source_hashes_raw = (
        vr.get("source_sha256")
        or prop.get("source_sha256")
        or audit.get("source_sha256")
        or {}
    )
    source_hashes: Dict[str, str] = {}
    source_bundle_sha = ""
    if isinstance(source_hashes_raw, dict):
        for k, v in sorted(source_hashes_raw.items(), key=lambda kv: str(kv[0])):
            sk = _sanitize_line(k)
            sv = _sanitize_line(v)
            if sk and sv:
                source_hashes[sk] = sv
    elif isinstance(source_hashes_raw, str):
        source_bundle_sha = _sanitize_line(source_hashes_raw)

    lines: List[str] = [
        f"FORMAT: {VERDICT_FORMAT}",
        f"VERDICT: {verdict}",
        f"proposal_sha256: {proposal_sha}",
        f"audit_sha256: {audit_sha}",
        f"lean_model_sha256: {lean_model_sha}",
        f"lean_toolchain: {lean_toolchain}",
        f"implementation_link: {implementation_link}",
    ]
    if core_crate_sha:
        lines.append(f"CORE_CRATE_SHA256: {core_crate_sha}")
    if extracted_lean_sha:
        lines.append(f"EXTRACTED_LEAN_SHA256: {extracted_lean_sha}")
    lines.append("source_sha256:")
    if source_hashes:
        for fname, sha in source_hashes.items():
            lines.append(f"  {fname}: {sha}")
    elif source_bundle_sha:
        lines.append(f"  bundle: {source_bundle_sha}")
    else:
        lines.append("  (none)")

    lines.append("")
    lines.append("[THEOREMS]")

    raw_results = vr.get("results")
    results = [r for r in raw_results if isinstance(r, dict)] if isinstance(raw_results, list) else []
    observed_custom_axioms: List[str] = []
    verified_cand_ids: Set[str] = set()

    if not results:
        lines.append("- (none)")
    else:
        for entry in results:
            thm = _sanitize_line(entry.get("theorem"), "<unnamed>")
            status = _sanitize_line(entry.get("status"), "unknown").lower()
            cand_id = _sanitize_line(entry.get("candidate_id"))
            if cand_id:
                verified_cand_ids.add(cand_id)

            raw_axioms = entry.get("axioms")
            if isinstance(raw_axioms, (list, tuple, set)):
                axioms = [_sanitize_line(a) for a in raw_axioms if _sanitize_line(a)]
            else:
                axioms = []

            unapproved = [ax for ax in axioms if ax in FORBIDDEN_AXIOMS or ax not in ALLOWED_AXIOMS]
            for ax in unapproved:
                if ax not in observed_custom_axioms:
                    observed_custom_axioms.append(ax)

            axioms_str = ", ".join(axioms) if axioms else "none"
            row = f"- {thm} | status={status} | axioms={axioms_str}"
            if unapproved:
                row += f" | VIOLATION={','.join(unapproved)}"
            lines.append(row)

    lines.append("")
    lines.append("[EXTERNAL_TRUST_BOUNDARY]")
    boundary_items: List[str] = []
    seen_boundary: Set[str] = set()

    def _add_boundary(item: str) -> None:
        cleaned = _sanitize_line(item)
        if cleaned and cleaned not in seen_boundary:
            seen_boundary.add(cleaned)
            boundary_items.append(cleaned)

    if implementation_link == "aeneas_extracted_rust_implementation":
        _add_boundary(
            f"Implementation linkage: {implementation_link} "
            "(Lean 4 kernel verifies theorems directly against Aeneas-extracted Rust core definitions; "
            "Charon/Aeneas MIR-to-Lean translation soundness is assumed external to the Lean 4 kernel)."
        )
        _add_boundary(
            "Solana sBPF/Anchor runtime wrapper: thin Anchor/Solana account deserialization, "
            "Signer signature checks, PDA derivation, and sBPF runtime semantics outside the pure-Rust core "
            "are assumed external to the Lean 4 kernel."
        )
    elif implementation_link == "rattle_direct_lean_translation":
        _add_boundary(
            f"Implementation linkage: {implementation_link} "
            "(Lean 4 kernel checks theorems synthesized directly from Rattle (.rt) source functions "
            "and native requires/ensures contracts; Rattle-to-Lean correspondence is external to the Lean 4 kernel)."
        )
        _add_boundary(
            "Unverified MIR-to-sBPF lowering: Rattle compiler MIR-to-sBPF bytecode lowering and "
            "Solana sBPF VM execution semantics are assumed external to the Lean 4 kernel."
        )
        _add_boundary(
            "External Solana syscalls (extern sol::*): FFI declarations, sol_* syscalls, CPI dispatch, "
            "and runtime account deserialization are assumed external to the Lean 4 kernel."
        )
    elif implementation_link == "refinement_drift_detected":
        _add_boundary(
            f"Implementation linkage: {implementation_link} "
            "(Refinement drift or forbidden Lean markers detected between pure-Rust core and extracted Lean 4 definitions; verification rejected)."
        )
        refinement = vr.get("refinement")
        if isinstance(refinement, dict):
            for reason in refinement.get("drift_reasons") or []:
                _add_boundary(f"Refinement drift: {reason}")
        _add_boundary(
            "Solana/Anchor runtime: Anchor account deserialization, Signer signature checks, PDA derivation, "
            "and sBPF runtime semantics are assumed external to the Lean 4 kernel."
        )
    else:
        _add_boundary(
            f"Implementation linkage: {implementation_link} "
            "(Lean kernel checks the verified Lean 4 model; Rust-to-Lean correspondence is external unless compiler-extracted)."
        )
        _add_boundary(
            "Solana/Anchor runtime: Anchor account deserialization, Signer signature checks, PDA derivation, "
            "and sBPF runtime semantics are assumed external to the Lean 4 kernel."
        )

    if observed_custom_axioms:
        _add_boundary(
            "Unapproved kernel axioms detected in verified theorems: "
            + ", ".join(observed_custom_axioms)
        )

    if audit:
        lean_summary = audit.get("lean_summary")
        if isinstance(lean_summary, dict):
            ext_cnt = int(lean_summary.get("extern_count", 0) or 0)
            imp_cnt = int(lean_summary.get("implemented_by_count", 0) or 0)
            unsafe_cnt = int(lean_summary.get("unsafe_count", 0) or 0)
            nd_cnt = int(lean_summary.get("native_decide_count", 0) or 0)
            ax_cnt = int(lean_summary.get("custom_axiom_count", 0) or 0)
            if ext_cnt or imp_cnt or unsafe_cnt or nd_cnt:
                _add_boundary(
                    f"Audited Lean 4 sources contain kernel/FFI boundary markers: "
                    f"extern={ext_cnt}, implemented_by={imp_cnt}, unsafe={unsafe_cnt}, native_decide={nd_cnt}."
                )
            if ax_cnt:
                _add_boundary(
                    f"Audited Lean 4 sources declare {ax_cnt} custom axiom(s) outside standard Lean foundations."
                )

        extern_files: List[str] = []
        custom_axiom_files: List[str] = []
        for finding in audit.get("findings") or []:
            if not isinstance(finding, dict):
                continue
            rule_id = str(finding.get("rule_id", ""))
            title_l = str(finding.get("title", "")).lower()
            summary_l = str(finding.get("summary", "")).lower()
            evs = [
                f"{_sanitize_line(e.get('file'))}:{int(e.get('line', 0) or 0)}"
                for e in (finding.get("evidence") or [])
                if isinstance(e, dict) and e.get("file")
            ]
            if rule_id == "LEAN-003" and ("extern" in title_l or "extern" in summary_l or "ffi" in title_l):
                for loc in evs:
                    if loc not in extern_files:
                        extern_files.append(loc)
            elif rule_id == "LEAN-002":
                for loc in evs:
                    if loc not in custom_axiom_files:
                        custom_axiom_files.append(loc)
        if extern_files:
            _add_boundary("@[extern] FFI boundary files: " + ", ".join(extern_files))
        if custom_axiom_files:
            _add_boundary("Custom axiom declaration locations: " + ", ".join(custom_axiom_files))

        rattle_summary = audit.get("rattle")
        if isinstance(rattle_summary, dict):
            rf_raw = rattle_summary.get("files", rattle_summary.get("rattle_file_count", 0))
            rf_cnt = len(rf_raw) if isinstance(rf_raw, (list, tuple, set, dict)) else int(rf_raw or 0)
            if rf_cnt > 0:
                rat_ext_raw = rattle_summary.get("externs", rattle_summary.get("extern_count", 0))
                rat_ext = len(rat_ext_raw) if isinstance(rat_ext_raw, (list, tuple, set, dict)) else int(rat_ext_raw or 0)
                rat_unsafe_raw = rattle_summary.get("unsafe_blocks", rattle_summary.get("unsafe_count", 0))
                rat_unsafe = len(rat_unsafe_raw) if isinstance(rat_unsafe_raw, (list, tuple, set, dict)) else int(rat_unsafe_raw or 0)
                _add_boundary(
                    "Rattle (.rt) MIR-to-sBPF lowering: compiler lowering from Rattle MIR to Solana sBPF bytecode "
                    "is unverified and assumed external to the Lean 4 kernel."
                )
                if rat_ext or rat_unsafe:
                    _add_boundary(
                        f"Audited Rattle (.rt) sources cross external/unsafe trust boundaries: "
                        f"extern sol::* declarations={rat_ext}, unsafe_blocks={rat_unsafe}."
                    )

    if prop:
        cands = prop.get("candidates")
        if isinstance(cands, list):
            for cand in cands:
                if not isinstance(cand, dict):
                    continue
                cid = _sanitize_line(cand.get("id"))
                if verified_cand_ids and cid and cid not in verified_cand_ids:
                    continue
                for assumption in cand.get("assumptions") or []:
                    _add_boundary(f"Proposal assumption: {assumption}")

    for item in boundary_items:
        lines.append(f"- {item}")

    lines.append("")
    lines.append("[NOT_CLAIMED]")
    raw_not_claimed = vr.get("not_claimed")
    not_claimed_items: List[str] = []
    if isinstance(raw_not_claimed, list):
        for item in raw_not_claimed:
            cleaned = _sanitize_line(item)
            if cleaned and cleaned not in not_claimed_items:
                not_claimed_items.append(cleaned)
    if not not_claimed_items:
        if implementation_link == "aeneas_extracted_rust_implementation":
            not_claimed_items = [
                "charon_aeneas_mir_to_lean_translator_soundness",
                "solana_sbpf_and_anchor_wrapper_verification",
                "on_chain_deployment_certification",
            ]
        elif implementation_link == "rattle_direct_lean_translation":
            not_claimed_items = [
                "rattle_mir_to_sbpf_compiler_lowering",
                "solana_extern_syscall_and_bpf_runtime_verification",
                "on_chain_deployment_certification",
            ]
        else:
            not_claimed_items = [
                "compiler_verified_rust_to_lean_equivalence",
                "solana_bpf_runtime_verification",
                "on_chain_deployment_certification",
            ]
    for item in not_claimed_items:
        lines.append(f"- {item}")

    return "\n".join(lines) + "\n"


def write_verdict_axioms(
    content: str,
    out_path: Path,
    *,
    overwrite: bool = False,
) -> Path:
    """Write a `.verdict.axioms` receipt symlink-safely (rejects leaf + ancestor symlinks, uses O_NOFOLLOW)."""
    if not isinstance(content, str):
        raise ValueError("verdict receipt content must be a string")
    target = Path(out_path)
    _reject_symlink_path(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    _reject_symlink_path(target.parent)
    _reject_symlink_path(target)

    flags = os.O_WRONLY | os.O_CREAT | (0 if overwrite else os.O_EXCL)
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        flags |= os.O_NONBLOCK
    try:
        fd = os.open(target, flags, 0o644)
    except OSError as exc:
        if exc.errno == errno.ELOOP:
            raise ValueError(f"refusing to write verdict receipt through symlink: {target}") from exc
        raise

    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"refusing to write verdict receipt to non-regular file: {target}")
        if overwrite:
            os.ftruncate(fd, 0)
    except Exception:
        os.close(fd)
        raise

    with os.fdopen(fd, "w", encoding="utf-8") as handle:
        handle.write(content)
    return target
