"""Hybrid Solana cybersecurity audit orchestrator (Static + Deep IR + Optional Multi-Pass LLM Audit)."""
from __future__ import annotations

from collections import Counter
from typing import Any, Dict, List, Optional, Tuple

from leancat.aeneas import analyze_aeneas_readiness
from leancat.analyze.attack_surface import build_attack_surface
from leancat.analyze.contracts import check_contract_alignment, parse_leancat_contracts
from leancat.analyze.deep_detectors import run_deep_solana_detectors
from leancat.analyze.detectors import AuditFinding, SEVERITY_ORDER, run_static_detectors
from leancat.analyze.exploit_detectors import run_exploit_detectors
from leancat.analyze.lean_detectors import run_lean_detectors
from leancat.analyze.lean_parser import LeanIR, parse_lean_ir
from leancat.analyze.native_solana import analyze_native_solana
from leancat.analyze.rattle_detectors import RATTLE_RULE_TAXONOMY, run_rattle_detectors
from leancat.analyze.rattle_parser import RattleIR, parse_rattle_ir
from leancat.analyze.rootbit_detectors import ROOTBIT_RULE_TAXONOMY, run_rootbit_detectors
from leancat.analyze.rootbit_parser import RootbitIR, parse_rootbit_ir
from leancat.analyze.rust_parser import ProgramIR, parse_program_ir
from leancat.analyze.workspace_graph import (
    build_workspace_graph,
    enrich_ir_with_cross_file_guards,
    run_cross_file_detectors,
    suppress_helper_guarded_findings,
)
from leancat.audit_passes import (
    CONFIDENCES,
    FV_RECS,
    SEVERITIES,
    _build_llm_slices,
    _validate_llm_findings,
    build_remediation_roadmap,
    run_multipass_llm_audit,
    semantic_audit_schema,
    tag_finding_taxonomy,
)
from leancat.common import fingerprint
from leancat.ingest import AuditWorkspace
from leancat.knowledge.retriever import retrieve_relevant_exploits

__all__ = [
    "CONFIDENCES",
    "FV_RECS",
    "SEVERITIES",
    "_build_llm_slices",
    "_validate_llm_findings",
    "run_security_audit",
    "semantic_audit_schema",
]


def _infer_deterministic_spec(
    workspace: AuditWorkspace,
    ir: ProgramIR,
    lean_ir: Optional[LeanIR] = None,
    rootbit_ir: Optional[RootbitIR] = None,
    rattle_ir: Optional[RattleIR] = None,
) -> Tuple[str, List[str]]:
    if workspace.spec_files:
        bullets: List[str] = []
        for fname, content in sorted(workspace.spec_files.items()):
            for line in content.splitlines():
                s = line.strip()
                if s and not s.startswith("#") and len(s) > 12:
                    bullets.append(f"[{fname}] {s}")
                if len(bullets) >= 12:
                    break
        return "user_supplied", bullets

    inferred: List[str] = []
    for fn in ir.instructions:
        struct = ir.accounts_structs.get(fn.context_struct or "")
        signers = [f.name for f in struct.fields if f.is_signer] if struct else []
        muts = [f.name for f in struct.fields if f.is_mut] if struct else []
        auth_part = f"authorized by {', '.join(signers)}" if signers else "with no declared Signer"
        mut_part = f"mutating {', '.join(muts)}" if muts else "read-only"
        inferred.append(f"Instruction `{fn.name}` ({fn.file}:{fn.start_line}): {mut_part}, {auth_part}.")
    for fn in ir.functions:
        if fn.is_pure_math:
            inferred.append(
                f"Pure math helper `{fn.name}` ({fn.file}:{fn.start_line}): computes `{fn.return_type}` from `({fn.params})`."
            )
    if lean_ir and lean_ir.files:
        inferred.append(
            f"Lean 4 codebase ({len(lean_ir.files)} file(s), {len(lean_ir.theorems)} theorem(s), "
            f"{len(lean_ir.axioms)} custom axiom(s), {len(lean_ir.markers_of('sorry', 'admit'))} sorry/admit)."
        )
        for thm in lean_ir.theorems[:8]:
            inferred.append(f"Lean theorem `{thm.name}` ({thm.file}:{thm.line}).")
    if rootbit_ir and rootbit_ir.files:
        exec_progs = [p for p in rootbit_ir.programs if not p.is_library]
        total_contracts = sum(len(p.contracts) for p in exec_progs)
        inferred.append(
            f"Rootbit Solana DSL codebase ({len(rootbit_ir.files)} file(s), "
            f"{len(exec_progs)} program(s), {total_contracts} formal contract clause(s))."
        )
        for prog in exec_progs[:8]:
            signers = [a.name for a in prog.accounts if a.is_signer]
            muts = [a.name for a in prog.accounts if a.is_mut]
            auth_part = f"signers {', '.join(signers)}" if signers else "no declared signer"
            mut_part = f"mutating {', '.join(muts)}" if muts else "read-only"
            inferred.append(
                f"Rootbit program `{prog.name}` ({prog.file}:{prog.line}): "
                f"{mut_part}, {auth_part}, {len(prog.contracts)} contract(s)."
            )
            for contract in prog.contracts[:4]:
                inferred.append(
                    f"Rootbit {contract.kind} ({contract.file}:{contract.line}): `{contract.expr}`."
                )
    if rattle_ir and rattle_ir.files:
        rat_fns = [fn for prog in rattle_ir.programs for fn in prog.functions]
        rat_contracts = [c for prog in rattle_ir.programs for c in prog.contracts]
        inferred.append(
            f"Rattle Solana codebase ({len(rattle_ir.files)} file(s), "
            f"{len(rat_fns)} function(s), {len(rat_contracts)} native contract clause(s))."
        )
        for fn in rat_fns[:8]:
            tags: List[str] = []
            if fn.is_entrypoint:
                tags.append("#[entrypoint]")
            if fn.is_total:
                tags.append("#[total]")
            tag_prefix = (" ".join(tags) + " ") if tags else ""
            ret_part = f" -> {fn.return_type}" if fn.return_type else ""
            inferred.append(
                f"Rattle {tag_prefix}fn `{fn.name}`{ret_part} ({fn.file}:{fn.line}): "
                f"{len(fn.contracts)} contract(s), {len(fn.extern_calls)} extern call(s)."
            )
            for contract in fn.contracts[:4]:
                inferred.append(
                    f"Rattle {contract.kind} ({contract.file}:{contract.line}): `{contract.expr}`."
                )
    return "inferred_from_code", inferred


MULTI_ENTITY_RULES = frozenset({
    "SOL-004",
    "SOL-017",
    "SOL-025",
    "SOL-026",
    "SOL-027",
    "SOL-028",
    "SOL-029",
    "SOL-030",
    "SOL-031",
    "SOL-032",
    "SOL-033",
    "SOL-034",
    "SOL-035",
    "SOL-036",
    "SOL-037",
    "SOL-038",
    "SOL-039",
    "SOL-040",
    "SOL-041",
    "SOL-042",
    "SOL-043",
    "SOL-044",
    "SOL-045",
    "LEAN-003",
    "CONTRACT-001",
    "CONTRACT-002",
    "CONTRACT-003",
    "RB-001",
    "RB-002",
    "RB-003",
    "RB-004",
    "RB-005",
    "RB-006",
    "RB-007",
    "RB-008",
    "RAT-001",
    "RAT-002",
    "RAT-003",
    "RAT-004",
    "RAT-005",
    "RAT-006",
    "RAT-007",
    "RAT-008",
})

NATIVE_RULE_TAXONOMY: Dict[str, Tuple[str, str]] = {
    "SOL-026": ("CWE-862", "Native Solana: Missing Signer Check"),
    "SOL-027": ("CWE-285", "Native Solana: Missing Account Owner Check"),
    "SOL-028": ("CWE-284", "Native Solana: Missing Writable Check"),
    "SOL-029": ("CWE-345", "Native Solana: Missing Discriminator / Initialization Guard"),
    "SOL-030": ("CWE-129", "Native Solana: Unchecked Instruction Data Indexing"),
    "SOL-031": ("CWE-362", "Pinocchio/Native: Unsafe Unchecked Borrow / Aliasing"),
}

EXPLOIT_RULE_TAXONOMY: Dict[str, Tuple[str, str]] = {
    "SOL-032": ("CWE-345", "Post-Mortem (Wormhole): Spoofed / Deprecated Instructions Sysvar"),
    "SOL-033": ("CWE-345", "Post-Mortem (Cashio): Broken Root-of-Trust / Unverified Collateral Chain"),
    "SOL-034": ("CWE-284", "Post-Mortem (Crema): Unvalidated Tick / Fee / Position Account"),
    "SOL-035": ("CWE-682", "Post-Mortem (Nirvana): Flash-Loan Spot-Reserve Price Manipulation"),
    "SOL-036": ("CWE-345", "Post-Mortem: Unverified CPI Return-Data Program ID"),
    "SOL-037": ("CWE-330", "Post-Mortem: PDA Variable-Length Seed Concatenation Collision"),
    "SOL-038": ("CWE-345", "Post-Mortem: Instructions-Sysvar Flash-Loan / CPI Introspection Bypass"),
    "SOL-039": ("CWE-693", "Post-Mortem: Unchecked Token-2022 Dangerous Mint Extensions"),
    "SOL-040": ("CWE-908", "Post-Mortem: Zero-Copy AccountLoader / Bytemuck Initialization Hazard"),
    "SOL-041": ("CWE-400", "Post-Mortem: Unbounded On-Chain Vec / Loop Compute-Unit Exhaustion DoS"),
}

CONTRACT_RULE_TAXONOMY: Dict[str, Tuple[str, str]] = {
    "CONTRACT-001": ("CWE-862", "Inline Contract: Unenforced Authority / Signer Requirement"),
    "CONTRACT-002": ("CWE-682", "Inline Contract: Unenforced Range Bound or Subtraction Postcondition"),
    "CONTRACT-003": ("CWE-835", "Inline Contract: Violated @leancat total Liveness / Termination"),
}

CROSS_FILE_RULE_TAXONOMY: Dict[str, Tuple[str, str]] = {
    "SOL-042": ("CWE-330", "Cross-File: PDA Seed Namespace Collision"),
    "SOL-043": ("CWE-863", "Cross-File: Unprotected State Mutation Write-Path Asymmetry"),
    "SOL-044": ("CWE-470", "Cross-File: Unchecked CPI Helper Forwarding"),
    "SOL-045": ("CWE-672", "Cross-File: Account Closure / Revival Asymmetry"),
}


def _sort_dedupe_and_number(findings: List[AuditFinding]) -> List[AuditFinding]:
    """Sort by severity/rule/location, deduplicate cleanly without dropping multi-account findings, and assign LC-NNN IDs."""
    ordered = sorted(
        findings,
        key=lambda f: (
            SEVERITY_ORDER.get(f.severity, 9),
            f.rule_id,
            f.evidence[0].file if f.evidence else "",
            f.evidence[0].line if f.evidence else 0,
            f.title,
        ),
    )
    deduped: List[AuditFinding] = []
    seen = set()
    for finding in ordered:
        first_file = finding.evidence[0].file if finding.evidence else ""
        first_line = finding.evidence[0].line if finding.evidence else 0
        if finding.rule_id == "LLM-SEM":
            key: Tuple[Any, ...] = (
                finding.rule_id,
                first_file,
                first_line,
                finding.category.lower(),
                finding.title.lower(),
            )
        elif finding.rule_id in MULTI_ENTITY_RULES:
            second_file = finding.evidence[1].file if len(finding.evidence) > 1 else ""
            second_line = finding.evidence[1].line if len(finding.evidence) > 1 else 0
            key = (
                finding.rule_id,
                first_file,
                first_line,
                second_file,
                second_line,
                finding.title.lower(),
            )
        else:
            key = (finding.rule_id, first_file, first_line)
        if key in seen:
            continue
        seen.add(key)
        deduped.append(finding)

    for idx, finding in enumerate(deduped, 1):
        finding.id = f"LC-{idx:03d}"
    return deduped


def _compact_matched_exploit(playbook: Dict[str, Any]) -> Dict[str, Any]:
    """Return a compact, report-ready matched exploit playbook without internal regex patterns."""
    return {
        "id": str(playbook.get("id", "")),
        "name": str(playbook.get("name", "")),
        "incident": str(playbook.get("incident", "")),
        "year": int(playbook.get("year", 0)),
        "loss_usd": str(playbook.get("loss_usd", "")),
        "rule_ids": [str(r) for r in playbook.get("rule_ids", ())],
        "tags": [str(t) for t in playbook.get("tags", ())],
        "root_cause": str(playbook.get("root_cause", "")),
        "attack_path": str(playbook.get("attack_path", "")),
        "audit_checklist": [str(c) for c in playbook.get("audit_checklist", ())],
        "false_positive_guardrails": [
            str(g) for g in playbook.get("false_positive_guardrails", ())
        ],
        "lean_invariant": str(playbook.get("lean_invariant", "")),
        "match_score": int(playbook.get("match_score", 0)),
        "matched_signals": [str(s) for s in playbook.get("matched_signals", ())],
    }


def _serialize_finding(finding: AuditFinding) -> Dict[str, Any]:
    raw = finding.to_dict()
    if finding.rule_id in NATIVE_RULE_TAXONOMY:
        cwe, taxonomy = NATIVE_RULE_TAXONOMY[finding.rule_id]
        raw.setdefault("cwe", cwe)
        raw.setdefault("taxonomy", taxonomy)
    elif finding.rule_id in EXPLOIT_RULE_TAXONOMY:
        cwe, taxonomy = EXPLOIT_RULE_TAXONOMY[finding.rule_id]
        raw.setdefault("cwe", cwe)
        raw.setdefault("taxonomy", taxonomy)
    elif finding.rule_id in CONTRACT_RULE_TAXONOMY:
        cwe, taxonomy = CONTRACT_RULE_TAXONOMY[finding.rule_id]
        raw.setdefault("cwe", cwe)
        raw.setdefault("taxonomy", taxonomy)
    elif finding.rule_id in CROSS_FILE_RULE_TAXONOMY:
        cwe, taxonomy = CROSS_FILE_RULE_TAXONOMY[finding.rule_id]
        raw.setdefault("cwe", cwe)
        raw.setdefault("taxonomy", taxonomy)
    elif finding.rule_id in ROOTBIT_RULE_TAXONOMY:
        cwe, taxonomy = ROOTBIT_RULE_TAXONOMY[finding.rule_id]
        raw.setdefault("cwe", cwe)
        raw.setdefault("taxonomy", taxonomy)
    elif finding.rule_id in RATTLE_RULE_TAXONOMY:
        cwe, taxonomy = RATTLE_RULE_TAXONOMY[finding.rule_id]
        raw.setdefault("cwe", cwe)
        raw.setdefault("taxonomy", taxonomy)
    data = tag_finding_taxonomy(raw)
    skeptic_note = getattr(finding, "skeptic_note", "")
    if skeptic_note:
        data["skeptic_note"] = skeptic_note
    skeptic_verdict = getattr(finding, "skeptic_verdict", "")
    if skeptic_verdict:
        data["skeptic_verdict"] = skeptic_verdict
    return data


def run_security_audit(
    workspace: AuditWorkspace,
    *,
    allow_model_input: bool = False,
    provider: Optional[str] = None,
    model: Optional[str] = None,
    skeptic_provider: Optional[str] = None,
    skeptic_model: Optional[str] = None,
    agentic: bool = False,
    agentic_max_steps: int = 4,
) -> Tuple[Dict[str, Any], ProgramIR]:
    """Run deterministic Rust/Solana (static + deep + post-mortem), Rootbit, Rattle, and Lean 4 audit plus optional multi-pass LLM audit."""
    ir = parse_program_ir(workspace.rust_files, workspace.cargo_manifests)
    lean_ir = parse_lean_ir(
        workspace.lean_files,
        lake_manifests=workspace.lake_manifests,
        toolchain=workspace.lean_toolchain,
    )
    ir.lean_ir = lean_ir

    rootbit_ir: Optional[RootbitIR] = None
    if workspace.rootbit_files or workspace.rootbit_manifests:
        rootbit_ir = parse_rootbit_ir(workspace.rootbit_files, workspace.rootbit_manifests)
    ir.rootbit_ir = rootbit_ir

    rattle_ir: Optional[RattleIR] = None
    if workspace.rattle_files:
        rattle_ir = parse_rattle_ir(workspace.rattle_files, workspace.rattle_manifests)
    ir.rattle_ir = rattle_ir

    workspace_graph = build_workspace_graph(ir, workspace.rust_files)
    enrich_ir_with_cross_file_guards(ir, workspace_graph, workspace.rust_files)

    contracts = parse_leancat_contracts(ir)

    findings = run_static_detectors(ir)
    findings.extend(run_deep_solana_detectors(ir))
    findings.extend(run_exploit_detectors(ir))
    native_findings, native_summary = analyze_native_solana(ir)
    findings.extend(native_findings)
    findings.extend(run_cross_file_detectors(ir, workspace_graph, workspace.rust_files))
    findings.extend(run_lean_detectors(lean_ir))
    if rootbit_ir is not None:
        findings.extend(
            run_rootbit_detectors(
                rootbit_ir,
                workspace.rootbit_files,
                workspace.rootbit_manifests,
            )
        )
    if rattle_ir is not None:
        findings.extend(
            run_rattle_detectors(
                rattle_ir,
                workspace.rattle_files,
                workspace.rattle_manifests,
            )
        )
    findings.extend(check_contract_alignment(ir, contracts))
    findings = suppress_helper_guarded_findings(findings, ir, workspace_graph)
    findings = _sort_dedupe_and_number(findings)
    ir.rootbit_findings = [f for f in findings if f.rule_id.startswith("RB-")]
    ir.rattle_findings = [f for f in findings if f.rule_id.startswith("RAT-")]

    raw_matched_exploits = retrieve_relevant_exploits(ir, workspace)
    matched_exploits = [_compact_matched_exploit(pb) for pb in raw_matched_exploits]

    aeneas_readiness = analyze_aeneas_readiness(ir)
    framework = str(native_summary.get("framework") or "")
    if (
        not ir.files
        and lean_ir
        and lean_ir.files
        and not (rootbit_ir and rootbit_ir.files)
        and not (rattle_ir and rattle_ir.files)
    ):
        framework = "lean4"
    elif not ir.files and rattle_ir and rattle_ir.files and not (rootbit_ir and rootbit_ir.files):
        framework = "rattle"
    elif not ir.files and rootbit_ir and rootbit_ir.files:
        framework = "rootbit"
    elif not framework:
        framework = (
            "anchor"
            if ir.uses_anchor
            else (
                "rattle"
                if (rattle_ir and rattle_ir.files)
                else ("rootbit" if (rootbit_ir and rootbit_ir.files) else "rust")
            )
        )

    spec_source, spec_items = _infer_deterministic_spec(
        workspace, ir, lean_ir, rootbit_ir, rattle_ir
    )

    llm_meta: Dict[str, Any] = {"enabled": False, "provider": None, "model": None}
    if allow_model_input:
        provider_meta: Dict[str, Any] = {}
        llm_spec, llm_findings, pass_telemetry = run_multipass_llm_audit(
            workspace,
            ir,
            lean_ir,
            findings,
            provider=provider,
            model=model,
            skeptic_provider=skeptic_provider,
            skeptic_model=skeptic_model,
            agentic=agentic,
            agentic_max_steps=agentic_max_steps,
            matched_exploits=matched_exploits,
            _meta_out=provider_meta,
        )
        if pass_telemetry["specialists_run"]:
            llm_meta = {
                "enabled": True,
                "provider": provider_meta.get("provider") or provider,
                "model": provider_meta.get("model") or model,
                "skeptic_provider": (
                    provider_meta.get("skeptic_provider")
                    or pass_telemetry.get("skeptic_provider")
                ),
                "skeptic_model": (
                    provider_meta.get("skeptic_model")
                    or pass_telemetry.get("skeptic_model")
                ),
                "agentic": bool(agentic),
                "passes": pass_telemetry,
            }
            if spec_source == "inferred_from_code" and llm_spec:
                spec_items = llm_spec
            findings.extend(llm_findings)
            findings = _sort_dedupe_and_number(findings)
            ir.rootbit_findings = [f for f in findings if f.rule_id.startswith("RB-")]
            ir.rattle_findings = [f for f in findings if f.rule_id.startswith("RAT-")]

    counts = Counter(f.severity for f in findings)
    fv_flagged = sum(1 for f in findings if f.fv_recommendation == "verify_in_lean")
    finding_dicts = [_serialize_finding(f) for f in findings]
    attack_surface = build_attack_surface(ir, findings)
    readiness = attack_surface.get("readiness", {})
    remediation_roadmap = build_remediation_roadmap(finding_dicts)

    program_summary = ir.summary_dict()
    program_summary["framework"] = framework

    rootbit_summary: Optional[Dict[str, Any]] = None
    if rootbit_ir is not None and rootbit_ir.files:
        rb_raw = dict(rootbit_ir.summary_dict())
        rb_raw["files"] = int(rb_raw.get("rootbit_file_count", len(rootbit_ir.files)))
        rb_raw["accounts"] = int(rb_raw.get("account_count", 0))
        rb_raw["contracts"] = int(rb_raw.get("contract_count", 0))
        rb_raw["invokes"] = int(rb_raw.get("invoke_count", 0))
        rb_raw["closes"] = int(rb_raw.get("close_count", 0))
        rb_raw["languages"] = list(workspace.languages)
        rootbit_summary = rb_raw

    rattle_summary: Optional[Dict[str, Any]] = None
    if rattle_ir is not None and rattle_ir.files:
        rat_raw = dict(rattle_ir.summary_dict())
        rat_raw["file_paths"] = (
            list(rat_raw["files"]) if isinstance(rat_raw.get("files"), list) else sorted(rattle_ir.files.keys())
        )
        if isinstance(rat_raw.get("functions"), list):
            rat_raw["function_details"] = list(rat_raw["functions"])
        if isinstance(rat_raw.get("receipts"), list):
            rat_raw["receipt_details"] = list(rat_raw["receipts"])
        rat_raw["files"] = int(rat_raw.get("rattle_file_count", len(rattle_ir.files)))
        rat_raw["functions"] = int(
            rat_raw.get("function_count", sum(len(p.functions) for p in rattle_ir.programs))
        )
        rat_raw["contracts"] = int(
            rat_raw.get("contract_count", sum(len(p.contracts) for p in rattle_ir.programs))
        )
        rat_raw["externs"] = int(
            rat_raw.get("extern_count", sum(len(p.externs) for p in rattle_ir.programs))
        )
        rat_raw["unsafe_blocks"] = int(
            rat_raw.get(
                "unsafe_blocks",
                sum(len(fn.unsafe_blocks) for p in rattle_ir.programs for fn in p.functions),
            )
        )
        rat_raw["receipts"] = int(rat_raw.get("receipt_count", len(rattle_ir.receipts)))
        rat_raw["languages"] = list(workspace.languages)
        rattle_summary = rat_raw

    report: Dict[str, Any] = {
        "format": "leancat.audit.v1",
        "scope": "security_audit_not_formal_proof",
        "target": {
            "name": workspace.name,
            "source_kind": workspace.source_kind,
            "origin": workspace.origin,
            "commit_sha": workspace.commit_sha,
            "languages": workspace.languages,
            "framework": framework,
        },
        "source_sha256": dict(sorted(workspace.file_hashes.items())),
        "llm": llm_meta,
        "spec_source": spec_source,
        "inferred_spec": spec_items,
        "program_summary": program_summary,
        "workspace_graph": workspace_graph,
        "native_summary": native_summary,
        "aeneas_readiness": aeneas_readiness,
        "lean_summary": lean_ir.summary_dict(),
        "attack_surface": attack_surface,
        "readiness": readiness,
        "remediation_roadmap": remediation_roadmap,
        "matched_exploits": matched_exploits,
        "contracts": [c.to_dict() for c in contracts],
        "skipped_files": workspace.skipped_files,
        "summary": {
            "total_findings": len(findings),
            "by_severity": {sev: counts.get(sev, 0) for sev in SEVERITIES},
            "recommended_for_lean": fv_flagged,
        },
        "findings": finding_dicts,
        "not_claimed": [
            "formal_proof_of_correctness",
            "on_chain_deployment_verification",
            "completeness_of_vulnerability_discovery",
        ],
    }
    if rootbit_summary is not None:
        report["rootbit"] = rootbit_summary
    if rattle_summary is not None:
        report["rattle"] = rattle_summary
    report["audit_sha256"] = fingerprint(
        {k: v for k, v in report.items() if k != "audit_sha256"}
    )
    return report, ir
