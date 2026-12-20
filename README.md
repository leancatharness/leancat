<p align="center">
  <img src="assets/banner.jpg" alt="LEAN CAT — Solana Rust, Rootbit, Rattle &amp; Lean 4 Security Audit &amp; Formal Verification Harness" width="100%" />
</p>

<h1 align="center">LEAN CAT</h1>

<p align="center">
  <strong>Model-agnostic BYOK cybersecurity audit &amp; Lean 4 formal verification harness for Solana Rust, Rootbit (<code>.root</code>), Rattle (<code>.rt</code>), and Lean 4.</strong>
</p>

<p align="center">
  <img src="https://img.shields.io/badge/Solana-Anchor%20%7C%20Native%20%7C%20Pinocchio%20%7C%20Rootbit%20%7C%20Rattle-FF8C00?style=flat-square" alt="Solana Frameworks" />
  <img src="https://img.shields.io/badge/Formal%20Verification-Lean%204%20%2B%20Aeneas-111111?style=flat-square" alt="Lean 4 + Aeneas" />
  <img src="https://img.shields.io/badge/Detectors-71%20Deterministic-FF8C00?style=flat-square" alt="71 Detectors" />
  <img src="https://img.shields.io/badge/Benchmarks-84%2F84%20%C2%B7%200%25%20FPR-2EA043?style=flat-square" alt="84/84 Benchmarks 0% FPR" />
  <img src="https://img.shields.io/badge/Python-3.9%2B%20Stdlib--Only-111111?style=flat-square" alt="Python 3.9+ Stdlib-Only" />
  <img src="https://img.shields.io/badge/License-MIT-555555?style=flat-square" alt="MIT License" />
</p>

<p align="center">
  <a href="#quick-install">Install</a> &bull;
  <a href="#quickstart-audit-cross-model-skeptic--lean-4-verification">Quickstart</a> &bull;
  <a href="#inline--leancat-contracts-verdictaxioms-receipts--per-goal-proof-repair">Contracts &amp; Lean 4</a> &bull;
  <a href="#cross-file-workspace-graph-leancat-graph--graph">Workspace Graph</a> &bull;
  <a href="#offline-exploit-poc-generator-leancat-poc--poc">Exploit PoCs</a> &bull;
  <a href="#aeneas-implementation-proofs-leancat-aeneas---verify-impl">Aeneas</a> &bull;
  <a href="#rootbit-root-solana-dsl--lean-4-verification">Rootbit</a> &bull;
  <a href="#rattle-rt-solana-support--cross-language-equivalence-leancat-equiv">Rattle &amp; Equiv</a> &bull;
  <a href="#github-action-actionyml--ci-gate-mode-leancat-ci">GitHub Action</a> &bull;
  <a href="#mcp-server-mode-claude-code-cursor-codex-antigravity--hermes-agent">MCP Server</a> &bull;
  <a href="#solana-security-benchmark-suite-leancat-bench">Benchmarks</a>
</p>

---

Give **LEAN CAT** local Rust, Rootbit (`.root`), Rattle (`.rt`), or Lean 4 files, a multi-file Anchor/Pinocchio/Rootbit/Rattle workspace, or a GitHub repository URL. It runs a deterministic + cross-model BYOK cybersecurity audit, generates runnable local-sandbox exploit PoCs, proves cross-language kernel equivalence in Lean 4, proposes high-ROI Lean 4 invariants, and verifies proofs with strict `#print axioms` hygiene and `.verdict.axioms` trust receipts — **Python 3.9+ stdlib-only with zero mandatory third-party dependencies.**

```mermaid
flowchart LR
    A["Solana Rust / Rootbit (.root) / Rattle (.rt) / Lean 4"] --> B["Cross-File Graph + 71 Detectors + Exploit Brain"]
    B --> C["BYOK Specialists + Adversarial Skeptic"]
    B --> D["Runnable PoCs (LiteSVM / Anchor / ProgramTest)"]
    C --> E["Audit Dossier (HTML / MD / SARIF / CI)"]
    B --> F["@leancat, Rootbit & Rattle Contracts + Lean 4 / Equiv / Aeneas Prover"]
    F --> G[".verdict.axioms Receipt (0 sorryAx)"]
```

## Capabilities at a Glance

| Pillar | What It Does | Command |
| :--- | :--- | :--- |
| **Cybersecurity Audit** | 45 Solana + 8 Rootbit + 8 Rattle + 3 Contract + 7 Lean 4 deterministic detectors across Anchor, native `solana-program`, Pinocchio, Rootbit (`.root`), and Rattle (`.rt`); Attack-Surface Privilege Matrix; Readiness Verdict; HTML5, Markdown, SARIF 2.1.0 & JSON dossiers. | `leancat audit` |
| **Rootbit (`.root`) Solana DSL** | Native Rootbit v2.5 parser (`owned`, `signer`, `pda`, `checked enum`, `type ... lo..hi`, `token2022`, `clockvar`, `close`, `Rootbit.lock` SHA-256), `RB-001`–`RB-008` detectors, and Lean 4 kernel-checked contract proofs & exploit counterexamples (`0 sorryAx`). | `leancat audit` · `leancat verify` |
| **Rattle (`.rt`) & Cross-Language Equivalence** | Parses both `lean-rattle` and `rattlec` `.rt` dialects + `.verdict`/`.axioms`/`.antt` receipts, runs `RAT-001`–`RAT-008`, proves `.rt` contracts/counterexamples in Lean 4 (`0 sorryAx`), and checks cross-language equivalence across `.rt`, `.root`, and `.rs` (`EQUIVALENT_NO_SORRY` / `DIVERGENCE_PROVED`). | `leancat audit` · `leancat equiv` |
| **Cross-File Workspace Graph** | Resolves multi-file `mod` / `use` call edges, shared `#[account]` writers/readers, and PDA seed namespaces; propagates verified helper auth guards to eliminate false positives; runs `SOL-042`–`SOL-045`. | `leancat graph` |
| **Offline Exploit PoCs** | Synthesizes local-sandbox **LiteSVM**, **Anchor**, or **solana-program-test** Rust exploit harnesses with step-by-step attacker setup, concrete `assert!`, safety banner, and symlink-safe export. | `leancat poc` |
| **Solana Exploit Brain** | 12 historic post-mortem playbooks (`Wormhole`, `Cashio`, `Crema`, `Nirvana`, `Mango`, `Jet`, Token-2022, zero-copy, CU DoS) + 10 post-mortem detectors (`SOL-032`–`SOL-041`) dynamically injected into BYOK prompts. | `leancat exploits` |
| **BYOK Multi-Model Harness** | OpenClaw-style first-run provider picker for **Anthropic Claude**, **OpenAI**, **Google Gemini**, **Venice AI**, **Nous / Hermes**, **OpenRouter**, **Ollama**, **Abliterated / Local** (`vLLM` / `LM Studio` / `llama.cpp`), or **Codex CLI** with cross-model **Adversarial Skeptic** pruning & read-only `--agentic` investigation. | `leancat connect` |
| **Inline Rust Contracts & Lean 4** | Zero-overhead `/// @leancat` (`requires` / `ensures` / `invariant` / `total`) doc contracts; `lean -DwarningAsError=true` with `0 sorryAx`; `.verdict.axioms` trust receipts; `--only` per-goal LLM proof repair with frozen-spec locks. | `leancat contracts` · `leancat verify` |
| **Aeneas Implementation Proofs** | Classifies Aeneas readiness, exports compilable pure-Rust functional cores, drives `charon` + `aeneas`, detects refinement drift, and proves contracts directly on extracted Lean 4 definitions. | `leancat aeneas --verify-impl` |
| **CI Gate & Benchmarks** | Drop-in GitHub Composite Action (`action.yml`), SARIF upload, PR comments, `.verdict.axioms` CI gating, and an 84-case reproducible Solana + Rootbit + Rattle benchmark harness with optional live Lean 4 proof rates. | `leancat ci` · `leancat bench` |
| **MCP Server Mode** | Zero-dependency read-only Model Context Protocol (MCP) stdio server exposing 9 audit, call-graph, PoC, contract, Lean 4, equivalence, Aeneas, exploit, and doctor tools, 12 exploit resources, 2 workflow prompts, and Hermes + Rattle skills. | `leancat mcp` |

---

## Quick Install

Install `leancat` globally in one command (macOS / Linux, Python 3.9+, zero third-party dependencies):

```sh
# 1. Recommended: install with uv or pipx
uv tool install git+https://github.com/leancatharness/leancat.git
# or
pipx install git+https://github.com/leancatharness/leancat.git

# 2. Or use the POSIX installer script (prefers uv -> pipx -> isolated ~/.local/share/leancat/venv)
./scripts/install.sh
./scripts/install.sh --from-local . --prefix ~/.local

# 3. Local development checkout
pip install -e .
```

## BYOK Harness Setup (`connect`, `config`, `doctor`)

Connect any supported provider on first launch (interactive **"Choose your provider"** picker when you run `./leancat`) or via `leancat connect` (stored locally with strict `0600` file permissions under `~/.config/leancat/config.json`, or override with `LEANCAT_CONFIG`), or supply standard environment variables (`ANTHROPIC_API_KEY`, `OPENAI_API_KEY`, `GEMINI_API_KEY`/`GOOGLE_API_KEY`, `VENICE_API_KEY`, `OPENROUTER_API_KEY`, `NOUS_API_KEY`, `OLLAMA_BASE_URL`, `OPENAI_COMPAT_BASE_URL`):

```sh
# Connect your preferred primary auditor (interactive getpass prompt if --api-key is omitted)
./leancat connect --provider anthropic --model claude-sonnet-4-20250514
./leancat connect --provider openai --model gpt-4.1
./leancat connect --provider google --model gemini-2.5-pro
./leancat connect --provider venice --model venice-uncensored
./leancat connect --provider nous --model Hermes-3-Llama-3.1-70B
./leancat connect --provider openrouter --model anthropic/claude-sonnet-4
./leancat connect --provider ollama --model qwen2.5-coder:32b --base-url http://localhost:11434
./leancat connect --provider codex

# Connect local or self-hosted abliterated / open-weight models via LM Studio, vLLM, or llama.cpp
# (aliases: openai-compat, vllm, lmstudio, llamacpp, local, custom, abliterated; API key optional)
./leancat connect --provider abliterated \
  --base-url http://localhost:1234/v1 \
  --model qwen2.5-coder-32b-abliterated

# Optional: pair an abliterated local auditor with a frontier Adversarial Skeptic & Lean 4 prover
./leancat connect --provider google --role skeptic --model gemini-2.5-pro
./leancat connect --provider anthropic --role prover --model claude-sonnet-4-20250514

# Inspect masked BYOK configuration (raw keys are never echoed) and verify local toolchain
./leancat config --show
./leancat doctor
./leancat doctor --json

# Remove a provider or reset stored config
./leancat config --unset openai
./leancat config --reset
```

## Quickstart: Audit, Cross-Model Skeptic & Lean 4 Verification

```sh
# 1. Offline static audit + Attack-Surface Matrix + FV proposal + full dossier bundle
./leancat audit examples/anchor-limit --out-dir .leancat/anchor-limit
./leancat audit evals/solana/pause-gap-vuln --out-dir .leancat/pause-gap
./leancat audit https://github.com/org/solana-program --out-dir .leancat/solana-program

# Force offline static-only even when BYOK keys are saved
./leancat audit evals/solana/vault-auth-vuln --offline

# 2. Opt-in BYOK LLM audit (cross-model auditor + adversarial skeptic + read-only agentic loop)
./leancat audit evals/solana/vault-auth-vuln --llm \
  --provider anthropic --skeptic-provider google --agentic \
  --out-dir .leancat/vault-llm

# Export a single self-contained HTML5, Markdown, SARIF 2.1.0, or JSON report
./leancat audit evals/solana/share-inflation-vuln --format html --out report.html

# 3. Review REPORT.md / report.html and approve the exact proposal_sha256:
./leancat approve-fv .leancat/anchor-limit/proposal.json examples/anchor-limit \
  --digest PROPOSAL_SHA256 --out .leancat/anchor-limit/approval.json

# 4. Run Lean 4 verification on the approved candidates (emit .verdict.axioms receipt, or filter with --only / --repair):
./leancat verify .leancat/anchor-limit/proposal.json .leancat/anchor-limit/approval.json \
  examples/anchor-limit \
  --lean-out .leancat/anchor-limit/Model.lean \
  --verdict-out .leancat/anchor-limit/anchor-limit.verdict.axioms \
  --out .leancat/anchor-limit/verify.json

./leancat verify .leancat/anchor-limit/proposal.json .leancat/anchor-limit/approval.json \
  examples/anchor-limit --repair --only contract_ --prover-provider anthropic \
  --lean-out .leancat/anchor-limit/Model.lean
```

## Inline `/// @leancat` Contracts, `.verdict.axioms` Receipts & Per-Goal Proof Repair

Annotate Solana/Anchor handlers and `#[account]` structs directly in Rust doc comments — `cargo build-sbf` ignores them completely, and ordinary `///` doc comments without `@leancat` produce zero noise:

```rust
/// @leancat invariant { vault.balance >= 0 }
#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}

/// @leancat requires { signer == vault.owner }
/// @leancat ensures { vault'.balance == vault.balance - amount }
/// @leancat total
pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> { ... }
```

- **Contract Inspection (`leancat contracts` / `/contracts`)**: Parses all `requires`, `ensures`, `invariant`, and `total` clauses and displays their compiled Lean 4 theorem signatures (or JSON envelope `leancat.contracts.v1`).
- **Contract Alignment Checks (`CONTRACT-001`–`CONTRACT-003`)**: Detects when a Rust handler violates its declared `@leancat requires` authority/signer binding, omits range or underflow guards required by `@leancat ensures`, or deadlocks/loops despite `@leancat total`.
- **`.verdict.axioms` Trust Receipts (`--verdict-out` / `/verdict` / `leancat ci`)**: Every Lean 4 verification emits a deterministic `leancat.verdict.axioms.v1` plaintext receipt listing the verdict (`VERIFIED_NO_SORRY`, `COUNTEREXAMPLE_PROVED`, or `FAILED`), SHA-256 provenance hashes, exact Lean kernel axioms per theorem (`[THEOREMS]`), external trust-boundary assumptions (`[EXTERNAL_TRUST_BOUNDARY]`), and explicit scope exclusions (`[NOT_CLAIMED]`). Written symlink-safely via `O_NOFOLLOW`.
- **Per-Goal `--only` Verification & Proof Repair**: Pass repeatable `--only <prefix>` flags to `leancat verify` (or `/prove --only <prefix>` and `/prove --repair --only <prefix>` in the console) to focus proof checking and LLM proof repair on specific theorem names/prefixes while feeding structured Lean 4 `unsolved goals` (`hypotheses` and target `⊢` goal) into subsequent attempts with frozen definitions and theorem statements locked.

```sh
# Inspect inline /// @leancat contracts and compiled Lean 4 signatures
./leancat contracts evals/solana/contracts/vault-contract-valid
./leancat contracts evals/solana/contracts/vault-contract-valid --json

# Verify selected theorems with --only and export a symlink-safe .verdict.axioms receipt
./leancat verify proposal.json approval.json evals/solana/contracts/vault-contract-valid \
  --only withdraw --verdict-out .leancat/vault.verdict.axioms
```

## Cross-File Workspace Graph (`leancat graph` / `/graph`)

Real-world Solana programs split state, instructions, and shared access/CPI helpers across multiple Rust modules (`src/state.rs`, `src/instructions/*.rs`, `src/utils/*.rs`). During every audit and via `leancat graph`, LEAN CAT builds a deterministic `leancat.workspace-graph.v1` inter-procedural graph:

- **Cross-File Call Edges & Helper Guard Propagation**: Resolves `mod` / `use` imports across files and propagates verified signer, owner, authority, and pause checks from helpers (e.g., `utils/access.rs::assert_vault_authority`) back to their calling instruction handlers, suppressing false-positive `SOL-001`/`SOL-003`/`SOL-026`/`SOL-027` alarms on modular safe protocols.
- **Cross-File Detectors (`SOL-042`–`SOL-045`)**: Flags cross-file PDA seed collisions (`SOL-042`), shared-state write/authority/pause guard asymmetry (`SOL-043`), unvalidated CPI target propagation through cross-file helpers (`SOL-044`), and cross-file account closure/revival hazards (`SOL-045`).
- **Real-World Multi-Crate Hardening**: Excludes `#[cfg(test)]` / `#[test]` blocks (preserving exact production line numbers), skips `tests/`/`benches/`/`cli/`/`clients/` harnesses during workspace walks (while honoring explicit file targets), inherits workspace root `Cargo.toml` `[profile.release]` settings across member crates, and distinguishes on-chain program crates from pure library/SDK crates.
- **Dossier & CI Integration**: Automatically rendered in terminal summaries, `REPORT.md`, `report.html`, SARIF 2.1.0 (`cross-file` tag), and `leancat ci` PR comments.

```sh
# Inspect cross-file call edges, shared state writers, PDA namespaces, and propagated helper guards
./leancat graph evals/solana/multifile/cross-file-write-asymmetry-vuln
./leancat graph evals/solana/multifile/cross-file-write-asymmetry-vuln --json

# Verify zero false positives on helper-guarded multi-file Anchor code
./leancat audit evals/solana/multifile/cross-file-helper-auth-safe
```

## Offline Exploit PoC Generator (`leancat poc` / `/poc`)

Generate deterministic, offline, local-sandbox Rust exploit test templates for audited Solana findings without executing target code or touching any network:

- **Three Supported Local Harnesses**: `litesvm` (default, fast in-process SVM tests), `anchor` (Anchor localnet test scaffold), and `program-test` (`solana-program-test` async harness).
- **Targeted & Safe Export**: Defaults to `critical` and `high` Solana/Contract findings, or filter explicitly with `--finding LC-001 ...`. Writing to `--out-dir` strictly validates filenames (`^[a-z0-9_]+\.rs$`), rejects symlinks on output directories, ancestors, and leaf files (`O_NOFOLLOW`), refuses overwrites unless `--force` is passed, and includes a `README_POCS.md` manifest plus an offline local-sandbox safety banner in every generated file.

```sh
# Preview LiteSVM exploit PoC templates in the terminal
./leancat poc evals/solana/vault-aliasing-vuln

# Export PoC .rs files and README_POCS.md to a local directory
./leancat poc evals/solana/vault-aliasing-vuln --harness litesvm --out-dir .leancat/pocs

# Target specific findings or emit leancat.poc.v1 JSON for Anchor / program-test
./leancat poc evals/solana/multifile/cross-file-cpi-helper-vuln \
  --finding LC-001 --harness anchor --json
./leancat poc evals/solana/vault-auth-vuln --harness program-test --out-dir .leancat/pt-pocs --force
```

## Solana Exploit Brain (`leancat exploits` & Dynamic Retrieval)

LEAN CAT ships with a curated **Solana Exploit Knowledge Base** (`EXP-WORMHOLE`, `EXP-CASHIO`, `EXP-CREMA`, `EXP-NIRVANA`, `EXP-MANGO`, `EXP-JET-RELOAD`, `EXP-CPI-RETURNDATA`, `EXP-PDA-COLLISION`, `EXP-INTROSPECTION`, `EXP-TOKEN2022`, `EXP-ZEROCOPY`, `EXP-VEC-CU-DOS`). During every Solana audit:

- The retriever scores each playbook against comment/string-masked Rust Program IR (`ir.masked_files`, accounts structs, state structs, instructions, and Cargo manifests) and records matching playbooks in `audit.json`, `REPORT.md`, and `report.html`.
- When running `--llm` / `--agentic` across any BYOK provider (Anthropic, OpenAI, Gemini, Venice AI, Nous/Hermes, OpenRouter, Ollama, Abliterated/Local, Codex), matched post-mortem audit checklists are injected into both Specialist Auditor prompts while their `false_positive_guardrails` are injected into the Adversarial Skeptic prompt to suppress false alarms on safe code.

```sh
# Browse all historic Solana exploit playbooks in the terminal
./leancat exploits

# Search playbooks by incident name, ID, rule ID, tag, or keyword (or export JSON)
./leancat exploits wormhole
./leancat exploits wormhole --json
./leancat exploits SOL-035
```

## Aeneas Implementation Proofs (`leancat aeneas --verify-impl`)

Analyze which Rust functions are ready for compiler-backed Charon + Aeneas extraction into Lean 4, get functional-core refactor hints for Solana handlers, export a standalone pure-Rust crate, invoke `charon` + `aeneas`, and prove inline `/// @leancat` contracts directly against the extracted Lean 4 definitions:

- **Compiler-Linked Provenance (`IMPLEMENTATION_LINK: aeneas_extracted_rust_implementation`)**: Instead of proving an abstract IR-synthesized model, `--verify-impl` binds generated Lean 4 theorems directly to the Aeneas-extracted definitions, checks them under `lean -DwarningAsError=true` with zero `sorryAx` or custom axioms, and records both `CORE_CRATE_SHA256` and `EXTRACTED_LEAN_SHA256` in `.verdict.axioms`.
- **Refinement Drift Detection (`refinement_drift_detected`)**: Before proving, LEAN CAT compares the exported pure-Rust functional core against the extracted `.lean` definitions for missing functions, parameter arity/type mismatches, fallibility mismatches, and forbidden soundness escapes (`sorry`, `axiom`, `@[extern]`, `@[implemented_by]`, `native_decide`, `unsafe`, `partial def`). Any drift fails cleanly (`verdict: FAILED`) and refuses to emit `VERIFIED_NO_SORRY`.

```sh
# 1. Inspect Aeneas readiness, functional-core refactor hints, and local toolchain
./leancat aeneas evals/solana/aeneas-core-math
./leancat aeneas evals/solana/aeneas-core-math --json

# 2. Export a self-contained, zero-dependency pure-Rust crate (compiles with rustc)
./leancat aeneas evals/solana/aeneas-core-math --export-crate .leancat/aeneas-core

# 3. Run Charon LLBC + Aeneas Lean 4 extraction (when charon and aeneas are on PATH)
./leancat aeneas evals/solana/aeneas-core-math \
  --export-crate .leancat/aeneas-core \
  --extract-lean .leancat/aeneas-lean

# 4. Verify /// @leancat contracts directly against Aeneas-extracted Lean 4 & emit .verdict.axioms
./leancat aeneas evals/solana/aeneas-impl-verified \
  --verify-impl \
  --extracted-lean-dir evals/solana/aeneas-impl-verified/extracted_lean \
  --verdict-out .leancat/aeneas-impl.verdict.axioms
```

## GitHub Action (`action.yml`) & CI Gate Mode (`leancat ci`)

Drop LEAN CAT into any Solana repository with the reusable GitHub Composite Action (`action.yml`) — zero third-party dependencies, safe `env:`-isolated inputs, automatic SARIF 2.1.0 upload, PR summary comments, and `readiness` / `sarif-file` / `pr-comment-file` / `verdict-axioms-file` / `exit-code` outputs:

```yaml
name: LEAN CAT Solana Audit
on: [pull_request]
permissions: { contents: read, security-events: write }
jobs:
  audit:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: leancatharness/leancat@main
        with:
          path: "."
          fail-on: "high"
          upload-sarif: "true"
```

You can also invoke the CI gate directly via `leancat ci` (`0` = pass, `1` = gate failed, `2` = CLI/config error):

```sh
# Generate a minimal-permission GitHub Actions workflow (.github/workflows/leancat-audit.yml)
./leancat ci --init-workflow .github/workflows/leancat-audit.yml --fail-on high

# Run CI gate locally and generate full artifacts + SARIF + PR comment
./leancat ci evals/solana/native-signer-owner-vuln \
  --fail-on high \
  --out-dir .leancat-ci \
  --sarif .leancat-ci/report.sarif \
  --pr-comment .leancat-ci/pr-comment.md

# Enforce an approved Lean 4 verification plan alongside the static gate (fails on source SHA-256 drift)
./leancat ci examples/anchor-limit \
  --fail-on high \
  --proposal .leancat/anchor-limit/proposal.json \
  --approval .leancat/anchor-limit/approval.json
```

## MCP Server Mode (Claude Code, Cursor, Codex, Antigravity & Hermes Agent)

Run LEAN CAT as a zero-dependency, read-only **Model Context Protocol (MCP)** JSON-RPC 2.0 server over dual-framed stdio (auto-detects newline-delimited JSON-RPC and LSP `Content-Length` framing). Coding agents can audit Solana programs, inspect cross-file call graphs, generate offline PoCs, compile `/// @leancat` contracts, and verify Lean 4 proofs (`0 sorryAx`) without writing to target repositories:

- **9 Read-Only MCP Tools** (`readOnlyHint: true`, `destructiveHint: false`):
  - `leancat_audit` — Deterministic Solana Rust / Rootbit / Rattle / Lean 4 audit, readiness grade, workspace graph summary, matched exploits, and FV triage.
  - `leancat_graph` — Cross-file call graph, shared-state writers/readers, PDA namespaces, and propagated helper guards (`leancat.workspace-graph.v1`; LLM context-budget bounds via `summary_only`, `max_items`, and `file` filter).
  - `leancat_poc` — Offline LiteSVM, Anchor, or `solana-program-test` exploit PoC harnesses generated in memory (`leancat.poc.v1`; bounded via `max_pocs`).
  - `leancat_contracts` — Inline `/// @leancat` contract parser and compiled Lean 4 theorem signatures (`leancat.contracts.v1`).
  - `leancat_verify` — Live Lean 4 verification (`lean -DwarningAsError=true`, `0 sorryAx`) in an ephemeral temp directory with full `.verdict.axioms` trust receipt.
  - `leancat_equiv` — Live Lean 4 cross-language kernel equivalence prover comparing `.rt`, `.root`, and `.rs` files (`EQUIVALENT_NO_SORRY` or `DIVERGENCE_PROVED` with concrete witness, strictly jailed by `--root`).
  - `leancat_aeneas` — Charon + Aeneas readiness, functional-core refactor hints, and optional `verify_impl` implementation proofs (`leancat.aeneas.v1`; LLM context-budget bounds via `summary_only`, `max_functions`, `status_filter`, and `file` filter).
  - `leancat_exploits` — Search or list the 12 historic Solana exploit playbooks (plus Rootbit & Rattle exploit patterns when queried; `leancat.exploits.v1`).
  - `leancat_doctor` — LEAN CAT version, Lean 4 / Aeneas / Rootbit / Rattle toolchain status, and strictly masked BYOK configuration (never exposes raw API keys).
- **Exploit Resources & 2 Workflow Prompts**: Lists the 12 historic Solana post-mortem playbooks as `leancat://exploits/<playbook_id>` (e.g., `leancat://exploits/EXP-WORMHOLE`), supports direct `resources/read` for Rootbit (`EXP-RB-001`–`EXP-RB-008`) and Rattle (`EXP-RAT-001`–`EXP-RAT-008`) playbooks, and exposes guided `solana-audit-workflow` and `solana-pr-security-review` prompts.
- **Workspace Jail & Safe Defaults**: Pass `--root <dir>` to confine all local file access (blocking `../` traversal, symlink escapes, and ancestor `Cargo.toml` reads outside the jail). Remote GitHub URLs are disabled by default unless `--allow-remote` is explicitly passed.

```sh
# Print ready-to-paste MCP client configuration snippets
# `claude`, `cursor`, `antigravity`, and `generic` output pure valid JSON (supporting --root and --allow-remote)
./leancat mcp --print-config claude > .mcp.json
./leancat mcp --print-config claude --root /path/to/solana-repo --allow-remote > .mcp.json
./leancat mcp --print-config cursor --root /path/to/solana-repo
./leancat mcp --print-config codex --root /path/to/solana-repo
./leancat mcp --print-config antigravity --root /path/to/solana-repo
./leancat mcp --print-config hermes --root /path/to/solana-repo

# Export drop-in agent SKILL.md guides (bundled under integrations/hermes/ and integrations/rattle/)
./leancat mcp --print-skill hermes > ~/.hermes/skills/leancat/SKILL.md
./leancat mcp --print-skill rattle > SKILL.md

# Or run the stdio MCP server directly (optionally jailed to a workspace root)
./leancat mcp --root /path/to/solana-repo
```

```json
{
  "mcpServers": {
    "leancat": {
      "command": "leancat",
      "args": ["mcp", "--root", "/path/to/solana-repo"]
    }
  }
}
```

## Rootbit (`.root`) Solana DSL + Lean 4 Verification

LEAN CAT has first-class support for **Rootbit (`.root`)** Solana programs — requiring zero external Rootbit CLI or Z3 binaries for static analysis and Lean 4 verification (`leancat doctor` also reports optional `rootbit` / `z3` availability):

- **Rootbit v2.5 Static Audit (`RB-001`–`RB-008`)**: Parses `program`, `struct`, `enum` / `checked enum`, `type ... lo..hi`, `error`, `pda`, `callee`, `clockvar`, `token2022` / `mint2022`, `invariant` / `ensures` / `prove`, `invoke` / `transfer_checked`, `close`, and `Rootbit.json` / `Rootbit.lock` manifests to detect missing `owned`/signer checks, unchecked enum cosplay, unconstrained `close()` beneficiary drains, missing PDA/vault/mint bindings, unguarded Token-2022 extensions, stale/negative oracle feeds, division-to-zero truncation, and `Rootbit.lock` SHA-256 drift.
- **Lean 4 Kernel-Checked Proofs & Counterexamples (`0 sorryAx`)**: Automatically synthesizes Lean 4 models for both clean Rootbit contracts (`rootbit_contract_proof` -> `VERIFIED_NO_SORRY`) and confirmed `RB-*` findings (`rootbit_vuln_counterexample` -> formal `∃` exploit witness) under `lean -DwarningAsError=true` with `#print axioms` verification.

```sh
# Audit a Rootbit (.root) workspace or single file
./leancat audit evals/solana/rootbit/rb-close-drain-vuln --out-dir .leancat/rb-close
./leancat audit evals/solana/rootbit/rb-pda-vault-fixed/src/main.root

# Run the 12-case Rootbit benchmark with live Lean 4 kernel verification
./leancat bench --suite rootbit --verify-lean
```

## Rattle (`.rt`) Solana Support & Cross-Language Equivalence (`leancat equiv`)

LEAN CAT audits both active Solana Rattle dialects (`lean-rattle` kernel functions and `rattlec` `#[entrypoint]`/`#[total]` contracts + `.verdict`/`.axioms`/`.antt` receipts) and proves cross-language kernel equivalence directly in Lean 4 (`0 sorryAx`):

- **Rattle Static Detectors (`RAT-001`–`RAT-008`)**: Detects unproven or contradicted `requires`/`ensures`/`#[total]` contracts, unverified `extern` / `sol_*` account boundaries, `[0; N]` sentinel state-zeroing, unchecked overflow/underflow & div-before-mul truncation, AnTT soundness escapes (`admit`/`sorry`/`postulate`/`--allow-holes`/SHA-256 drift), `unsafe` & 4 KB sBPF stack hazards, oracle/slippage/Token-2022 economic bugs, and vacuous preconditions.
- **Cross-Language Lean 4 Equivalence (`leancat equiv` / MCP `leancat_equiv`)**: Compares numeric and state kernels across any pair of **Rattle (`.rt`)**, **Rootbit (`.root`)**, and **Rust (`.rs`)**, proving either `EQUIVALENT_NO_SORRY` (`∀` equivalence + non-empty domain) or `DIVERGENCE_PROVED` (concrete `∃` counterexample witness) under `lean -DwarningAsError=true`.

```sh
# Audit a Rattle (.rt) program or benchmark case
./leancat audit evals/solana/rattle/rat-arith-underflow-vuln

# Prove cross-language equivalence (or concrete divergence) between .rt, .root, and .rs kernels
./leancat equiv path/to/kernel.rt path/to/kernel.root --fn swap_out --json

# Run the 12-case Rattle benchmark with live Lean 4 verification
./leancat bench --suite rattle --verify-lean
```

## Solana Security Benchmark Suite (`leancat bench`)

Run the reproducible paired vulnerable/safe Solana + Rootbit + Rattle benchmark harness across all 6 suites (`baseline`, `postmortems`, `contracts`, `multifile`, `rootbit`, `rattle`) and optionally verify live Lean 4 proofs (`--verify-lean`):

| Suite | Cases | TP | FN | FP | TN | Precision | Recall | F1 | FPR |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `baseline` | 29 | 14 | 0 | 0 | 15 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `postmortems` | 20 | 10 | 0 | 0 | 10 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `contracts` | 2 | 1 | 0 | 0 | 1 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `multifile` | 9 | 4 | 0 | 0 | 5 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `rootbit` | 12 | 6 | 0 | 0 | 6 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `rattle` | 12 | 6 | 0 | 0 | 6 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| **Total (Deterministic)** | **84** | **41** | **0** | **0** | **43** | **100.0%** | **100.0%** | **100.0%** | **0.0%** |

With `--verify-lean`, LEAN CAT additionally machine-checks synthesizable Rust, Rootbit, and Rattle benchmark cases live in Lean 4 (`VERIFIED_NO_SORRY` / `COUNTEREXAMPLE_PROVED`, **0** failed, **0 `sorryAx`**).

```sh
# Run all 6 benchmark suites in the terminal (~0.5s deterministic)
./leancat bench

# Run a single suite, include live Lean 4 checks, or export a Markdown/JSON leaderboard
./leancat bench --suite rattle --verify-lean
./leancat bench --suite rootbit --verify-lean
./leancat bench --suite multifile --out .leancat/bench-multifile.md
./leancat bench --suite contracts --verify-lean --json
./leancat bench --json
```

## Interactive Terminal Console

Launch the command-first console with `./leancat`, or open a Solana/Lean project directly:

```sh
./leancat
./leancat console --open evals/solana/vault-auth-vuln
```

| Command | Purpose |
| :--- | :--- |
| `/connect` · `/config` · `/doctor` | Configure masked BYOK providers/roles (`default`, `skeptic`, `prover`) and inspect Lean 4 / git / Aeneas / Rootbit / Rattle status |
| `/mcp [claude\|cursor\|codex\|antigravity\|hermes]` | Print copy-pasteable MCP server setup config (auto-passing `--root` when a local workspace is open) |
| `/open <path\|github-url>` | Ingest and audit any local Solana/Rootbit/Rattle/Lean repo, `.rs`/`.root`/`.rt`/`.lean` files, or GitHub URL |
| `/audit --llm` · `/audit --agentic` | Run multi-pass BYOK specialist audit + cross-model Adversarial Skeptic (+ read-only tool loop) |
| `/findings` · `/finding LC-001` | Browse findings, root causes, attack scenarios, skeptic notes, and Rust patches |
| `/surface` | Inspect the Solana Attack-Surface Privilege Matrix, state mutations, and Readiness Grade |
| `/graph [--json]` | Inspect cross-file call edges, shared state writers/readers, PDA namespaces, and propagated helper guards |
| `/poc [LC-001 ...] [--harness ...]` | Generate, preview, and export offline LiteSVM / Anchor / program-test exploit PoCs |
| `/contracts` | Display parsed inline `/// @leancat` Rust contracts and compiled Lean 4 signatures |
| `/exploits [query]` | Browse historic Solana exploit playbooks or view playbooks matched to the open workspace |
| `/aeneas [--verify-impl]` | Inspect Aeneas readiness, refactor hints, or verify contracts against extracted Lean 4 |
| `/bench [--suite <name>]` | Run the Solana security & Lean 4 benchmark suite |
| `/propose` · `/toggle FV-001` | Review and toggle proposed Lean 4 verification targets |
| `/approve` · `/prove` · `/verify [--only <prefix>] [--repair]` | SHA-256 approve the exact proposal and run Lean 4 verification / per-goal proof repair |
| `/verdict [out_path]` | Print or symlink-safely export the `.verdict.axioms` trust receipt |
| `/export report.html` | Save an HTML5, Markdown, SARIF 2.1.0, or JSON dossier |
| `/case cedar\|marble\|quartz\|slate` | Built-in synthetic formal-methods demos (`/evidence 1`, `/help`, `/quit`) |

## Deterministic Detector Catalog (71 Rules)

<details>
<summary><strong>Solana / Anchor / DeFi Detectors (<code>SOL-001</code>–<code>SOL-025</code>)</strong></summary>

- `SOL-001` Missing signer verification on authority/privileged accounts
- `SOL-002` Unchecked `AccountInfo` / `UncheckedAccount` without `/// CHECK:` or owner/address bounds
- `SOL-003` Missing authority binding (`has_one` / ownership constraint between state and signer)
- `SOL-004` Duplicate mutable account aliasing (`from` and `to` of same type without `key() !=`)
- `SOL-005` Non-canonical PDA derivation (`create_program_address` or `seeds` without `bump`)
- `SOL-006` Arbitrary CPI via unverified raw program `AccountInfo`
- `SOL-007` Re-initialization risk on `init_if_needed` without initialized guard
- `SOL-008` Unchecked arithmetic in instruction or pure math functions
- `SOL-009` Missing `overflow-checks = true` under `[profile.release]` in `Cargo.toml`
- `SOL-010` Lossy integer truncation casts (`as u64`, `as u32`, etc.)
- `SOL-011` Unvalidated `remaining_accounts` iteration
- `SOL-012` Vacuous / unreachable `Ok(())` instruction handlers (liveness deadlocks)
- `SOL-013` Unsafe manual account closing / account revival hazard
- `SOL-014` Account `realloc` hazards (`realloc::zero = false`, missing payer, unbounded size)
- `SOL-015` Unvalidated sysvar `AccountInfo` / `UncheckedAccount` (`clock`, `rent`, `instructions`)
- `SOL-016` Missing token mint or authority constraint on `TokenAccount` / `InterfaceAccount`
- `SOL-017` Stale account data read after CPI without `.reload()`
- `SOL-018` Weak/global PDA seeds or instruction-arg bump binding on user state
- `SOL-019` Precision loss via division before multiplication (`verify_in_lean`)
- `SOL-020` Vault share inflation / first-depositor rounding attack (`verify_in_lean`)
- `SOL-021` Oracle staleness, confidence interval, or non-positive price checks missing
- `SOL-022` Token-2022 transfer fee accounting mismatch crediting nominal amount (`verify_in_lean`)
- `SOL-023` Missing slippage protection (`min_out` / `max_in` / `min_shares`) in swap/liquidity handlers
- `SOL-024` Single-step authority/ownership transfer without two-step accept or non-default check
- `SOL-025` Cross-instruction missing pause/freeze guard on protocol state (`verify_in_lean`)

</details>

<details>
<summary><strong>Native Solana &amp; Pinocchio Detectors (<code>SOL-026</code>–<code>SOL-031</code>)</strong></summary>

- `SOL-026` Missing `.is_signer` check on privileged/authority native `AccountInfo` / Pinocchio `AccountView`
- `SOL-027` Missing `.owner == program_id` / `.is_owned_by(program_id)` ownership check before deserializing or mutating state
- `SOL-028` Missing `.is_writable` check before `try_borrow_mut_data`, `try_borrow_mut_lamports`, or `borrow_mut_data_unchecked`
- `SOL-029` Missing account discriminator or `is_initialized` guard on native deserialization (`try_from_slice`, `unpack`, `bytemuck`)
- `SOL-030` Unchecked `instruction_data` indexing without `.len()` / `split_first()` / `.get()` bounds guard (panic DoS)
- `SOL-031` Unsafe Pinocchio / native unchecked mutable borrow (`borrow_mut_data_unchecked`, `borrow_mut_lamports_unchecked`, `transmute`) without `.key() !=` aliasing guard

</details>

<details>
<summary><strong>Real-World Post-Mortem Exploit Detectors (<code>SOL-032</code>–<code>SOL-041</code>)</strong></summary>

- `SOL-032` Wormhole-class deprecated `load_instruction_at` or spoofable instructions sysvar lacking `sysvar::instructions::ID` verification
- `SOL-033` Cashio-class broken root-of-trust chain on unconstrained nested collateral/pool/mint accounts
- `SOL-034` Crema-class unvalidated tick/fee/reward/position account not bound to its pool/market
- `SOL-035` Nirvana-class spot-reserve price/valuation manipulation without TWAP or external oracle (`verify_in_lean`)
- `SOL-036` CPI return-data spoofing (`get_return_data()` without validating the returned `program_id`)
- `SOL-037` PDA variable-length seed concatenation collision (`a.as_bytes(), b.as_bytes()` without fixed-length/separator framing)
- `SOL-038` Flash-loan instructions-sysvar introspection bypass (missing relative index, `program_id`/discriminator, or stack-height check)
- `SOL-039` Token-2022 extension hazards (`PermanentDelegate`, `TransferHook`, `MintCloseAuthority`, `NonTransferable`) unchecked on `Mint`
- `SOL-040` Zero-copy / `AccountLoader` hazards (`.load_mut()` on `init` account instead of `.load_init()`, or unchecked `bytemuck` cast)
- `SOL-041` Unbounded on-chain `Vec` push/iteration compute-unit exhaustion DoS (`verify_in_lean`)

</details>

<details>
<summary><strong>Cross-File Workspace Graph Detectors (<code>SOL-042</code>–<code>SOL-045</code>)</strong></summary>

- `SOL-042` Cross-file PDA seed collision across separate instruction modules lacking distinct domain tags
- `SOL-043` Cross-file shared-state write / authority / pause guard asymmetry across mutating instructions
- `SOL-044` Cross-file unvalidated CPI program `AccountInfo` passed into a helper invoking `invoke` / `invoke_signed`
- `SOL-045` Cross-file unsafe account closure & revival hazard where one instruction drains lamports without discriminator zeroing and another reuses the account without a closed check

</details>

<details>
<summary><strong>Inline Contract Alignment Detectors (<code>CONTRACT-001</code>–<code>CONTRACT-003</code>)</strong></summary>

- `CONTRACT-001` Declared `@leancat requires` signer/authority relation missing strict Rust signer or authority binding (`verify_in_lean`)
- `CONTRACT-002` Declared `@leancat ensures` numeric range or balance-subtraction guard missing in Rust handler (`verify_in_lean`)
- `CONTRACT-003` Declared `@leancat total` handler is vacuous/deadlocked or contains an unbounded loop (`verify_in_lean`)

</details>

<details>
<summary><strong>Rootbit (<code>.root</code>) Solana DSL Detectors (<code>RB-001</code>–<code>RB-008</code>)</strong></summary>

- `RB-001` Mutable state account missing `owned` modifier or signer authority binding (`verify_in_lean`)
- `RB-002` Unchecked plain `enum` or missing `kind`/`disc` discriminant check enabling account cosplay (`verify_in_lean`)
- `RB-003` Unconstrained `close(state, recipient)` beneficiary lamport drain (`verify_in_lean`)
- `RB-004` Missing PDA derivation, vault authority, or mint binding on token/CPI flows (`verify_in_lean`)
- `RB-005` Unguarded Token-2022 (`token2022`/`mint2022`) transfer missing `has_extension(...)` fee/hook check (`verify_in_lean`)
- `RB-006` Stale, negative, or unvalidated `clockvar` / oracle feed price acceptance (`verify_in_lean`)
- `RB-007` Division-to-zero truncation, out-of-range error code (`< 16` or `> 2147483647`), invalid `type` range bounds, or missing formal contracts (`verify_in_lean`)
- `RB-008` `Rootbit.lock` package-key traversal or vendor SHA-256 integrity mismatch

</details>

<details>
<summary><strong>Rattle (<code>.rt</code>) Solana Detectors (<code>RAT-001</code>–<code>RAT-008</code>)</strong></summary>

- `RAT-001` Unproven or contradicted native `requires`/`ensures`/`#[total]` contracts lacking a clean matching `.verdict`/`.axioms` receipt (`verify_in_lean`)
- `RAT-002` Unverified Solana `extern` / `sol_*` syscall & account boundary assumptions missing signer/owner/PDA checks (`verify_in_lean`)
- `RAT-003` Sentinel `[0; N]` state-zeroing error return or weak tag/discriminant guard (`verify_in_lean`)
- `RAT-004` Unchecked fixed-width arithmetic overflow/underflow or division-before-multiplication precision loss (`verify_in_lean`)
- `RAT-005` AnTT soundness escapes (`admit`, `sorry`, `postulate`, `--allow-holes`, `--allow-axioms`, `:with-axioms`) or `.verdict`/`.axioms` SHA-256 drift (`verify_in_lean`)
- `RAT-006` Raw `unsafe` pointer/slice casts, unbounded loops, or sBPF 4 KB stack-frame overflow hazards (`verify_in_lean`)
- `RAT-007` Protocol-level economic exploits beyond local `ensures` (oracle staleness/confidence, AMM slippage, Token-2022 fees) (`verify_in_lean`)
- `RAT-008` Vacuous preconditions or deadlocked `#[total]` liveness (`verify_in_lean`)

</details>

<details>
<summary><strong>Lean 4 Soundness &amp; Trust-Boundary Detectors (<code>LEAN-001</code>–<code>LEAN-007</code>)</strong></summary>

- `LEAN-001` Unproved `sorry` / `admit` placeholders (`sorryAx`)
- `LEAN-002` Custom `axiom` declarations expanding the trust boundary
- `LEAN-003` Kernel escapes (`@[implemented_by]`, `@[extern]`, `native_decide`, `unsafe`)
- `LEAN-004` `partial def` declarations bypassing termination checking
- `LEAN-005` `opaque` declarations hiding definitions from the kernel
- `LEAN-006` Missing `#print axioms` verification gate in proof suites
- `LEAN-007` Missing pinned `lean-toolchain` in multi-file Lean projects

</details>

## Tests & Verification

```sh
python3 -m unittest -v
python3 scripts/test-console.py
./scripts/check-demo.sh vault
./scripts/check-demo.sh queue
```

The paired 84-case benchmark in `evals/solana/` (plus **189** unit and integration tests) verifies both recall on vulnerable Anchor/DeFi/Native/Pinocchio/multi-file/Rootbit/Rattle programs (`*-vuln`) and zero false positives on their fixed counterparts (`*-fixed` / `*-safe`), plus live Lean 4 contract proofs, exploit counterexamples, cross-language equivalence (`leancat equiv`), Aeneas implementation proofs, and per-goal proof repair.

## Scope & Epistemic Boundaries

LEAN CAT strictly separates **static/LLM security audits**, **abstract Lean 4 state-model proofs**, **direct DSL-to-Lean translations**, and **compiler-extracted Rust proofs**:

- Security audits never claim formal correctness or deployment certification.
- Lean 4 checks forbid `sorryAx`, custom `axiom`, `unsafe`, `implemented_by`, `native_decide`, raw/interpolated string escapes (`r#"..."#`, `s!"..."`), and `set_option linter.*` overrides, verify frozen theorem statements byte-for-byte during `--repair`, and explicitly distinguish `implementation_link: "abstract_model_synthesized_from_ir"` and `"rattle_direct_lean_translation"` (with `[EXTERNAL_TRUST_BOUNDARY]` tags for unverified MIR → sBPF lowering and `extern sol::*` syscalls) from compiler-extracted Aeneas implementation proofs (`implementation_link: "aeneas_extracted_rust_implementation"` / `"aeneas_llbc_extracted_rust"`).
- Built-in synthetic demos (`cedar`, `marble`, `quartz`, `slate`) and fixture commands (`inputs`/`plan`/`inspect`/`approve`/`check-approval`/`prove-fixture`) remain fully supported (`plan` always requires explicit `--allow-model-input`).
