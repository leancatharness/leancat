# LEAN CAT

LEAN CAT is a model-agnostic BYOK Solana Rust & Lean 4 cybersecurity audit and formal verification harness. Give it local Rust/Lean files, an Anchor workspace, or a GitHub repository URL:

1. **Cybersecurity Audit (45 Solana + 3 Contract + 7 Lean 4 Deterministic Detectors)** — parses Anchor, Native `solana-program`, and Pinocchio Rust code into a Program IR and Lean 4 projects into a Lean IR, constructs a Cross-File Workspace Call Graph with inter-procedural helper guard propagation, extracts inline `/// @leancat` Rust contracts (`requires` / `ensures` / `invariant` / `total`), detects the Solana framework automatically, computes an Attack-Surface Privilege Matrix & Readiness Verdict (`BLOCK_MAINNET` / `NEEDS_REMEDIATION` / `CONDITIONAL_PASS` / `PASS_STATIC_GATE`), matches real-world Solana post-mortems, and renders audit-firm dossiers (`terminal`, self-contained `report.html`, `REPORT.md`, `report.sarif`, `audit.json`).
2. **Cross-File Workspace Graph & Inter-Procedural Analysis (`leancat graph` / `/graph`)** — indexes multi-file Rust workspaces (`mod` declarations, `use` imports, helper functions, cross-file call edges, shared state account writers/readers, and PDA seed namespaces), propagates validated signer/owner/authority/pause checks across helper boundaries to eliminate false positives on well-structured protocols, and runs 4 cross-file detectors (`SOL-042`–`SOL-045`).
3. **Offline Exploit PoC Generator (`leancat poc` / `/poc`)** — deterministically synthesizes local-sandbox Rust exploit test templates targeting **LiteSVM** (`litesvm`), **Anchor** (`anchor`), or **solana-program-test** (`program-test`) for audited Solana and contract findings, complete with attack steps, concrete assertions, offline safety banner, and symlink-safe file export (`--out-dir`).
4. **Solana Exploit Brain (`leancat exploits` & Dynamic Playbook Retrieval)** — built-in library of 12 historic Solana exploit & Sealevel attack playbooks (`Wormhole`, `Cashio`, `Crema`, `Nirvana`, `Mango`, `Jet`, CPI return-data, PDA seed collisions, instructions introspection, Token-2022 extensions, zero-copy `AccountLoader`, unbounded `Vec` CU exhaustion) paired with 10 deterministic post-mortem detectors (`SOL-032`–`SOL-041`) and dynamic attack-surface retrieval that injects targeted audit checklists into Specialist BYOK auditors and false-positive guardrails into the Adversarial Skeptic.
5. **Aeneas Rust-to-Lean 4 Extraction & Implementation Proofs (`leancat aeneas --verify-impl`)** — classifies every Rust function as Aeneas `ready`, `refactorable` (with functional-core refactor hints), or `incompatible`, exports a standalone zero-dependency compilable pure-Rust crate (`--export-crate`), drives `charon` + `aeneas -backend lean` (`--extract-lean`), checks structural refinement alignment (detecting missing functions, signature drift, or forbidden Lean escapes), and verifies inline `/// @leancat` contracts directly against Aeneas-extracted Lean 4 definitions (`IMPLEMENTATION_LINK: aeneas_extracted_rust_implementation`).
6. **Reusable GitHub Action (`action.yml`) & CI Gate (`leancat ci`)** — drop-in composite GitHub Action (`leancatharness/leancat@main`) and `leancat ci` gate that block PRs on configurable severity thresholds (`--fail-on critical|high|medium|low|never`) or drifted/failing Lean 4 proofs, generate XSS-safe Pull Request comments (`pr-comment.md`), emit `<out-dir>/leancat.verdict.axioms`, upload SARIF 2.1.0 to GitHub Code Scanning, and scaffold minimal-permission workflows (`--init-workflow`).
7. **Solana Security & Lean 4 Benchmark Harness (`leancat bench` / `/bench`)** — reproducible evaluation harness across 60 paired vulnerable/safe Solana programs (`baseline`, `postmortems`, `contracts`, `multifile`) reporting TP/FN/FP/TN, Precision, Recall, F1, FPR, latency, and optional live Lean 4 proof rates (`--verify-lean`) in terminal, `leancat.bench.v1` JSON, or XSS-safe Markdown leaderboards.
8. **Model-Agnostic BYOK Agentic Harness** — bring your own API key for **Google Gemini**, **Anthropic Claude**, **OpenAI**, **OpenRouter**, **Ollama** (local), or **Codex CLI**. Run multi-pass specialist audits with an **Adversarial Skeptic** cross-model critic (`--provider anthropic --skeptic-provider google`) and a sandboxed read-only **agentic tool-use investigation loop** (`--agentic`).
9. **Inline Rust Contracts (`leancat contracts`), `.verdict.axioms` Trust Receipts & Per-Goal Lean 4 Proof-Repair** — write inline `/// @leancat requires { ... }`, `/// @leancat ensures { ... }`, `/// @leancat invariant { ... }`, and `/// @leancat total` doc-comment contracts directly on Solana Rust handlers and `#[account]` structs; separate mechanical Rust/Anchor patches from high-ROI mathematical invariants; require a SHA-256 human approval receipt before proving; run `lean -DwarningAsError=true` with `#print axioms` hygiene (forbidding `sorryAx` and custom axioms); emit deterministic `.verdict.axioms` trust receipts (`--verdict-out` / `/verdict`); and run targeted per-goal LLM-assisted proof repair (`--repair --only <prefix>`) with structured Lean 4 `unsolved goals` feedback and cryptographically locked theorem statements.

Python 3.9+ stdlib-only with zero mandatory third-party dependencies.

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

Connect any supported provider once via `leancat connect` (stored locally with strict `0600` file permissions under `~/.config/leancat/config.json`, or override with `LEANCAT_CONFIG`), or supply standard environment variables (`GEMINI_API_KEY`/`GOOGLE_API_KEY`, `ANTHROPIC_API_KEY`, `OPENAI_API_KEY`, `OPENROUTER_API_KEY`, `OLLAMA_BASE_URL`):

```sh
# Connect your preferred primary auditor (interactive getpass prompt if --api-key is omitted)
./leancat connect --provider google --model gemini-2.5-pro
./leancat connect --provider anthropic --model claude-sonnet-4-20250514
./leancat connect --provider openai --model gpt-4.1
./leancat connect --provider openrouter --model anthropic/claude-sonnet-4
./leancat connect --provider ollama --model qwen2.5-coder:32b --base-url http://localhost:11434
./leancat connect --provider codex

# Optional: pin separate models for cross-model adversarial skeptic & Lean 4 prover roles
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

You can also install `leancat` into a Python environment via `pip install -e .` (or `pipx install .`).

## Inline `/// @leancat` Contracts, `.verdict.axioms` Receipts & Per-Goal Proof Repair

Developers can annotate Solana/Anchor handlers and `#[account]` structs directly in Rust doc comments — ordinary `///` doc comments without `@leancat` are ignored so existing unannotated repositories produce zero noise:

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
- **`.verdict.axioms` Trust Receipts (`--verdict-out` / `/verdict` / `leancat ci`)**: Every Lean 4 verification emits a deterministic `leancat.verdict.axioms.v1` plaintext receipt listing the overall verdict (`VERIFIED_NO_SORRY`, `COUNTEREXAMPLE_PROVED`, or `FAILED`), SHA-256 provenance hashes, exact Lean kernel axioms per theorem (`[THEOREMS]`), external trust-boundary assumptions (`[EXTERNAL_TRUST_BOUNDARY]`), and explicit scope exclusions (`[NOT_CLAIMED]`). Written symlink-safely via `O_NOFOLLOW`.
- **Per-Goal `--only` Verification & Proof Repair**: Pass repeatable `--only <prefix>` flags to `leancat verify` (or `/prove --only <prefix>` and `/prove --repair --only <prefix>` in the console) to focus proof checking and LLM proof repair on specific theorem names/prefixes while feeding structured Lean 4 `unsolved goals` (`hypotheses` and target `⊢` goal) into subsequent repair attempts with frozen definitions and theorem statements locked.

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
- When running `--llm` / `--agentic` across any BYOK provider (Gemini, Claude, OpenAI, OpenRouter, Ollama, Codex), matched post-mortem audit checklists are injected into both Specialist Auditor prompts while their `false_positive_guardrails` are injected into the Adversarial Skeptic prompt to suppress false alarms on safe code.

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

## Solana Security Benchmark Suite (`leancat bench`)

Run the reproducible paired vulnerable/safe Solana benchmark harness across all 4 suites (`baseline`, `postmortems`, `contracts`, `multifile`) and optionally verify live Lean 4 proofs (`--verify-lean`):

| Suite | Cases | TP | FN | FP | TN | Precision | Recall | F1 | FPR |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `baseline` | 29 | 14 | 0 | 0 | 15 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `postmortems` | 20 | 10 | 0 | 0 | 10 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `contracts` | 2 | 1 | 0 | 0 | 1 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| `multifile` | 9 | 4 | 0 | 0 | 5 | **100.0%** | **100.0%** | **100.0%** | **0.0%** |
| **Total (Deterministic)** | **60** | **29** | **0** | **0** | **31** | **100.0%** | **100.0%** | **100.0%** | **0.0%** |

With `--verify-lean`, LEAN CAT additionally checks **46/46** synthesizable benchmark cases in Lean 4 (**33** `VERIFIED_NO_SORRY`, **13** `COUNTEREXAMPLE_PROVED`, **164** theorems, **0** failed, **0 `sorryAx`**).

```sh
# Run all 4 benchmark suites in the terminal (~0.4s deterministic)
./leancat bench

# Run a single suite, include live Lean 4 checks, or export a Markdown/JSON leaderboard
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

Inside the console:
- `/connect` — interactive BYOK wizard (Google Gemini, Anthropic, OpenAI, OpenRouter, Ollama, Codex) with hidden `getpass` key entry and optional role (`default`, `skeptic`, `prover`)
- `/config` / `/doctor` — inspect masked BYOK config, cross-model routes, Lean 4 toolchain, and git status
- `/open <path|github-url>` — ingest and audit any local Solana/Lean repo, `.rs`/`.lean` files, or GitHub URL
- `/audit --llm` / `/audit --agentic` — run multi-pass LLM audit (and read-only agentic investigation) using your configured BYOK auditor + skeptic routes
- `/findings` / `/finding LC-001` — browse and drill into findings, root causes, attack scenarios, skeptic notes, and Rust patches
- `/surface` — inspect the Solana Attack-Surface Privilege Matrix, state mutations, and Readiness Grade
- `/graph [--json]` — inspect the open workspace's cross-file call graph, shared state writers/readers, PDA namespaces, and propagated helper guards
- `/poc [LC-001 ...] [--harness litesvm|anchor|program-test] [--out <dir>] [--force]` — generate, inspect, and optionally export offline local-sandbox exploit PoC templates for open workspace findings
- `/contracts` — display parsed inline `/// @leancat` Rust contracts (`requires` / `ensures` / `invariant` / `total`) and compiled Lean 4 signatures for the open workspace
- `/exploits [query]` — browse historic Solana exploit playbooks, search by keyword/rule, or (with no query inside an open workspace) inspect the post-mortems matched to THIS workspace's attack surface
- `/aeneas [--verify-impl] [--extracted-lean-dir <dir>]` — inspect Aeneas Rust-to-Lean 4 extraction readiness, refactor hints, toolchain status, or run implementation proof verification
- `/bench [--suite <name>] [--verify-lean] [--json]` — run the Solana security benchmark suite and view precision/recall/F1/FPR metrics
- `/propose` / `/toggle FV-001` — inspect and select proposed Lean 4 verification targets
- `/approve` / `/prove` / `/prove --only <prefix>` / `/prove --repair --only <prefix>` — SHA-256 approve the exact proposal and run Lean 4 verification (optionally filtered by theorem prefix and/or with per-goal LLM proof-repair)
- `/verdict [out_path]` — print the `.verdict.axioms` trust receipt after `/prove`, or export it symlink-safely to `out_path`
- `/export report.html` — save an HTML5, Markdown, SARIF 2.1.0, or JSON dossier
- `/case cedar|marble|quartz|slate`, `/evidence 1`, `/help`, `/quit` — built-in synthetic formal-methods demos

## Deterministic Detectors (45 Solana + 3 Contract + 7 Lean 4)

### Solana / Anchor / DeFi Detectors (`SOL-001`–`SOL-025`)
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

### Native Solana & Pinocchio Detectors (`SOL-026`–`SOL-031`)
- `SOL-026` Missing `.is_signer` check on privileged/authority native `AccountInfo` / Pinocchio `AccountView`
- `SOL-027` Missing `.owner == program_id` / `.is_owned_by(program_id)` ownership check before deserializing or mutating state
- `SOL-028` Missing `.is_writable` check before `try_borrow_mut_data`, `try_borrow_mut_lamports`, or `borrow_mut_data_unchecked`
- `SOL-029` Missing account discriminator or `is_initialized` guard on native deserialization (`try_from_slice`, `unpack`, `bytemuck`)
- `SOL-030` Unchecked `instruction_data` indexing without `.len()` / `split_first()` / `.get()` bounds guard (panic DoS)
- `SOL-031` Unsafe Pinocchio / native unchecked mutable borrow (`borrow_mut_data_unchecked`, `borrow_mut_lamports_unchecked`, `transmute`) without `.key() !=` aliasing guard

### Real-World Post-Mortem Exploit Detectors (`SOL-032`–`SOL-041`)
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

### Cross-File Workspace Graph Detectors (`SOL-042`–`SOL-045`)
- `SOL-042` Cross-file PDA seed collision across separate instruction modules lacking distinct domain tags
- `SOL-043` Cross-file shared-state write / authority / pause guard asymmetry across mutating instructions
- `SOL-044` Cross-file unvalidated CPI program `AccountInfo` passed into a helper invoking `invoke` / `invoke_signed`
- `SOL-045` Cross-file unsafe account closure & revival hazard where one instruction drains lamports without discriminator zeroing and another reuses the account without a closed check

### Inline Contract Alignment Detectors (`CONTRACT-001`–`CONTRACT-003`)
- `CONTRACT-001` Declared `@leancat requires` signer/authority relation missing strict Rust signer or authority binding (`verify_in_lean`)
- `CONTRACT-002` Declared `@leancat ensures` numeric range or balance-subtraction guard missing in Rust handler (`verify_in_lean`)
- `CONTRACT-003` Declared `@leancat total` handler is vacuous/deadlocked or contains an unbounded loop (`verify_in_lean`)

### Lean 4 Soundness & Trust-Boundary Detectors (`LEAN-001`–`LEAN-007`)
- `LEAN-001` Unproved `sorry` / `admit` placeholders (`sorryAx`)
- `LEAN-002` Custom `axiom` declarations expanding the trust boundary
- `LEAN-003` Kernel escapes (`@[implemented_by]`, `@[extern]`, `native_decide`, `unsafe`)
- `LEAN-004` `partial def` declarations bypassing termination checking
- `LEAN-005` `opaque` declarations hiding definitions from the kernel
- `LEAN-006` Missing `#print axioms` verification gate in proof suites
- `LEAN-007` Missing pinned `lean-toolchain` in multi-file Lean projects

## Tests & Paired Solana Benchmark

```sh
python3 -m unittest -v
python3 scripts/test-console.py
./scripts/check-demo.sh vault
./scripts/check-demo.sh queue
```

The paired benchmark in `evals/solana/` verifies both recall on vulnerable Anchor/DeFi programs (`*-vuln`) and zero false positives on their fixed counterparts (`*-fixed`), plus live Lean 4 proof, counterexample, and proof-repair checks.

## Scope & Epistemic Boundaries

LEAN CAT strictly separates **static/LLM security audits**, **abstract Lean 4 state-model proofs**, and **compiler-extracted Rust proofs**:
- Security audits never claim formal correctness or deployment certification.
- Lean 4 checks forbid `sorryAx`, custom `axiom`, `unsafe`, and `implemented_by`, verify frozen theorem statements byte-for-byte during `--repair`, and explicitly distinguish `implementation_link: "abstract_model_synthesized_from_ir"` from compiler-extracted Aeneas implementation proofs (`implementation_link: "aeneas_extracted_rust_implementation"` / `"aeneas_llbc_extracted_rust"`).
- Built-in synthetic demos (`cedar`, `marble`, `quartz`, `slate`) and legacy `inputs`/`plan`/`inspect`/`approve`/`check-approval`/`prove-fixture` commands remain fully supported (`plan` always requires explicit `--allow-model-input`).
