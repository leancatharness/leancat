# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in **LEAN CAT** itself (for example, path/symlink traversal, command injection, credential handling, or Lean soundness bypasses), please report it privately via **GitHub Security Advisories** on this repository (`Security` -> `Report a vulnerability`) rather than opening a public issue.

Please include:
- A clear description of the issue and affected component
- Minimal reproduction steps or proof-of-concept input
- Impact assessment

## Scope & Intended Use

- **LEAN CAT** is an offline-first security audit and formal verification harness for Solana Rust, Rootbit (`.root`), Rattle (`.rt`), and Lean 4 codebases.
- Generated exploit PoCs (`leancat poc`) are strictly local-sandbox verification templates (`LiteSVM` / `Anchor` / `solana-program-test`) intended for authorized security testing on code you own or have permission to audit.
- Static/LLM audits do not constitute formal certification; review every `.verdict.axioms` receipt and `[EXTERNAL_TRUST_BOUNDARY]` before relying on verification outputs.
