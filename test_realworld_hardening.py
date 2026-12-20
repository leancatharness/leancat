"""Comprehensive offline regression tests for real-world Solana hardening.

Covers every parser, ingestion, workspace-graph, and detector hardening fix
using self-contained `tempfile.TemporaryDirectory` fixtures (zero external
repository dependencies, Python 3.9+ stdlib-only), paired with positive
vulnerability counterparts to verify zero recall loss.
"""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from typing import Dict, List, Set, Tuple

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat.analyze.native_solana import analyze_native_solana  # noqa: E402
from leancat.analyze.rust_parser import (  # noqa: E402
    mask_rust_code,
    parse_program_ir,
    strip_rust_test_blocks,
)
from leancat.audit import run_security_audit  # noqa: E402
from leancat.bench import BENCH_SUITES, run_benchmark_suite  # noqa: E402
from leancat.ingest import ingest_target  # noqa: E402


ANCHOR_PROGRAM_CARGO_SAFE = """\
[package]
name = "vault_program"
version = "0.1.0"
edition = "2021"

[lib]
crate-type = ["cdylib", "lib"]

[dependencies]
anchor-lang = "0.30.1"

[profile.release]
overflow-checks = true
"""

ANCHOR_PROGRAM_CARGO_NO_RELEASE = """\
[package]
name = "vault_program"
version = "0.1.0"
edition = "2021"

[lib]
crate-type = ["cdylib", "lib"]

[dependencies]
anchor-lang = "0.30.1"
"""

NATIVE_PROGRAM_CARGO_SAFE = """\
[package]
name = "native_pool"
version = "0.1.0"
edition = "2021"

[lib]
crate-type = ["cdylib", "lib"]

[dependencies]
solana-program = "1.18.0"
borsh = "0.10.3"

[profile.release]
overflow-checks = true
"""

NATIVE_PROGRAM_CARGO_NO_RELEASE = """\
[package]
name = "native_pool"
version = "0.1.0"
edition = "2021"

[lib]
crate-type = ["cdylib", "lib"]

[dependencies]
solana-program = "1.18.0"
borsh = "0.10.3"
"""


def _write_tree(root: Path, files: Dict[str, str]) -> None:
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")


def _audit_dir(root: Path, *, include_tests: bool = False) -> Tuple[dict, object]:
    ws = ingest_target([str(root)], include_tests=include_tests)
    try:
        return run_security_audit(ws, allow_model_input=False)
    finally:
        ws.cleanup()


def _rule_ids(report: dict) -> Set[str]:
    return {f["rule_id"] for f in report.get("findings", [])}


def _findings_for(report: dict, rule_id: str) -> List[dict]:
    return [f for f in report.get("findings", []) if f["rule_id"] == rule_id]


def _evidence_lines(report: dict, rule_id: str, file_path: str) -> Set[int]:
    lines: Set[int] = set()
    for f in _findings_for(report, rule_id):
        for ev in f.get("evidence", []):
            if ev.get("file") == file_path:
                lines.add(int(ev["line"]))
    return lines


class RealWorldHardeningTests(unittest.TestCase):
    # ------------------------------------------------------------------
    # 1. #[cfg(test)] & #[test] exclusion + exact production line numbers
    # ------------------------------------------------------------------
    def test_cfg_test_and_test_fn_excluded_with_zero_findings_when_prod_clean(self) -> None:
        lib_rs = """\
use anchor_lang::prelude::*;

declare_id!("11111111111111111111111111111111");

#[cfg(test)]
mod pre_tests {
    use anchor_lang::prelude::*;
    use solana_program::program::invoke;
    use solana_program::sysvar::instructions::load_instruction_at;

    #[derive(Accounts)]
    pub struct DirtyTestAccounts<'info> {
        pub unchecked_any: AccountInfo<'info>,
    }

    pub fn ugly_math_in_test(a: u64, b: u64) -> u32 {
        let sum = a + b * 3;
        sum as u32
    }

    pub fn ugly_cpi_in_test(ix: &solana_program::instruction::Instruction, accs: &[AccountInfo]) -> Result<()> {
        let _ = load_instruction_at(0, &accs[0]);
        let _ = invoke(ix, accs);
        Ok(())
    }
}

#[program]
pub mod clean_vault {
    use super::*;

    pub fn deposit(ctx: Context<Deposit>, amount: u64) -> Result<()> {
        ctx.accounts.vault.balance = ctx
            .accounts
            .vault
            .balance
            .checked_add(amount)
            .ok_or(ErrorCode::Overflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Deposit<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}

#[error_code]
pub enum ErrorCode {
    #[msg("Overflow")]
    Overflow,
}

#[test]
fn standalone_dirty_unit_test() {
    let x: u64 = 999_999;
    let y: u64 = 123_456;
    let z = x + y;
    let _trunc = z as u16;
}

#[tokio::test]
async fn async_dirty_test() {
    let a: u64 = 10;
    let b: u64 = 20;
    let _ = (a + b) as u8;
}

#[cfg(all(feature = "test-bpf", test))]
mod extra_cfg_all_tests {
    pub fn helper(v: u64) -> u16 {
        (v + 7) as u16
    }
}
"""
        only_tests_rs = """\
#![cfg(test)]

pub fn file_wide_test_helper(a: u64, b: u64) -> u16 {
    let total = a + b * 10;
    total as u16
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": lib_rs,
                    "src/inner_cfg_test_mod.rs": only_tests_rs,
                },
            )
            report, ir = _audit_dir(root)
            self.assertIn("src/inner_cfg_test_mod.rs", ir.masked_files)
            self.assertEqual(
                report["findings"],
                [],
                f"Expected 0 findings from #[cfg(test)]/#[test]/#![cfg(test)], got: {report['findings']}",
            )
            # File-wide #![cfg(test)] should preserve line count via blank lines
            self.assertEqual(
                len(ir.masked_files["src/inner_cfg_test_mod.rs"].splitlines()),
                len(only_tests_rs.splitlines()),
            )

    def test_cfg_test_preserves_exact_line_numbers_for_prod_bugs_and_cfg_not_test(self) -> None:
        lib_rs = """\
use anchor_lang::prelude::*;

declare_id!("11111111111111111111111111111111");

#[cfg(test)]
mod top_tests {
    pub fn ignored_bug(a: u64, b: u64) -> u32 {
        let sum = a + b;
        sum as u32
    }
}

#[program]
pub mod prod_vault {
    use super::*;

    pub fn risky_deposit(ctx: Context<RiskyDeposit>, amount: u64) -> Result<()> {
        let next = ctx.accounts.vault.balance + amount;
        let small = next as u32;
        ctx.accounts.vault.balance = small as u64;
        Ok(())
    }
}

#[cfg(not(test))]
pub fn prod_only_math(x: u64, y: u64) -> u32 {
    let res = x + y;
    res as u32
}

#[derive(Accounts)]
pub struct RiskyDeposit<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}
"""
        lines = lib_rs.splitlines()
        expected_add_line = next(
            idx + 1 for idx, ln in enumerate(lines) if "let next = ctx.accounts.vault.balance + amount;" in ln
        )
        expected_cast_line = next(
            idx + 1 for idx, ln in enumerate(lines) if "let small = next as u32;" in ln
        )
        expected_not_test_cast_line = next(
            idx + 1 for idx, ln in enumerate(lines) if "res as u32" in ln
        )

        # Verify line count is strictly preserved by strip_rust_test_blocks
        masked = strip_rust_test_blocks(mask_rust_code(lib_rs))
        self.assertEqual(len(masked.splitlines()), len(lines))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_NO_RELEASE,
                    "src/lib.rs": lib_rs,
                },
            )
            report, _ = _audit_dir(root)
            sol008_lines = _evidence_lines(report, "SOL-008", "src/lib.rs")
            sol010_lines = _evidence_lines(report, "SOL-010", "src/lib.rs")
            self.assertIn(expected_add_line, sol008_lines)
            self.assertIn(expected_cast_line, sol010_lines)
            # #[cfg(not(test))] must NOT be stripped
            self.assertIn(expected_not_test_cast_line, sol010_lines)
            # Nothing from lines 5-11 (top_tests) may fire
            for f in report["findings"]:
                for ev in f.get("evidence", []):
                    if ev.get("file") == "src/lib.rs":
                        self.assertNotIn(ev["line"], range(5, 12))

    # ------------------------------------------------------------------
    # 2. tests/, benches/, cli/, clients/, *_test.rs skipping vs explicit file
    # ------------------------------------------------------------------
    def test_non_program_dirs_and_test_files_skipped_but_explicit_target_works(self) -> None:
        clean_lib = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[program]
pub mod clean_app {
    use super::*;
    pub fn ping(ctx: Context<Ping>) -> Result<()> {
        ctx.accounts.state.counter = ctx.accounts.state.counter.checked_add(1).ok_or(ErrCode::Ov)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Ping<'info> {
    #[account(mut, has_one = owner)]
    pub state: Account<'info, State>,
    pub owner: Signer<'info>,
}

#[account]
pub struct State {
    pub owner: Pubkey,
    pub counter: u64,
}

#[error_code]
pub enum ErrCode {
    #[msg("ov")]
    Ov,
}
"""
        ugly_code = """\
pub fn nasty_harness(a: u64, b: u64) -> u32 {
    let total = a + b;
    total as u32
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": clean_lib,
                    "src/math_test.rs": ugly_code,
                    "src/test_helpers.rs": ugly_code,
                    "build.rs": ugly_code,
                    "tests/integration.rs": ugly_code,
                    "benches/perf.rs": ugly_code,
                    "fuzz/fuzz_target.rs": ugly_code,
                    "cli/src/main.rs": ugly_code,
                    "clients/cli/src/main.rs": ugly_code,
                },
            )

            # Default directory ingestion excludes test/bench/cli/build files
            ws_default = ingest_target([str(root)])
            try:
                self.assertEqual(set(ws_default.rust_files.keys()), {"src/lib.rs"})
                report_default, _ = run_security_audit(ws_default, allow_model_input=False)
                self.assertEqual(report_default["findings"], [])
            finally:
                ws_default.cleanup()

            # include_tests=True brings test/bench files back in
            ws_with_tests = ingest_target([str(root)], include_tests=True)
            try:
                self.assertIn("tests/integration.rs", ws_with_tests.rust_files)
                self.assertIn("benches/perf.rs", ws_with_tests.rust_files)
            finally:
                ws_with_tests.cleanup()

            # Explicit file targeting MUST still ingest and audit a file inside tests/
            explicit_test_file = root / "tests/integration.rs"
            ws_explicit = ingest_target([str(explicit_test_file)])
            try:
                self.assertIn("integration.rs", ws_explicit.rust_files)
                report_explicit, _ = run_security_audit(ws_explicit, allow_model_input=False)
                self.assertIn("SOL-010", _rule_ids(report_explicit))
            finally:
                ws_explicit.cleanup()

    def test_multicrate_offchain_client_crate_filtered_while_program_retained(self) -> None:
        workspace_cargo = """\
[workspace]
members = ["programs/vault", "sdk/rs"]

[profile.release]
overflow-checks = true
"""
        offchain_sdk_cargo = """\
[package]
name = "vault_sdk"
version = "0.1.0"
edition = "2021"

[dependencies]
solana-rpc-client = "1.18.0"
clap = "4.0"
"""
        offchain_sdk_rs = """\
pub fn display_tx(a: u64, b: u64) -> u32 {
    let x = a + b;
    x as u32
}
"""
        clean_program_rs = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[program]
pub mod vault {
    use super::*;
    pub fn touch(ctx: Context<Touch>) -> Result<()> {
        ctx.accounts.vault.val = ctx.accounts.vault.val.checked_add(1).ok_or(VaultErr::Ov)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Touch<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub val: u64,
}

#[error_code]
pub enum VaultErr {
    #[msg("ov")]
    Ov,
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": workspace_cargo,
                    "programs/vault/Cargo.toml": ANCHOR_PROGRAM_CARGO_NO_RELEASE,
                    "programs/vault/src/lib.rs": clean_program_rs,
                    "sdk/rs/Cargo.toml": offchain_sdk_cargo,
                    "sdk/rs/src/lib.rs": offchain_sdk_rs,
                },
            )
            ws = ingest_target([str(root)])
            try:
                self.assertEqual(set(ws.rust_files.keys()), {"programs/vault/src/lib.rs"})
                report, _ = run_security_audit(ws, allow_model_input=False)
                self.assertEqual(report["findings"], [])
            finally:
                ws.cleanup()

    # ------------------------------------------------------------------
    # 3. Multi-crate workspace [profile.release] inheritance & crate kinds
    # ------------------------------------------------------------------
    def test_workspace_root_overflow_checks_inherited_and_missing_still_triggers_sol009(self) -> None:
        clean_program_rs = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[program]
pub mod member_vault {
    use super::*;
    pub fn bump_val(ctx: Context<BumpVal>) -> Result<()> {
        ctx.accounts.vault.val = ctx.accounts.vault.val.checked_add(1).ok_or(ErrCode::Ov)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct BumpVal<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub val: u64,
}

#[error_code]
pub enum ErrCode {
    #[msg("ov")]
    Ov,
}
"""
        root_cargo_with_overflow = """\
[workspace]
members = ["programs/*"]

[profile.release]
overflow-checks = true
"""
        root_cargo_without_overflow = """\
[workspace]
members = ["programs/*"]
"""
        # Case A: Root Cargo.toml sets overflow-checks = true, member omits it -> 0 SOL-009
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": root_cargo_with_overflow,
                    "programs/vault/Cargo.toml": ANCHOR_PROGRAM_CARGO_NO_RELEASE,
                    "programs/vault/src/lib.rs": clean_program_rs,
                },
            )
            # Scan workspace root
            rep_root, ir_root = _audit_dir(root)
            self.assertNotIn("SOL-009", _rule_ids(rep_root))
            member_summary = [c for c in ir_root.cargo_summaries if c.file == "programs/vault/Cargo.toml"][0]
            self.assertTrue(member_summary.has_release_overflow_checks)
            self.assertTrue(member_summary.inherited_release_profile)

            # Scan member crate directory directly (must inherit ancestor root Cargo.toml!)
            rep_sub, ir_sub = _audit_dir(root / "programs/vault")
            self.assertNotIn("SOL-009", _rule_ids(rep_sub))
            self.assertTrue(ir_sub.cargo_summaries[0].has_release_overflow_checks)
            self.assertTrue(ir_sub.cargo_summaries[0].inherited_release_profile)

        # Case B: NEITHER root nor member sets overflow-checks = true -> SOL-009 MUST fire!
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": root_cargo_without_overflow,
                    "programs/vault/Cargo.toml": ANCHOR_PROGRAM_CARGO_NO_RELEASE,
                    "programs/vault/src/lib.rs": clean_program_rs,
                },
            )
            rep_root_vuln, _ = _audit_dir(root)
            self.assertIn("SOL-009", _rule_ids(rep_root_vuln))

            rep_sub_vuln, _ = _audit_dir(root / "programs/vault")
            self.assertIn("SOL-009", _rule_ids(rep_sub_vuln))

    def test_library_sdk_vs_entrypoint_program_crate_classification(self) -> None:
        ws_root_cargo = """\
[workspace]
members = ["sdk"]
"""
        sdk_lib_cargo = """\
[package]
name = "pinocchio_like_sdk"
version = "0.1.0"
edition = "2021"

[dependencies]
solana-program-error = "2.0.0"
"""
        sdk_lib_rs = """\
pub struct AccountView {
    pub lamports: u64,
}

impl AccountView {
    pub fn lamports(&self) -> u64 {
        self.lamports
    }
}
"""
        # Pure library / SDK workspace: no cdylib, no entrypoint! -> crate_kind == "library", NO SOL-009
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ws_root_cargo,
                    "sdk/Cargo.toml": sdk_lib_cargo,
                    "sdk/src/lib.rs": sdk_lib_rs,
                },
            )
            report, ir = _audit_dir(root)
            self.assertNotIn("SOL-009", _rule_ids(report))
            self.assertEqual(ir.file_crate_kinds.get("sdk/src/lib.rs"), "library")
            sdk_summary = [c for c in ir.cargo_summaries if c.file == "sdk/Cargo.toml"][0]
            self.assertEqual(sdk_summary.crate_kind, "library")
            self.assertFalse(sdk_summary.is_program_crate)
            self.assertFalse(sdk_summary.uses_solana_program)

        # Positive counterpart: native entrypoint program crate missing overflow-checks -> SOL-009 fires!
        native_entrypoint_rs = """\
use solana_program::{
    account_info::AccountInfo,
    entrypoint,
    entrypoint::ProgramResult,
    pubkey::Pubkey,
};

entrypoint!(process_instruction);

pub fn process_instruction(
    _program_id: &Pubkey,
    _accounts: &[AccountInfo],
    _data: &[u8],
) -> ProgramResult {
    Ok(())
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": NATIVE_PROGRAM_CARGO_NO_RELEASE,
                    "src/lib.rs": native_entrypoint_rs,
                },
            )
            report_prog, ir_prog = _audit_dir(root)
            self.assertIn("SOL-009", _rule_ids(report_prog))
            self.assertEqual(ir_prog.file_crate_kinds.get("src/lib.rs"), "program")

    # ------------------------------------------------------------------
    # 4. Parser resilience: multiline #[account(...)], /// CHECK:, raw strings
    # ------------------------------------------------------------------
    def test_multiline_anchor_attrs_check_comment_scoping_and_raw_strings(self) -> None:
        lib_rs = '''\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

pub const DOC_TEMPLATE: &str = r#"
    #[account(mut)]
    pub fn fake_inside_raw_string(a: u64, b: u64) -> u32 {
        let z = a + b;
        z as u32
    }
"#;
pub const BYTES_TEMPLATE: &[u8] = br##"let bad = x + y as u16;"##;

#[program]
pub mod parser_resilience {
    use super::*;

    pub fn update(ctx: Context<UpdateCtx>, transfer: u64) -> Result<()> {
        let next = ctx.accounts.vault.balance.checked_add(transfer).ok_or(ErrCode::Ov)?;
        ctx.accounts.vault.balance = next;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct UpdateCtx<'info> {
    #[account(
        mut,
        seeds = [
            b"vault",
            owner.key().as_ref()
        ],
        bump,
        has_one = owner
    )]
    pub vault: Account<'info, Vault>,

    pub owner: Signer<'info>,

    /// First line of multi-line documentation.
    /// CHECK: Verified off-chain by deterministic PDA address.
    /// Trailing doc line before multiline attribute.
    #[account(
        mut
    )]
    pub checked_external: UncheckedAccount<'info>,

    /// Regular doc comment WITHOUT check justification (must NOT inherit prior field's CHECK!).
    pub missing_check_external: UncheckedAccount<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}

#[error_code]
pub enum ErrCode {
    #[msg("ov")]
    Ov,
}
'''
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": lib_rs,
                },
            )
            report, ir = _audit_dir(root)
            # `#[program] pub mod` instruction parsed cleanly; raw string fake fn NOT parsed
            ix_names = [fn.name for fn in ir.instructions]
            self.assertEqual(ix_names, ["update"])
            fn_names = [fn.name for fn in ir.functions]
            self.assertNotIn("fake_inside_raw_string", fn_names)

            struct = ir.accounts_structs["UpdateCtx"]
            by_name = {f.name: f for f in struct.fields}
            # Multiline #[account(...)] parsed completely
            self.assertTrue(by_name["vault"].is_mut)
            self.assertTrue(by_name["vault"].has_seeds)
            self.assertTrue(by_name["vault"].has_bump)
            self.assertIn("owner", by_name["vault"].has_one)
            # /// CHECK: scoped strictly to checked_external, NOT bleeding to missing_check_external
            self.assertTrue(by_name["checked_external"].has_check_comment)
            self.assertFalse(by_name["missing_check_external"].has_check_comment)

            # SOL-002 fires ONLY for missing_check_external, NOT checked_external
            sol002 = _findings_for(report, "SOL-002")
            self.assertEqual(len(sol002), 1)
            self.assertIn("missing_check_external", sol002[0]["title"])
            # Raw strings did not trigger SOL-008 or SOL-010
            self.assertNotIn("SOL-008", _rule_ids(report))
            self.assertNotIn("SOL-010", _rule_ids(report))

    # ------------------------------------------------------------------
    # 5. SOL-042: Interior PDA separators & monotonic counters vs real collision
    # ------------------------------------------------------------------
    def test_sol042_interior_pda_separators_and_monotonic_counter_vs_real_collision(self) -> None:
        state_rs = """\
use anchor_lang::prelude::*;

pub const SEED_PREFIX: &[u8] = b"multisig";
pub const SEED_TRANSACTION: &[u8] = b"transaction";
pub const SEED_PROPOSAL: &[u8] = b"proposal";
pub const SEED_SPENDING_LIMIT: &[u8] = b"spending_limit";

#[account]
pub struct Multisig {
    pub authority: Pubkey,
    pub transaction_index: u64,
}

#[account]
pub struct ConfigTransaction {
    pub multisig: Pubkey,
}

#[account]
pub struct VaultTransaction {
    pub multisig: Pubkey,
}

#[account]
pub struct Proposal {
    pub multisig: Pubkey,
}

#[account]
pub struct SpendingLimit {
    pub multisig: Pubkey,
}
"""
        ix_config_tx = """\
use anchor_lang::prelude::*;
use crate::state::*;

#[derive(Accounts)]
pub struct CreateConfigTx<'info> {
    #[account(mut)]
    pub multisig: Account<'info, Multisig>,
    #[account(
        init,
        payer = creator,
        space = 64,
        seeds = [
            SEED_PREFIX,
            multisig.key().as_ref(),
            SEED_TRANSACTION,
            &multisig.transaction_index.checked_add(1).unwrap().to_le_bytes(),
        ],
        bump
    )]
    pub transaction: Account<'info, ConfigTransaction>,
    #[account(mut)]
    pub creator: Signer<'info>,
    pub system_program: Program<'info, System>,
}

pub fn create_config_tx(ctx: Context<CreateConfigTx>) -> Result<()> {
    ctx.accounts.multisig.transaction_index = ctx
        .accounts
        .multisig
        .transaction_index
        .checked_add(1)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    Ok(())
}
"""
        ix_vault_tx = """\
use anchor_lang::prelude::*;
use crate::state::*;

#[derive(Accounts)]
pub struct CreateVaultTx<'info> {
    #[account(mut)]
    pub multisig: Account<'info, Multisig>,
    #[account(
        init,
        payer = creator,
        space = 64,
        seeds = [
            SEED_PREFIX,
            multisig.key().as_ref(),
            SEED_TRANSACTION,
            &multisig.transaction_index.checked_add(1).unwrap().to_le_bytes(),
        ],
        bump
    )]
    pub transaction: Account<'info, VaultTransaction>,
    #[account(mut)]
    pub creator: Signer<'info>,
    pub system_program: Program<'info, System>,
}

pub fn create_vault_tx(ctx: Context<CreateVaultTx>) -> Result<()> {
    ctx.accounts.multisig.transaction_index = ctx
        .accounts
        .multisig
        .transaction_index
        .checked_add(1)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    Ok(())
}
"""
        ix_proposal = """\
use anchor_lang::prelude::*;
use crate::state::*;

#[derive(Accounts)]
pub struct CreateProposal<'info> {
    pub multisig: Account<'info, Multisig>,
    #[account(
        init,
        payer = creator,
        space = 64,
        seeds = [
            SEED_PREFIX,
            multisig.key().as_ref(),
            SEED_PROPOSAL,
            &multisig.transaction_index.to_le_bytes(),
        ],
        bump
    )]
    pub proposal: Account<'info, Proposal>,
    #[account(mut)]
    pub creator: Signer<'info>,
    pub system_program: Program<'info, System>,
}

pub fn create_proposal(_ctx: Context<CreateProposal>) -> Result<()> {
    Ok(())
}
"""
        ix_limit = """\
use anchor_lang::prelude::*;
use crate::state::*;

#[derive(Accounts)]
pub struct CreateSpendingLimit<'info> {
    pub multisig: Account<'info, Multisig>,
    #[account(
        init,
        payer = creator,
        space = 64,
        seeds = [
            SEED_PREFIX,
            multisig.key().as_ref(),
            SEED_SPENDING_LIMIT,
            creator.key().as_ref(),
        ],
        bump
    )]
    pub spending_limit: Account<'info, SpendingLimit>,
    #[account(mut)]
    pub creator: Signer<'info>,
    pub system_program: Program<'info, System>,
}

pub fn create_spending_limit(_ctx: Context<CreateSpendingLimit>) -> Result<()> {
    Ok(())
}
"""
        lib_rs = """\
use anchor_lang::prelude::*;
pub mod state;
pub mod ix_config_tx;
pub mod ix_vault_tx;
pub mod ix_proposal;
pub mod ix_limit;

declare_id!("11111111111111111111111111111111");

#[program]
pub mod multisig_safe {
    use super::*;
    pub fn config_tx(ctx: Context<ix_config_tx::CreateConfigTx>) -> Result<()> {
        ix_config_tx::create_config_tx(ctx)
    }
    pub fn vault_tx(ctx: Context<ix_vault_tx::CreateVaultTx>) -> Result<()> {
        ix_vault_tx::create_vault_tx(ctx)
    }
    pub fn proposal(ctx: Context<ix_proposal::CreateProposal>) -> Result<()> {
        ix_proposal::create_proposal(ctx)
    }
    pub fn limit(ctx: Context<ix_limit::CreateSpendingLimit>) -> Result<()> {
        ix_limit::create_spending_limit(ctx)
    }
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": lib_rs,
                    "src/state.rs": state_rs,
                    "src/ix_config_tx.rs": ix_config_tx,
                    "src/ix_vault_tx.rs": ix_vault_tx,
                    "src/ix_proposal.rs": ix_proposal,
                    "src/ix_limit.rs": ix_limit,
                },
            )
            rep_safe, _ = _audit_dir(root)
            self.assertNotIn("SOL-042", _rule_ids(rep_safe))

        # Vulnerable counterpart: two distinct account types with identical seeds across files
        vuln_a = """\
use anchor_lang::prelude::*;

#[account]
pub struct EscrowA {
    pub owner: Pubkey,
}

#[derive(Accounts)]
pub struct InitEscrowA<'info> {
    #[account(
        init,
        payer = user,
        space = 64,
        seeds = [b"shared_ns", user.key().as_ref()],
        bump
    )]
    pub escrow_a: Account<'info, EscrowA>,
    #[account(mut)]
    pub user: Signer<'info>,
    pub system_program: Program<'info, System>,
}

pub fn init_escrow_a(_ctx: Context<InitEscrowA>) -> Result<()> {
    Ok(())
}
"""
        vuln_b = """\
use anchor_lang::prelude::*;

#[account]
pub struct VaultB {
    pub owner: Pubkey,
}

#[derive(Accounts)]
pub struct InitVaultB<'info> {
    #[account(
        init,
        payer = user,
        space = 64,
        seeds = [b"shared_ns", user.key().as_ref()],
        bump
    )]
    pub vault_b: Account<'info, VaultB>,
    #[account(mut)]
    pub user: Signer<'info>,
    pub system_program: Program<'info, System>,
}

pub fn init_vault_b(_ctx: Context<InitVaultB>) -> Result<()> {
    Ok(())
}
"""
        vuln_lib = """\
use anchor_lang::prelude::*;
pub mod ix_a;
pub mod ix_b;
declare_id!("11111111111111111111111111111111");

#[program]
pub mod colliding_pda {
    use super::*;
    pub fn a(ctx: Context<ix_a::InitEscrowA>) -> Result<()> {
        ix_a::init_escrow_a(ctx)
    }
    pub fn b(ctx: Context<ix_b::InitVaultB>) -> Result<()> {
        ix_b::init_vault_b(ctx)
    }
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": vuln_lib,
                    "src/ix_a.rs": vuln_a,
                    "src/ix_b.rs": vuln_b,
                },
            )
            rep_vuln, _ = _audit_dir(root)
            self.assertIn("SOL-042", _rule_ids(rep_vuln))

    # ------------------------------------------------------------------
    # 6. SOL-003: #[access_control(ctx.accounts.validate())] vs missing binding
    # ------------------------------------------------------------------
    def test_sol003_access_control_impl_validate_vs_missing_authority_binding(self) -> None:
        cfg_mod_safe = """\
use anchor_lang::prelude::*;

#[account]
pub struct ProgramConfig {
    pub authority: Pubkey,
    pub fee_bps: u64,
}

#[derive(Accounts)]
pub struct UpdateProgramConfig<'info> {
    #[account(mut)]
    pub program_config: Account<'info, ProgramConfig>,
    pub authority: Signer<'info>,
}

impl UpdateProgramConfig<'_> {
    fn validate(&self) -> Result<()> {
        require_keys_eq!(self.program_config.authority, self.authority.key(), ErrCode::Unauthorized);
        Ok(())
    }

    #[access_control(ctx.accounts.validate())]
    pub fn set_fee(ctx: Context<Self>, fee_bps: u64) -> Result<()> {
        ctx.accounts.program_config.fee_bps = fee_bps;
        Ok(())
    }
}

#[error_code]
pub enum ErrCode {
    #[msg("unauthorized")]
    Unauthorized,
}
"""
        lib_dispatch = """\
use anchor_lang::prelude::*;
pub mod program_config;
use program_config::*;

declare_id!("11111111111111111111111111111111");

#[program]
pub mod cfg_safe {
    use super::*;
    pub fn set_fee(ctx: Context<UpdateProgramConfig>, fee_bps: u64) -> Result<()> {
        UpdateProgramConfig::set_fee(ctx, fee_bps)
    }
}
"""
        # Positive vuln: validate() exists on impl, but set_fee forgets #[access_control] AND never calls validate()!
        cfg_mod_vuln = cfg_mod_safe.replace("    #[access_control(ctx.accounts.validate())]\n", "")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": lib_dispatch,
                    "src/program_config.rs": cfg_mod_safe,
                },
            )
            rep_safe, _ = _audit_dir(root)
            self.assertNotIn("SOL-003", _rule_ids(rep_safe))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": lib_dispatch,
                    "src/program_config.rs": cfg_mod_vuln,
                },
            )
            rep_vuln, _ = _audit_dir(root)
            self.assertIn("SOL-003", _rule_ids(rep_vuln))

    # ------------------------------------------------------------------
    # 7. SOL-008: Safe Rust idioms vs unchecked financial arithmetic
    # ------------------------------------------------------------------
    def test_sol008_safe_idioms_vs_unchecked_financial_math(self) -> None:
        safe_rs = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

pub const LAMPORTS_PER_SOL: u64 = 1_000_000_000;

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}

impl Vault {
    pub fn space(extra: usize) -> usize {
        8 + 32 + 8 + extra
    }
}

#[program]
pub mod math_safe {
    use super::*;

    pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        let half = amount / 2;
        let sols = amount / LAMPORTS_PER_SOL;
        msg!("step {}", sols + 1);
        if vault.balance < half {
            return Err(ErrCode::Insufficient.into());
        }
        vault.balance = vault.balance - half;
        Ok(())
    }

    pub fn write_ptr(ptr: *mut u64, val: u64) {
        unsafe {
            let slot: &mut u64 = &mut *ptr;
            *slot = val;
        }
    }
}

#[derive(Accounts)]
pub struct Withdraw<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[error_code]
pub enum ErrCode {
    #[msg("insufficient")]
    Insufficient,
}
"""
        vuln_rs = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}

#[program]
pub mod math_vuln {
    use super::*;

    pub fn deposit(ctx: Context<Deposit>, amount: u64) -> Result<()> {
        ctx.accounts.vault.balance = ctx.accounts.vault.balance + amount;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Deposit<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": ANCHOR_PROGRAM_CARGO_NO_RELEASE, "src/lib.rs": safe_rs})
            rep_safe, _ = _audit_dir(root)
            self.assertNotIn("SOL-008", _rule_ids(rep_safe))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": ANCHOR_PROGRAM_CARGO_NO_RELEASE, "src/lib.rs": vuln_rs})
            rep_vuln, _ = _audit_dir(root)
            self.assertIn("SOL-008", _rule_ids(rep_vuln))

    # ------------------------------------------------------------------
    # 8. SOL-010: Lossless casts vs narrowing & unguarded signed casts
    # ------------------------------------------------------------------
    def test_sol010_lossless_casts_vs_narrowing_and_unguarded_signed(self) -> None:
        safe_rs = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[repr(u8)]
#[derive(Clone, Copy)]
pub enum Mode {
    Standard = 0,
    Turbo = 1,
}

pub struct Header {
    pub tag: u64,
}

#[program]
pub mod casts_safe {
    use super::*;

    pub fn compute(ctx: Context<Compute>, amount: u64, delta: i64, bytes: [u8; 4]) -> Result<()> {
        let _mode_u64 = Mode::Turbo as u64;
        let _hdr_sz = core::mem::size_of::<Header>() as usize;
        let _len_u64 = bytes.len() as u64;
        let _decoded = u32::from_le_bytes(bytes) as usize;
        let _wide = amount as u128;
        if delta < 0 {
            return Err(ErrCode::Neg.into());
        }
        let non_neg = delta as u64;
        ctx.accounts.vault.balance = ctx.accounts.vault.balance.checked_add(non_neg).ok_or(ErrCode::Ov)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Compute<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}

#[error_code]
pub enum ErrCode {
    #[msg("neg")]
    Neg,
    #[msg("ov")]
    Ov,
}
"""
        vuln_narrow_rs = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[program]
pub mod casts_vuln {
    use super::*;

    pub fn narrow_cast(ctx: Context<Compute>, amount: u64) -> Result<()> {
        let trunc = amount as u32;
        ctx.accounts.vault.small = trunc;
        Ok(())
    }

    pub fn unguarded_signed_cast(ctx: Context<Compute>, delta: i64) -> Result<()> {
        let wrapped = delta as u64;
        ctx.accounts.vault.balance = ctx.accounts.vault.balance.checked_add(wrapped).ok_or(ErrCode::Ov)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Compute<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
    pub small: u32,
}

#[error_code]
pub enum ErrCode {
    #[msg("ov")]
    Ov,
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE, "src/lib.rs": safe_rs})
            rep_safe, _ = _audit_dir(root)
            self.assertNotIn("SOL-010", _rule_ids(rep_safe))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE, "src/lib.rs": vuln_narrow_rs})
            rep_vuln, _ = _audit_dir(root)
            sol010 = _findings_for(rep_vuln, "SOL-010")
            self.assertGreaterEqual(len(sol010), 2)

    # ------------------------------------------------------------------
    # 9. SOL-011, SOL-012, SOL-014, SOL-015, SOL-024 paired safe vs vuln
    # ------------------------------------------------------------------
    def test_sol011_sol012_sol014_sol015_sol024_safe_vs_vuln_pairs(self) -> None:
        safe_bundle = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[account]
pub struct ProgramConfig {
    pub authority: Pubkey,
    pub limit: u64,
}

#[derive(Accounts)]
pub struct ProgramConfigInit<'info> {
    #[account(init, payer = payer, space = 64)]
    pub program_config: Account<'info, ProgramConfig>,
    #[account(mut)]
    pub payer: Signer<'info>,
    pub system_program: Program<'info, System>,
}

impl ProgramConfigInit<'_> {
    pub fn program_config_init(ctx: Context<Self>, authority: Pubkey) -> Result<()> {
        ctx.accounts.program_config.authority = authority;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct CloseLimit<'info> {
    #[account(mut, has_one = authority, close = rent_collector)]
    pub program_config: Account<'info, ProgramConfig>,
    pub authority: Signer<'info>,
    /// CHECK: Lamport refund destination for closed account.
    #[account(mut)]
    pub rent_collector: AccountInfo<'info>,
}

#[derive(Accounts)]
pub struct Deprecated {}

#[program]
pub mod safe_bundle {
    use super::*;

    pub fn program_config_init(ctx: Context<ProgramConfigInit>, authority: Pubkey) -> Result<()> {
        ProgramConfigInit::program_config_init(ctx, authority)
    }

    pub fn forward_vote(ctx: Context<CloseLimit>) -> Result<()> {
        let inner = Context::new(ctx.program_id, ctx.accounts, ctx.remaining_accounts, ctx.bumps);
        let _ = inner;
        Ok(())
    }

    pub fn shrink_close(ctx: Context<CloseLimit>) -> Result<()> {
        let info = ctx.accounts.program_config.to_account_info();
        info.realloc(0, false)?;
        Ok(())
    }

    pub fn legacy_create(_ctx: Context<Deprecated>) -> Result<()> {
        Err(ErrCode::LegacyCreateDeprecated.into())
    }
}

#[error_code]
pub enum ErrCode {
    #[msg("deprecated")]
    LegacyCreateDeprecated,
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE, "src/lib.rs": safe_bundle})
            rep_safe, _ = _audit_dir(root)
            rules = _rule_ids(rep_safe)
            for rule in ("SOL-011", "SOL-012", "SOL-014", "SOL-015", "SOL-024"):
                self.assertNotIn(rule, rules, f"Unexpected FP {rule}: {rep_safe['findings']}")

        # Positive vulnerable counterparts for all 5 rules
        vuln_bundle = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

#[account]
pub struct ProgramConfig {
    pub authority: Pubkey,
    pub limit: u64,
}

#[derive(Accounts)]
pub struct UpdateConfig<'info> {
    #[account(mut, has_one = authority)]
    pub program_config: Account<'info, ProgramConfig>,
    pub authority: Signer<'info>,
    /// CHECK: Unvalidated rent sysvar account
    pub rent: AccountInfo<'info>,
}

#[program]
pub mod vuln_bundle {
    use super::*;

    pub fn bad_remaining(ctx: Context<UpdateConfig>) -> Result<()> {
        for acc in ctx.remaining_accounts.iter() {
            let _ = acc.key();
        }
        Ok(())
    }

    pub fn deadlocked_ix(_ctx: Context<UpdateConfig>) -> Result<()> {
        return Err(ErrCode::AlwaysFails.into());
    }

    pub fn unsafe_grow(ctx: Context<UpdateConfig>, new_len: usize) -> Result<()> {
        let info = ctx.accounts.program_config.to_account_info();
        info.realloc(new_len, false)?;
        Ok(())
    }

    pub fn set_authority(ctx: Context<UpdateConfig>, new_authority: Pubkey) -> Result<()> {
        ctx.accounts.program_config.authority = new_authority;
        Ok(())
    }
}

#[error_code]
pub enum ErrCode {
    #[msg("always fails")]
    AlwaysFails,
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE, "src/lib.rs": vuln_bundle})
            rep_vuln, _ = _audit_dir(root)
            rules = _rule_ids(rep_vuln)
            for rule in ("SOL-011", "SOL-012", "SOL-014", "SOL-015", "SOL-024"):
                self.assertIn(rule, rules, f"Recall loss on {rule}; got {rules}")

    # ------------------------------------------------------------------
    # 10. SOL-032: SDK method call vs deprecated free function
    # ------------------------------------------------------------------
    def test_sol032_sdk_method_call_vs_deprecated_free_function(self) -> None:
        sdk_safe_rs = """\
pub struct Instructions<'a> {
    data: &'a [u8],
}

impl<'a> Instructions<'a> {
    pub fn load_current_index(&self) -> u16 {
        u16::from_le_bytes([self.data[0], self.data[1]])
    }

    pub fn get_instruction_relative(&self, index: i64) -> Option<u16> {
        let current = self.load_current_index();
        let target = i64::from(current).checked_add(index)?;
        u16::try_from(target).ok()
    }
}
"""
        vuln_wormhole_rs = """\
use anchor_lang::prelude::*;
use solana_program::sysvar::instructions::load_instruction_at;

declare_id!("11111111111111111111111111111111");

#[program]
pub mod wormhole_vuln {
    use super::*;

    pub fn verify_sig(ctx: Context<VerifySig>) -> Result<()> {
        let _ix = load_instruction_at(0, &ctx.accounts.ix_sysvar)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct VerifySig<'info> {
    /// CHECK: instructions sysvar
    pub ix_sysvar: AccountInfo<'info>,
}
"""
        sdk_cargo = """\
[package]
name = "sysvar_sdk"
version = "0.1.0"
edition = "2021"
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": sdk_cargo, "src/lib.rs": sdk_safe_rs})
            rep_safe, _ = _audit_dir(root)
            self.assertNotIn("SOL-032", _rule_ids(rep_safe))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(root, {"Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE, "src/lib.rs": vuln_wormhole_rs})
            rep_vuln, _ = _audit_dir(root)
            self.assertIn("SOL-032", _rule_ids(rep_vuln))

    # ------------------------------------------------------------------
    # 11. Native Solana SOL-026..SOL-029 cross-file helpers + framework detection
    # ------------------------------------------------------------------
    def test_native_solana_crossfile_helpers_vs_missing_checks_and_anchor_framework(self) -> None:
        state_rs = """\
use borsh::{BorshDeserialize, BorshSerialize};
use solana_program::{
    account_info::AccountInfo,
    entrypoint::ProgramResult,
    program_error::ProgramError,
    pubkey::Pubkey,
};

#[derive(BorshSerialize, BorshDeserialize)]
pub struct StakePool {
    pub account_type: u8,
    pub manager: Pubkey,
    pub pool_mint: Pubkey,
    pub total_lamports: u64,
}

impl StakePool {
    pub fn is_valid(&self) -> bool {
        self.account_type == 1
    }

    pub fn check_manager(&self, manager_info: &AccountInfo) -> ProgramResult {
        if *manager_info.key != self.manager {
            return Err(ProgramError::InvalidAccountData);
        }
        if !manager_info.is_signer {
            return Err(ProgramError::MissingRequiredSignature);
        }
        Ok(())
    }

    pub fn check_mint(&self, pool_mint_info: &AccountInfo) -> ProgramResult {
        if *pool_mint_info.key != self.pool_mint {
            return Err(ProgramError::InvalidAccountData);
        }
        Ok(())
    }
}
"""
        processor_rs = """\
use borsh::{BorshDeserialize, BorshSerialize};
use solana_program::{
    account_info::{next_account_info, AccountInfo},
    borsh0_10::try_from_slice_unchecked,
    entrypoint::ProgramResult,
    program_error::ProgramError,
    pubkey::Pubkey,
};
use crate::state::StakePool;

pub fn check_authority_program_address(
    program_id: &Pubkey,
    pool: &Pubkey,
    authority_info: &AccountInfo,
) -> ProgramResult {
    let (expected, _) = Pubkey::find_program_address(&[pool.as_ref(), b"authority"], program_id);
    if *authority_info.key != expected {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(())
}

pub fn process_update_pool(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    if instruction_data.len() < 8 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let account_info_iter = &mut accounts.iter();
    let pool_info = next_account_info(account_info_iter)?;
    let manager_info = next_account_info(account_info_iter)?;
    let withdraw_authority_info = next_account_info(account_info_iter)?;
    let pool_mint_info = next_account_info(account_info_iter)?;

    if pool_info.owner != program_id {
        return Err(ProgramError::IncorrectProgramId);
    }
    let mut stake_pool = try_from_slice_unchecked::<StakePool>(&pool_info.data.borrow())?;
    if !stake_pool.is_valid() {
        return Err(ProgramError::UninitializedAccount);
    }
    stake_pool.check_manager(manager_info)?;
    check_authority_program_address(program_id, pool_info.key, withdraw_authority_info)?;
    stake_pool.check_mint(pool_mint_info)?;
    let _mint = StateWithExtensions::<Mint>::unpack(&pool_mint_info.data.borrow())?;

    let delta = u64::from_le_bytes(instruction_data[0..8].try_into().unwrap());
    stake_pool.total_lamports = stake_pool
        .total_lamports
        .checked_add(delta)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    stake_pool.serialize(&mut *pool_info.try_borrow_mut_data()?)?;
    Ok(())
}
"""
        lib_rs = """\
use solana_program::{
    account_info::AccountInfo,
    entrypoint,
    entrypoint::ProgramResult,
    pubkey::Pubkey,
};
pub mod state;
pub mod processor;

entrypoint!(process_instruction);

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    processor::process_update_pool(program_id, accounts, instruction_data)
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": NATIVE_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": lib_rs,
                    "src/state.rs": state_rs,
                    "src/processor.rs": processor_rs,
                },
            )
            rep_safe, ir_safe = _audit_dir(root)
            _, native_meta = analyze_native_solana(ir_safe)
            self.assertEqual(native_meta["framework"], "native_solana")
            rules = _rule_ids(rep_safe)
            for rule in ("SOL-026", "SOL-027", "SOL-028", "SOL-029"):
                self.assertNotIn(rule, rules, f"Unexpected FP {rule}: {rep_safe['findings']}")

        # Positive vulnerable native program missing signer, owner, writable, and discriminator checks
        vuln_native_rs = """\
use borsh::{BorshDeserialize, BorshSerialize};
use solana_program::{
    account_info::{next_account_info, AccountInfo},
    entrypoint,
    entrypoint::ProgramResult,
    pubkey::Pubkey,
};

entrypoint!(process_instruction);

#[derive(BorshSerialize, BorshDeserialize)]
pub struct VaultState {
    pub authority: Pubkey,
    pub balance: u64,
}

pub fn process_instruction(
    _program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    if instruction_data.len() < 8 {
        return Ok(());
    }
    let iter = &mut accounts.iter();
    let vault_info = next_account_info(iter)?;
    let authority_info = next_account_info(iter)?;

    let mut state = VaultState::try_from_slice(&vault_info.data.borrow())?;
    if state.authority == *authority_info.key {
        let amt = u64::from_le_bytes(instruction_data[0..8].try_into().unwrap());
        state.balance = state.balance.checked_add(amt).unwrap();
        let data = unsafe { vault_info.borrow_mut_data_unchecked() };
        state.serialize(&mut &mut data[..])?;
    }
    Ok(())
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write_tree(
                root,
                {
                    "Cargo.toml": NATIVE_PROGRAM_CARGO_SAFE,
                    "src/lib.rs": vuln_native_rs,
                },
            )
            rep_vuln, _ = _audit_dir(root)
            rules = _rule_ids(rep_vuln)
            for rule in ("SOL-026", "SOL-027", "SOL-028", "SOL-029"):
                self.assertIn(rule, rules, f"Recall loss on {rule}; got {rules}")

        # Pure Anchor crate with an internal &[AccountInfo] helper must stay classified as "anchor"
        anchor_with_helper_rs = """\
use anchor_lang::prelude::*;
declare_id!("11111111111111111111111111111111");

fn helper_scan(accounts: &[AccountInfo]) -> usize {
    accounts.len()
}

#[program]
pub mod anchor_only {
    use super::*;
    pub fn noop(ctx: Context<Noop>) -> Result<()> {
        let _ = helper_scan(ctx.remaining_accounts);
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Noop<'info> {
    pub authority: Signer<'info>,
}
"""
        ir_anchor = parse_program_ir(
            {"src/lib.rs": anchor_with_helper_rs},
            cargo_manifests={"Cargo.toml": ANCHOR_PROGRAM_CARGO_SAFE},
        )
        _, anchor_meta = analyze_native_solana(ir_anchor)
        self.assertEqual(anchor_meta["framework"], "anchor")

    # ------------------------------------------------------------------
    # 12. Full 72/72 Benchmark Gate (100% Precision, 100% Recall, 0% FPR)
    # ------------------------------------------------------------------
    def test_benchmark_suite_60_of_60_perfect_precision_recall_zero_fpr(self) -> None:
        result = run_benchmark_suite(ROOT, verify_lean=False)
        summary = result["summary"]
        self.assertEqual(summary["total_cases"], 72)
        self.assertEqual(summary["tp"], 35)
        self.assertEqual(summary["fn"], 0)
        self.assertEqual(summary["fp"], 0)
        self.assertEqual(summary["tn"], 37)
        self.assertEqual(summary["precision"], 1.0)
        self.assertEqual(summary["recall"], 1.0)
        self.assertEqual(summary["f1"], 1.0)
        self.assertEqual(summary["false_positive_rate"], 0.0)
        for suite in BENCH_SUITES:
            suite_metrics = result["by_suite"][suite]
            self.assertEqual(suite_metrics["fn"], 0, f"FN regression in suite {suite}")
            self.assertEqual(suite_metrics["fp"], 0, f"FP regression in suite {suite}")


if __name__ == "__main__":
    unittest.main()
