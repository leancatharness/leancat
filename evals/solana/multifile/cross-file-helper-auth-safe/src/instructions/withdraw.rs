use anchor_lang::prelude::*;

use crate::state::{TreasuryError, TreasuryVault};
use crate::utils::access::assert_vault_authority;

pub fn handler(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
    assert_vault_authority(
        &ctx.accounts.vault,
        &ctx.accounts.authority,
        ctx.program_id,
    )?;
    require!(amount > 0, TreasuryError::ZeroAmount);
    let vault = &mut ctx.accounts.vault;
    vault.balance = vault
        .balance
        .checked_sub(amount)
        .ok_or(TreasuryError::InsufficientFunds)?;
    Ok(())
}

#[derive(Accounts)]
pub struct Withdraw<'info> {
    #[account(mut)]
    pub vault: Account<'info, TreasuryVault>,
    /// CHECK: Signer, owner, and authority checks enforced in utils::access::assert_vault_authority
    pub authority: AccountInfo<'info>,
}
