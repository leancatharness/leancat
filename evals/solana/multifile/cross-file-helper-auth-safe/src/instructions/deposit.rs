use anchor_lang::prelude::*;

use crate::state::{TreasuryError, TreasuryVault};
use crate::utils::access::assert_vault_authority;

pub fn handler(ctx: Context<Deposit>, amount: u64) -> Result<()> {
    assert_vault_authority(
        &ctx.accounts.vault,
        &ctx.accounts.authority.to_account_info(),
        ctx.program_id,
    )?;
    require!(amount > 0, TreasuryError::ZeroAmount);
    let vault = &mut ctx.accounts.vault;
    vault.balance = vault
        .balance
        .checked_add(amount)
        .ok_or(TreasuryError::MathOverflow)?;
    Ok(())
}

#[derive(Accounts)]
pub struct Deposit<'info> {
    #[account(mut)]
    pub vault: Account<'info, TreasuryVault>,
    pub authority: Signer<'info>,
}
