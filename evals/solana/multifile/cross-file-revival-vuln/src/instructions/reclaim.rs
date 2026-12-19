use anchor_lang::prelude::*;

use crate::state::{ClaimError, ClaimVault};

pub fn handler(ctx: Context<ReclaimVault>, reward: u64) -> Result<()> {
    require!(reward > 0, ClaimError::ZeroAmount);
    let vault = &mut ctx.accounts.vault;
    vault.balance = vault
        .balance
        .checked_add(reward)
        .ok_or(ClaimError::MathOverflow)?;
    Ok(())
}

#[derive(Accounts)]
pub struct ReclaimVault<'info> {
    #[account(mut, has_one = authority)]
    pub vault: Account<'info, ClaimVault>,
    pub authority: Signer<'info>,
}
