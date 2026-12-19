use anchor_lang::prelude::*;

use crate::state::{ClaimError, ClaimVault};

pub fn handler(ctx: Context<CloseVault>) -> Result<()> {
    let vault = &mut ctx.accounts.vault;
    require!(!vault.is_closed, ClaimError::AlreadyClosed);
    vault.balance = 0;
    vault.is_closed = true;
    Ok(())
}

#[derive(Accounts)]
pub struct CloseVault<'info> {
    #[account(mut, has_one = authority, close = recipient)]
    pub vault: Account<'info, ClaimVault>,
    #[account(mut)]
    pub recipient: SystemAccount<'info>,
    pub authority: Signer<'info>,
}
