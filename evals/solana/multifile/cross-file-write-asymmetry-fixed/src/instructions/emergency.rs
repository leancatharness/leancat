use anchor_lang::prelude::*;

use crate::state::{Vault, VaultError};

pub fn handler(ctx: Context<EmergencyWithdraw>, amount: u64) -> Result<()> {
    let vault = &mut ctx.accounts.vault;
    require!(!vault.paused, VaultError::ProtocolPaused);
    require!(amount > 0, VaultError::ZeroAmount);
    vault.balance = vault
        .balance
        .checked_sub(amount)
        .ok_or(VaultError::InsufficientFunds)?;
    Ok(())
}

#[derive(Accounts)]
pub struct EmergencyWithdraw<'info> {
    #[account(mut, has_one = authority)]
    pub vault: Account<'info, Vault>,
    pub authority: Signer<'info>,
}
