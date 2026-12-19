use anchor_lang::prelude::*;

use crate::state::{ClaimError, ClaimVault};

pub fn handler(ctx: Context<ReclaimVault>, reward: u64) -> Result<()> {
    require!(reward > 0, ClaimError::ZeroAmount);
    let vault_info = ctx.accounts.vault.to_account_info();
    require!(vault_info.lamports() > 0, ClaimError::AlreadyClosed);
    let data = vault_info.try_borrow_data()?;
    require!(&data[..8] != &[255u8; 8], ClaimError::AlreadyClosed);
    drop(data);

    let vault = &mut ctx.accounts.vault;
    require!(!vault.is_closed, ClaimError::AlreadyClosed);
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
