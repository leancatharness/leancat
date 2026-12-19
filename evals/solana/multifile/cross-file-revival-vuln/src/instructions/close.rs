use anchor_lang::prelude::*;

use crate::state::{ClaimError, ClaimVault};

pub fn handler(ctx: Context<CloseVault>) -> Result<()> {
    let vault_info = ctx.accounts.vault.to_account_info();
    let recipient_info = ctx.accounts.recipient.to_account_info();
    let lamports = vault_info.lamports();
    **vault_info.try_borrow_mut_lamports()? = 0;
    **recipient_info.try_borrow_mut_lamports()? = recipient_info
        .lamports()
        .checked_add(lamports)
        .ok_or(ClaimError::MathOverflow)?;
    Ok(())
}

#[derive(Accounts)]
pub struct CloseVault<'info> {
    #[account(mut, has_one = authority)]
    pub vault: Account<'info, ClaimVault>,
    #[account(mut)]
    pub recipient: SystemAccount<'info>,
    pub authority: Signer<'info>,
}
