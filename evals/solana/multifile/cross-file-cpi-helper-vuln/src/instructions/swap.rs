use anchor_lang::prelude::*;

use crate::state::{SwapError, SwapVault};
use crate::utils::cpi::execute_transfer;

pub fn handler(ctx: Context<Swap>, amount: u64, min_amount_out: u64) -> Result<()> {
    require!(amount > 0, SwapError::ZeroAmount);
    require!(amount >= min_amount_out, SwapError::SlippageExceeded);
    let swap_vault = &mut ctx.accounts.swap_vault;
    swap_vault.total_swapped = swap_vault
        .total_swapped
        .checked_add(amount)
        .ok_or(SwapError::MathOverflow)?;
    execute_transfer(
        &ctx.accounts.token_program,
        &ctx.accounts.source.to_account_info(),
        &ctx.accounts.destination.to_account_info(),
        &ctx.accounts.authority.to_account_info(),
        amount,
    )?;
    Ok(())
}

#[derive(Accounts)]
pub struct Swap<'info> {
    #[account(mut, has_one = authority)]
    pub swap_vault: Account<'info, SwapVault>,
    pub authority: Signer<'info>,
    pub source: SystemAccount<'info>,
    pub destination: SystemAccount<'info>,
    /// CHECK: Forwarded directly to CPI helper without verifying program ID
    pub token_program: AccountInfo<'info>,
}
