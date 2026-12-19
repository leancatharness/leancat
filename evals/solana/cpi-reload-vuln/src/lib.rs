use anchor_lang::prelude::*;
use anchor_spl::token::{self, Mint, Token, TokenAccount, Transfer};

#[program]
pub mod vault_cpi {
    use super::*;

    pub fn sweep_deposit(ctx: Context<SweepDeposit>, amount: u64) -> Result<()> {
        let cpi_ctx = CpiContext::new(
            ctx.accounts.token_program.to_account_info(),
            Transfer {
                from: ctx.accounts.user_ata.to_account_info(),
                to: ctx.accounts.vault.to_account_info(),
                authority: ctx.accounts.authority.to_account_info(),
            },
        );
        token::transfer(cpi_ctx, amount)?;

        // Stale read: vault.amount still holds the pre-CPI deserialized balance.
        let updated_balance = ctx.accounts.vault.amount;
        ctx.accounts.state.recorded_balance = updated_balance;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct SweepDeposit<'info> {
    #[account(mut, has_one = authority)]
    pub state: Account<'info, VaultState>,
    #[account(
        mut,
        token::mint = mint,
        token::authority = authority,
        constraint = user_ata.key() != vault.key()
    )]
    pub user_ata: Account<'info, TokenAccount>,
    #[account(
        mut,
        token::mint = mint,
        token::authority = state
    )]
    pub vault: Account<'info, TokenAccount>,
    pub mint: Account<'info, Mint>,
    pub authority: Signer<'info>,
    pub token_program: Program<'info, Token>,
}

#[account]
pub struct VaultState {
    pub authority: Pubkey,
    pub recorded_balance: u64,
}
