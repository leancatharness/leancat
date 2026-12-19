use anchor_lang::prelude::*;
use anchor_spl::token::{self, Mint, MintTo, Token, TokenAccount};

#[program]
pub mod cash_minter {
    use super::*;

    pub fn print_cash(ctx: Context<PrintCash>, amount: u64) -> Result<()> {
        require!(amount > 0, CashError::ZeroAmount);
        require!(
            ctx.accounts.collateral.amount >= amount,
            CashError::InsufficientCollateral
        );

        let bank_bump = ctx.bumps.bank;
        let mint_key = ctx.accounts.crate_mint.key();
        let signer_seeds: &[&[&[u8]]] = &[&[b"bank", mint_key.as_ref(), &[bank_bump]]];

        let cpi_ctx = CpiContext::new_with_signer(
            ctx.accounts.token_program.to_account_info(),
            MintTo {
                mint: ctx.accounts.crate_mint.to_account_info(),
                to: ctx.accounts.user_cash.to_account_info(),
                authority: ctx.accounts.bank.to_account_info(),
            },
            signer_seeds,
        );
        token::mint_to(cpi_ctx, amount)?;

        ctx.accounts.bank.total_minted = ctx
            .accounts
            .bank
            .total_minted
            .checked_add(amount)
            .ok_or(CashError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct PrintCash<'info> {
    #[account(
        mut,
        has_one = authority,
        has_one = crate_mint,
        seeds = [b"bank", crate_mint.key().as_ref()],
        bump
    )]
    pub bank: Account<'info, Bank>,
    // Vulnerable: nested swap/collateral chain is not bound to bank's trusted collateral root.
    pub saber_swap: Account<'info, SaberSwap>,
    pub collateral: Account<'info, TokenAccount>,
    #[account(mut)]
    pub crate_mint: Account<'info, Mint>,
    #[account(
        mut,
        token::mint = crate_mint,
        token::authority = authority
    )]
    pub user_cash: Account<'info, TokenAccount>,
    pub authority: Signer<'info>,
    pub token_program: Program<'info, Token>,
}

#[account]
pub struct Bank {
    pub authority: Pubkey,
    pub crate_mint: Pubkey,
    pub collateral_mint: Pubkey,
    pub saber_swap: Pubkey,
    pub total_minted: u64,
}

#[account]
pub struct SaberSwap {
    pub pool_mint: Pubkey,
    pub reserve_a: Pubkey,
    pub reserve_b: Pubkey,
}

#[error_code]
pub enum CashError {
    ZeroAmount,
    InsufficientCollateral,
    MathOverflow,
}
