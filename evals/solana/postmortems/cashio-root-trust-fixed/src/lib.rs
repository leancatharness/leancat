use anchor_lang::prelude::*;
use anchor_spl::token::{self, Mint, MintTo, Token, TokenAccount};

#[program]
pub mod cash_minter {
    use super::*;

    pub fn print_cash(ctx: Context<PrintCash>, amount: u64) -> Result<()> {
        require!(amount > 0, CashError::ZeroAmount);
        require_keys_eq!(
            ctx.accounts.collateral.mint,
            ctx.accounts.bank.collateral_mint,
            CashError::InvalidCollateralMint
        );
        require_keys_eq!(
            ctx.accounts.saber_swap.pool_mint,
            ctx.accounts.bank.collateral_mint,
            CashError::InvalidSwapPool
        );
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
        has_one = collateral_mint,
        has_one = saber_swap,
        seeds = [b"bank", crate_mint.key().as_ref()],
        bump
    )]
    pub bank: Account<'info, Bank>,
    #[account(constraint = saber_swap.pool_mint == bank.collateral_mint)]
    pub saber_swap: Account<'info, SaberSwap>,
    #[account(
        token::mint = collateral_mint,
        token::authority = bank,
        constraint = collateral.key() != user_cash.key()
    )]
    pub collateral: Account<'info, TokenAccount>,
    pub collateral_mint: Account<'info, Mint>,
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
    InvalidCollateralMint,
    InvalidSwapPool,
    InsufficientCollateral,
    MathOverflow,
}
