use anchor_lang::prelude::*;
use anchor_spl::token::{Mint, TokenAccount};

#[program]
pub mod nirvana_curve {
    use super::*;

    pub fn borrow_against_collateral(
        ctx: Context<BorrowAgainstCollateral>,
        collateral_amount: u64,
    ) -> Result<()> {
        require!(collateral_amount > 0, CurveError::ZeroAmount);
        let reserve_a = ctx.accounts.vault_a.amount;
        let reserve_b = ctx.accounts.vault_b.amount;
        require!(reserve_a > 0 && reserve_b > 0, CurveError::EmptyReserves);

        // Vulnerable: derives collateral valuation directly from manipulable spot vault balances.
        let spot_price = u128::from(reserve_b)
            .checked_mul(1_000_000)
            .ok_or(CurveError::MathOverflow)?
            .checked_div(u128::from(reserve_a))
            .ok_or(CurveError::MathOverflow)?;
        let borrow_limit_u128 = u128::from(collateral_amount)
            .checked_mul(spot_price)
            .ok_or(CurveError::MathOverflow)?
            .checked_div(1_000_000)
            .ok_or(CurveError::MathOverflow)?;
        let borrow_limit =
            u64::try_from(borrow_limit_u128).map_err(|_| CurveError::MathOverflow)?;

        ctx.accounts.position.borrowed = ctx
            .accounts
            .position
            .borrowed
            .checked_add(borrow_limit)
            .ok_or(CurveError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct BorrowAgainstCollateral<'info> {
    pub pool: Account<'info, CurvePool>,
    #[account(
        token::mint = mint_a,
        token::authority = pool,
        constraint = vault_a.key() != vault_b.key()
    )]
    pub vault_a: Account<'info, TokenAccount>,
    #[account(
        token::mint = mint_b,
        token::authority = pool
    )]
    pub vault_b: Account<'info, TokenAccount>,
    pub mint_a: Account<'info, Mint>,
    pub mint_b: Account<'info, Mint>,
    #[account(mut, has_one = owner, has_one = pool)]
    pub position: Account<'info, BorrowPosition>,
    pub owner: Signer<'info>,
}

#[account]
pub struct CurvePool {
    pub authority: Pubkey,
    pub total_liquidity: u64,
}

#[account]
pub struct BorrowPosition {
    pub owner: Pubkey,
    pub pool: Pubkey,
    pub borrowed: u64,
}

#[error_code]
pub enum CurveError {
    ZeroAmount,
    EmptyReserves,
    MathOverflow,
}
