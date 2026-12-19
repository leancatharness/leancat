use anchor_lang::prelude::*;

#[program]
pub mod oracle_swap {
    use super::*;

    pub fn swap(ctx: Context<Swap>, amount_in: u64) -> Result<()> {
        let price_data = ctx.accounts.price_feed.get_price_unchecked();
        let unit_price = u128::from(price_data.price.unsigned_abs());
        let out_u128 = u128::from(amount_in)
            .checked_mul(unit_price)
            .ok_or(SwapError::MathOverflow)?
            .checked_div(1_000_000)
            .ok_or(SwapError::MathOverflow)?;
        let amount_out = u64::try_from(out_u128).map_err(|_| SwapError::MathOverflow)?;

        let pool = &mut ctx.accounts.pool;
        pool.reserve_in = pool
            .reserve_in
            .checked_add(amount_in)
            .ok_or(SwapError::MathOverflow)?;
        pool.reserve_out = pool
            .reserve_out
            .checked_sub(amount_out)
            .ok_or(SwapError::InsufficientLiquidity)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Swap<'info> {
    #[account(mut)]
    pub pool: Account<'info, SwapPool>,
    pub price_feed: Account<'info, PriceUpdateV2>,
    pub user: Signer<'info>,
}

#[account]
pub struct SwapPool {
    pub reserve_in: u64,
    pub reserve_out: u64,
}

#[account]
pub struct PriceUpdateV2 {
    pub price: i64,
    pub conf: u64,
    pub publish_time: i64,
}

#[error_code]
pub enum SwapError {
    MathOverflow,
    InsufficientLiquidity,
}
