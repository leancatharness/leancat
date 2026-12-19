use anchor_lang::prelude::*;

const MAX_ORACLE_AGE_SECS: i64 = 60;
const MAX_CONF_RATIO_BPS: u128 = 200;

#[program]
pub mod oracle_swap {
    use super::*;

    pub fn swap(ctx: Context<Swap>, amount_in: u64, min_amount_out: u64) -> Result<()> {
        let price_data = ctx
            .accounts
            .price_feed
            .get_price_no_older_than(&ctx.accounts.clock, MAX_ORACLE_AGE_SECS)?;
        let age = ctx
            .accounts
            .clock
            .unix_timestamp
            .checked_sub(price_data.publish_time)
            .ok_or(SwapError::StaleOracle)?;
        require!(age >= 0 && age <= MAX_ORACLE_AGE_SECS, SwapError::StaleOracle);
        require!(price_data.price > 0, SwapError::InvalidOraclePrice);

        let price_u128 =
            u128::try_from(price_data.price).map_err(|_| SwapError::InvalidOraclePrice)?;
        let conf_bps = u128::from(price_data.conf)
            .checked_mul(10_000)
            .ok_or(SwapError::MathOverflow)?
            .checked_div(price_u128)
            .ok_or(SwapError::MathOverflow)?;
        require!(conf_bps <= MAX_CONF_RATIO_BPS, SwapError::OracleConfidenceTooWide);

        let out_u128 = u128::from(amount_in)
            .checked_mul(price_u128)
            .ok_or(SwapError::MathOverflow)?
            .checked_div(1_000_000)
            .ok_or(SwapError::MathOverflow)?;
        let amount_out = u64::try_from(out_u128).map_err(|_| SwapError::MathOverflow)?;
        require!(amount_out >= min_amount_out, SwapError::SlippageExceeded);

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
    pub clock: Sysvar<'info, Clock>,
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
    StaleOracle,
    InvalidOraclePrice,
    OracleConfidenceTooWide,
    SlippageExceeded,
    MathOverflow,
    InsufficientLiquidity,
}
