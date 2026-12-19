use anchor_lang::prelude::*;

const MAX_ORACLE_AGE_SECS: i64 = 60;
const MAX_CONF_RATIO_BPS: u128 = 200;

#[program]
pub mod nirvana_curve {
    use super::*;

    pub fn borrow_against_collateral(
        ctx: Context<BorrowAgainstCollateral>,
        collateral_amount: u64,
        min_borrow_limit: u64,
    ) -> Result<()> {
        require!(collateral_amount > 0, CurveError::ZeroAmount);
        let price_data = ctx
            .accounts
            .price_feed
            .get_price_no_older_than(&ctx.accounts.clock, MAX_ORACLE_AGE_SECS)?;
        let age = ctx
            .accounts
            .clock
            .unix_timestamp
            .checked_sub(price_data.publish_time)
            .ok_or(CurveError::StaleOracle)?;
        require!(age >= 0 && age <= MAX_ORACLE_AGE_SECS, CurveError::StaleOracle);
        require!(price_data.price > 0, CurveError::InvalidOraclePrice);

        let twap_price =
            u128::try_from(price_data.price).map_err(|_| CurveError::InvalidOraclePrice)?;
        let conf_bps = u128::from(price_data.conf)
            .checked_mul(10_000)
            .ok_or(CurveError::MathOverflow)?
            .checked_div(twap_price)
            .ok_or(CurveError::MathOverflow)?;
        require!(conf_bps <= MAX_CONF_RATIO_BPS, CurveError::OracleConfidenceTooWide);

        let borrow_limit_u128 = u128::from(collateral_amount)
            .checked_mul(twap_price)
            .ok_or(CurveError::MathOverflow)?
            .checked_div(1_000_000)
            .ok_or(CurveError::MathOverflow)?;
        let borrow_limit =
            u64::try_from(borrow_limit_u128).map_err(|_| CurveError::MathOverflow)?;
        require!(borrow_limit >= min_borrow_limit, CurveError::SlippageExceeded);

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
    pub price_feed: Account<'info, PriceUpdateV2>,
    pub clock: Sysvar<'info, Clock>,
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

#[account]
pub struct PriceUpdateV2 {
    pub price: i64,
    pub conf: u64,
    pub publish_time: i64,
}

#[error_code]
pub enum CurveError {
    ZeroAmount,
    StaleOracle,
    InvalidOraclePrice,
    OracleConfidenceTooWide,
    SlippageExceeded,
    MathOverflow,
}
