use anchor_lang::prelude::*;

#[program]
pub mod clmm_fees {
    use super::*;

    pub fn claim_fees(ctx: Context<ClaimFees>, tick_index: i32) -> Result<()> {
        require_keys_eq!(
            ctx.accounts.tick_account.pool,
            ctx.accounts.pool.key(),
            ClmmError::InvalidTickPool
        );
        require!(
            ctx.accounts.tick_account.tick_index == tick_index,
            ClmmError::InvalidTickIndex
        );

        let tick = &ctx.accounts.tick_account;
        let position = &mut ctx.accounts.position;

        let fee_delta = tick
            .fee_growth_outside
            .checked_sub(position.fee_growth_checkpoint)
            .ok_or(ClmmError::MathOverflow)?;
        let accrued = u64::try_from(
            u128::from(position.liquidity)
                .checked_mul(u128::from(fee_delta))
                .ok_or(ClmmError::MathOverflow)?
                .checked_div(1_000_000)
                .ok_or(ClmmError::MathOverflow)?,
        )
        .map_err(|_| ClmmError::MathOverflow)?;

        position.fee_growth_checkpoint = tick.fee_growth_outside;
        position.fees_owed = position
            .fees_owed
            .checked_add(accrued)
            .ok_or(ClmmError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
#[instruction(tick_index: i32)]
pub struct ClaimFees<'info> {
    pub pool: Account<'info, ClmmPool>,
    #[account(
        has_one = pool,
        seeds = [b"tick", pool.key().as_ref(), &tick_index.to_le_bytes()],
        bump
    )]
    pub tick_account: Account<'info, TickAccount>,
    #[account(mut, has_one = owner, has_one = pool)]
    pub position: Account<'info, Position>,
    pub owner: Signer<'info>,
}

#[account]
pub struct ClmmPool {
    pub authority: Pubkey,
    pub fee_rate_bps: u16,
    pub total_liquidity: u64,
}

#[account]
pub struct TickAccount {
    pub pool: Pubkey,
    pub tick_index: i32,
    pub fee_growth_outside: u64,
}

#[account]
pub struct Position {
    pub owner: Pubkey,
    pub pool: Pubkey,
    pub liquidity: u64,
    pub fee_growth_checkpoint: u64,
    pub fees_owed: u64,
}

#[error_code]
pub enum ClmmError {
    InvalidTickPool,
    InvalidTickIndex,
    MathOverflow,
}
