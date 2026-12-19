// Teaching excerpt: program ID, initialization, and deploy wiring intentionally omitted.
use anchor_lang::prelude::*;
mod state;
use state::LimitConfig;

pub fn set_limit(ctx: Context<SetLimit>, next: u16) -> Result<()> {
    require!((1..=100).contains(&next), LimitError::OutOfRange);
    ctx.accounts.config.limit = next;
    Ok(())
}

#[derive(Accounts)]
pub struct SetLimit<'info> {
    #[account(mut, has_one = authority)]
    pub config: Account<'info, LimitConfig>,
    pub authority: Signer<'info>,
}

#[error_code]
pub enum LimitError {
    OutOfRange,
}
