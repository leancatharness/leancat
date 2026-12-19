use anchor_lang::prelude::*;

#[program]
pub mod limit_vacuous {
    use super::*;

    pub fn set_limit(ctx: Context<SetLimit>, next: u16) -> Result<()> {
        require!((1..=100).contains(&next), LimitError::OutOfRange);
        ctx.accounts.config.limit = next;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct SetLimit<'info> {
    #[account(mut, has_one = authority)]
    pub config: Account<'info, LimitConfig>,
    pub authority: Signer<'info>,
}

#[account]
pub struct LimitConfig {
    pub authority: Pubkey,
    pub limit: u16,
}

#[error_code]
pub enum LimitError {
    OutOfRange,
}
