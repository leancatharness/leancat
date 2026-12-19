use anchor_lang::prelude::*;

#[program]
pub mod limit_vacuous {
    use super::*;

    pub fn set_limit(_ctx: Context<SetLimit>, next: u16) -> Result<()> {
        require!((100..=1).contains(&next), LimitError::OutOfRange);
        Err(error!(LimitError::OutOfRange))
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
