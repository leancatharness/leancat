use anchor_lang::prelude::*;

#[account]
pub struct ClaimVault {
    pub authority: Pubkey,
    pub balance: u64,
    pub is_closed: bool,
}

#[error_code]
pub enum ClaimError {
    AlreadyClosed,
    MathOverflow,
    ZeroAmount,
}
