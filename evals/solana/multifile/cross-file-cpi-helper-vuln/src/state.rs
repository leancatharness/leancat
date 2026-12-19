use anchor_lang::prelude::*;

#[account]
pub struct SwapVault {
    pub authority: Pubkey,
    pub total_swapped: u64,
}

#[error_code]
pub enum SwapError {
    ZeroAmount,
    MathOverflow,
    InvalidProgram,
    SlippageExceeded,
}
