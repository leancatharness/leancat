use anchor_lang::prelude::*;

#[account]
pub struct TreasuryVault {
    pub authority: Pubkey,
    pub paused: bool,
    pub balance: u64,
}

#[error_code]
pub enum TreasuryError {
    MissingSigner,
    InvalidOwner,
    Unauthorized,
    ProtocolPaused,
    ZeroAmount,
    InsufficientFunds,
    MathOverflow,
}
