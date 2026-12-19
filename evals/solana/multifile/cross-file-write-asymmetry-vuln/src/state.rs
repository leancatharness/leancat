use anchor_lang::prelude::*;

#[account]
pub struct Vault {
    pub authority: Pubkey,
    pub paused: bool,
    pub balance: u64,
}

#[error_code]
pub enum VaultError {
    ProtocolPaused,
    ZeroAmount,
    InsufficientFunds,
    Unauthorized,
}
