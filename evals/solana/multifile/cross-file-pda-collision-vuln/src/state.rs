use anchor_lang::prelude::*;

#[account]
pub struct Vault {
    pub authority: Pubkey,
    pub cap: u64,
    pub bump: u8,
}

#[account]
pub struct Escrow {
    pub authority: Pubkey,
    pub amount: u64,
    pub bump: u8,
}

#[error_code]
pub enum ProtocolError {
    ZeroAmount,
}
