use anchor_lang::prelude::*;

#[account]
pub struct LimitConfig {
    pub authority: Pubkey,
    pub limit: u16,
}
