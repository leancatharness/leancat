use anchor_lang::prelude::*;

pub mod instructions;
pub mod state;

use instructions::*;

#[program]
pub mod revival_protocol_fixed {
    use super::*;

    pub fn close_vault(ctx: Context<CloseVault>) -> Result<()> {
        instructions::close::handler(ctx)
    }

    pub fn reclaim_vault(ctx: Context<ReclaimVault>, reward: u64) -> Result<()> {
        instructions::reclaim::handler(ctx, reward)
    }
}
