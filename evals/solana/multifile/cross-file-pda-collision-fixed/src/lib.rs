use anchor_lang::prelude::*;

pub mod instructions;
pub mod state;

use instructions::*;

#[program]
pub mod pda_collision_protocol_fixed {
    use super::*;

    pub fn create_vault(ctx: Context<CreateVault>, initial_cap: u64) -> Result<()> {
        instructions::create_vault::handler(ctx, initial_cap)
    }

    pub fn create_escrow(ctx: Context<CreateEscrow>, amount: u64) -> Result<()> {
        instructions::create_escrow::handler(ctx, amount)
    }
}
