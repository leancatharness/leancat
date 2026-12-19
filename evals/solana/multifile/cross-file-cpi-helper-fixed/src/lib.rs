use anchor_lang::prelude::*;

pub mod instructions;
pub mod state;
pub mod utils;

use instructions::*;

#[program]
pub mod cpi_helper_protocol_fixed {
    use super::*;

    pub fn swap(ctx: Context<Swap>, amount: u64, min_amount_out: u64) -> Result<()> {
        instructions::swap::handler(ctx, amount, min_amount_out)
    }
}
