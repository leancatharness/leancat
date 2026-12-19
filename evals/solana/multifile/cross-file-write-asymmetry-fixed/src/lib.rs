use anchor_lang::prelude::*;

pub mod instructions;
pub mod state;

use instructions::*;

#[program]
pub mod vault_write_asymmetry_fixed {
    use super::*;

    pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
        instructions::withdraw::handler(ctx, amount)
    }

    pub fn emergency_withdraw(ctx: Context<EmergencyWithdraw>, amount: u64) -> Result<()> {
        instructions::emergency::handler(ctx, amount)
    }
}
