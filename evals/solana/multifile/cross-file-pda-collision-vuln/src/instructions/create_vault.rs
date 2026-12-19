use anchor_lang::prelude::*;

use crate::state::{ProtocolError, Vault};

pub fn handler(ctx: Context<CreateVault>, initial_cap: u64) -> Result<()> {
    require!(initial_cap > 0, ProtocolError::ZeroAmount);
    let vault = &mut ctx.accounts.vault;
    vault.authority = ctx.accounts.authority.key();
    vault.cap = initial_cap;
    vault.bump = ctx.bumps.vault;
    Ok(())
}

#[derive(Accounts)]
pub struct CreateVault<'info> {
    #[account(
        init,
        payer = authority,
        space = 8 + 32 + 8 + 1,
        seeds = [b"user_data", authority.key().as_ref()],
        bump
    )]
    pub vault: Account<'info, Vault>,
    #[account(mut)]
    pub authority: Signer<'info>,
    pub system_program: Program<'info, System>,
}
