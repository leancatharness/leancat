use anchor_lang::prelude::*;

use crate::state::{Escrow, ProtocolError};

pub fn handler(ctx: Context<CreateEscrow>, amount: u64) -> Result<()> {
    require!(amount > 0, ProtocolError::ZeroAmount);
    let escrow = &mut ctx.accounts.escrow;
    escrow.authority = ctx.accounts.authority.key();
    escrow.amount = amount;
    escrow.bump = ctx.bumps.escrow;
    Ok(())
}

#[derive(Accounts)]
pub struct CreateEscrow<'info> {
    #[account(
        init,
        payer = authority,
        space = 8 + 32 + 8 + 1,
        seeds = [b"user_data", authority.key().as_ref()],
        bump
    )]
    pub escrow: Account<'info, Escrow>,
    #[account(mut)]
    pub authority: Signer<'info>,
    pub system_program: Program<'info, System>,
}
