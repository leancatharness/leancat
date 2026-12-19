use anchor_lang::prelude::*;
use anchor_lang::solana_program::program::invoke_signed;

#[program]
pub mod pda_escrow {
    use super::*;

    pub fn release(ctx: Context<Release>) -> Result<()> {
        let bump = ctx.bumps.escrow;
        let ix = anchor_lang::solana_program::instruction::Instruction {
            program_id: ctx.accounts.token_program.key(),
            accounts: vec![],
            data: vec![],
        };
        invoke_signed(&ix, &[ctx.accounts.escrow.to_account_info()], &[&[b"escrow", &[bump]]])?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Release<'info> {
    #[account(mut, has_one = authority, seeds = [b"escrow"], bump)]
    pub escrow: Account<'info, Escrow>,
    pub authority: Signer<'info>,
    pub token_program: Program<'info, System>,
}

#[account]
pub struct Escrow {
    pub authority: Pubkey,
    pub amount: u64,
}
