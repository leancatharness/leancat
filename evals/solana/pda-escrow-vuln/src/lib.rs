use anchor_lang::prelude::*;
use anchor_lang::solana_program::program::invoke_signed;

#[program]
pub mod pda_escrow {
    use super::*;

    pub fn release(ctx: Context<Release>, bump: u8) -> Result<()> {
        let _pda = Pubkey::create_program_address(&[b"escrow", &[bump]], ctx.program_id)?;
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
    #[account(mut, has_one = authority, seeds = [b"escrow"])]
    pub escrow: Account<'info, Escrow>,
    pub authority: Signer<'info>,
    pub token_program: AccountInfo<'info>,
}

#[account]
pub struct Escrow {
    pub authority: Pubkey,
    pub amount: u64,
}
