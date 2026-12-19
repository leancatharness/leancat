use anchor_lang::prelude::*;
use anchor_lang::solana_program::instruction::Instruction;
use anchor_lang::solana_program::program::{get_return_data, invoke};

#[program]
pub mod quote_router {
    use super::*;

    pub fn settle_quote(ctx: Context<SettleQuote>) -> Result<()> {
        let ix = Instruction {
            program_id: ctx.accounts.quote_program.key(),
            accounts: vec![],
            data: vec![1],
        };
        invoke(&ix, &[ctx.accounts.quote_program.to_account_info()])?;

        let (returned_program_id, data) =
            get_return_data().ok_or(QuoteError::MissingReturnData)?;
        require_keys_eq!(
            returned_program_id,
            ctx.accounts.quote_program.key(),
            QuoteError::UnexpectedReturnProgram
        );
        require!(data.len() >= 8, QuoteError::InvalidReturnData);
        let quoted = u64::from_le_bytes(
            data[..8]
                .try_into()
                .map_err(|_| QuoteError::InvalidReturnData)?,
        );

        ctx.accounts.settlement.last_quote = quoted;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct SettleQuote<'info> {
    #[account(mut, has_one = authority)]
    pub settlement: Account<'info, SettlementState>,
    pub authority: Signer<'info>,
    pub quote_program: Program<'info, System>,
}

#[account]
pub struct SettlementState {
    pub authority: Pubkey,
    pub last_quote: u64,
}

#[error_code]
pub enum QuoteError {
    MissingReturnData,
    UnexpectedReturnProgram,
    InvalidReturnData,
}
