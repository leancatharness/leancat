use anchor_lang::prelude::*;
use anchor_lang::solana_program::instruction::{get_stack_height, TRANSACTION_LEVEL_STACK_HEIGHT};
use anchor_lang::solana_program::sysvar::instructions::{
    load_current_index_checked, load_instruction_at_checked,
};

const REPAY_DISCRIMINATOR: [u8; 8] = [234, 103, 67, 82, 208, 234, 219, 166];

#[program]
pub mod flash_lender {
    use super::*;

    pub fn flash_borrow(ctx: Context<FlashBorrow>, amount: u64) -> Result<()> {
        require!(amount > 0, FlashError::ZeroAmount);
        require!(
            get_stack_height() == TRANSACTION_LEVEL_STACK_HEIGHT,
            FlashError::CpiDisallowed
        );

        let sysvar_info = ctx.accounts.instructions_sysvar.to_account_info();
        let current_idx = load_current_index_checked(&sysvar_info)?;
        let next_idx = usize::from(
            current_idx
                .checked_add(1)
                .ok_or(FlashError::MathOverflow)?,
        );
        let repay_ix = load_instruction_at_checked(next_idx, &sysvar_info)?;
        require_keys_eq!(repay_ix.program_id, *ctx.program_id, FlashError::InvalidRepayProgram);
        require!(
            repay_ix.data.len() >= 16 && repay_ix.data[..8] == REPAY_DISCRIMINATOR,
            FlashError::InvalidRepayInstruction
        );
        let repay_amount = u64::from_le_bytes(
            repay_ix.data[8..16]
                .try_into()
                .map_err(|_| FlashError::InvalidRepayInstruction)?,
        );
        require!(repay_amount >= amount, FlashError::InsufficientRepay);

        let pool = &mut ctx.accounts.pool;
        pool.outstanding_flash = pool
            .outstanding_flash
            .checked_add(amount)
            .ok_or(FlashError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct FlashBorrow<'info> {
    #[account(mut, has_one = authority)]
    pub pool: Account<'info, FlashPool>,
    /// CHECK: Address is pinned to the Solana Instructions sysvar ID.
    #[account(address = anchor_lang::solana_program::sysvar::instructions::ID)]
    pub instructions_sysvar: UncheckedAccount<'info>,
    pub authority: Signer<'info>,
}

#[account]
pub struct FlashPool {
    pub authority: Pubkey,
    pub outstanding_flash: u64,
}

#[error_code]
pub enum FlashError {
    ZeroAmount,
    CpiDisallowed,
    InvalidRepayProgram,
    InvalidRepayInstruction,
    InsufficientRepay,
    MathOverflow,
}
