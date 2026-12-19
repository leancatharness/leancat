use anchor_lang::prelude::*;
use anchor_lang::solana_program::sysvar::instructions::load_instruction_at_checked;

#[program]
pub mod flash_lender {
    use super::*;

    pub fn flash_borrow(ctx: Context<FlashBorrow>, amount: u64) -> Result<()> {
        require!(amount > 0, FlashError::ZeroAmount);
        let sysvar_info = ctx.accounts.instructions_sysvar.to_account_info();

        // Vulnerable: hardcoded instruction index, no current-index check,
        // no stack-height/CPI check, and no program_id or discriminator validation.
        let repay_ix = load_instruction_at_checked(1, &sysvar_info)?;
        require!(!repay_ix.accounts.is_empty(), FlashError::MissingRepay);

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
    MissingRepay,
    MathOverflow,
}
