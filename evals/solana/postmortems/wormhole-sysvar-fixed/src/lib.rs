use anchor_lang::prelude::*;
use anchor_lang::solana_program::instruction::{get_stack_height, TRANSACTION_LEVEL_STACK_HEIGHT};
use anchor_lang::solana_program::secp256k1_program;
use anchor_lang::solana_program::sysvar::instructions::{
    self, load_current_index_checked, load_instruction_at_checked,
};

#[program]
pub mod bridge_verify {
    use super::*;

    pub fn verify_signatures(ctx: Context<VerifySignatures>) -> Result<()> {
        require!(
            get_stack_height() == TRANSACTION_LEVEL_STACK_HEIGHT,
            BridgeError::CpiNotAllowed
        );
        let sysvar_info = ctx.accounts.instruction_sysvar.to_account_info();
        require_keys_eq!(sysvar_info.key(), instructions::ID, BridgeError::InvalidSysvar);

        let current_idx = load_current_index_checked(&sysvar_info)?;
        require!(current_idx > 0, BridgeError::MissingSecpInstruction);
        let prev_idx = usize::from(
            current_idx
                .checked_sub(1)
                .ok_or(BridgeError::MissingSecpInstruction)?,
        );
        let ix = load_instruction_at_checked(prev_idx, &sysvar_info)?;
        require_keys_eq!(ix.program_id, secp256k1_program::ID, BridgeError::InvalidSecpProgram);
        require!(ix.data.len() >= 12, BridgeError::InvalidSecpData);

        let sig_state = &mut ctx.accounts.signature_set;
        sig_state.verified_count = sig_state
            .verified_count
            .checked_add(1)
            .ok_or(BridgeError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct VerifySignatures<'info> {
    #[account(mut, has_one = authority)]
    pub signature_set: Account<'info, SignatureSet>,
    /// CHECK: Address is pinned to the canonical Solana Instructions sysvar ID.
    #[account(address = anchor_lang::solana_program::sysvar::instructions::ID)]
    pub instruction_sysvar: UncheckedAccount<'info>,
    pub authority: Signer<'info>,
}

#[account]
pub struct SignatureSet {
    pub authority: Pubkey,
    pub verified_count: u64,
}

#[error_code]
pub enum BridgeError {
    CpiNotAllowed,
    InvalidSysvar,
    MissingSecpInstruction,
    InvalidSecpProgram,
    InvalidSecpData,
    MathOverflow,
}
