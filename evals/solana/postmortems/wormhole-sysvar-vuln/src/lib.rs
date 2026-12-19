use anchor_lang::prelude::*;
use anchor_lang::solana_program::sysvar::instructions::load_instruction_at;

#[program]
pub mod bridge_verify {
    use super::*;

    pub fn verify_signatures(ctx: Context<VerifySignatures>, expected_ix_index: usize) -> Result<()> {
        // Vulnerable: deprecated `load_instruction_at` does not verify sysvar ownership/ID
        // and `instruction_sysvar` lacks an `address = sysvar::instructions::ID` constraint.
        let ix = load_instruction_at(expected_ix_index, &ctx.accounts.instruction_sysvar)?;
        require!(!ix.data.is_empty(), BridgeError::EmptyInstruction);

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
    /// CHECK: Missing `address = sysvar::instructions::ID` allows a spoofed sysvar account.
    pub instruction_sysvar: AccountInfo<'info>,
    pub authority: Signer<'info>,
}

#[account]
pub struct SignatureSet {
    pub authority: Pubkey,
    pub verified_count: u64,
}

#[error_code]
pub enum BridgeError {
    EmptyInstruction,
    MathOverflow,
}
