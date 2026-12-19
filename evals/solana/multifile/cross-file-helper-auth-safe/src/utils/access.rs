use anchor_lang::prelude::*;

use crate::state::{TreasuryError, TreasuryVault};

pub fn assert_vault_authority(
    vault: &Account<TreasuryVault>,
    authority: &AccountInfo,
    program_id: &Pubkey,
) -> Result<()> {
    require!(authority.is_signer, TreasuryError::MissingSigner);
    require_keys_eq!(
        *vault.to_account_info().owner,
        *program_id,
        TreasuryError::InvalidOwner
    );
    require_keys_eq!(
        vault.authority,
        authority.key(),
        TreasuryError::Unauthorized
    );
    require!(!vault.paused, TreasuryError::ProtocolPaused);
    Ok(())
}
