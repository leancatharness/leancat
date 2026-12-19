use anchor_lang::prelude::*;
use anchor_spl::token_interface::{Mint, TokenInterface};

#[program]
pub mod token2022_registry {
    use super::*;

    pub fn register_mint(ctx: Context<RegisterMint>) -> Result<()> {
        // Vulnerable: accepts arbitrary Token-2022 mints without checking dangerous extensions
        // such as PermanentDelegate, TransferHook, MintCloseAuthority, or NonTransferable.
        let config = &mut ctx.accounts.vault_config;
        config.supported_mint = ctx.accounts.mint.key();
        config.decimals = ctx.accounts.mint.decimals;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct RegisterMint<'info> {
    #[account(mut, has_one = authority)]
    pub vault_config: Account<'info, VaultConfig>,
    pub mint: InterfaceAccount<'info, Mint>,
    pub authority: Signer<'info>,
    pub token_program: Interface<'info, TokenInterface>,
}

#[account]
pub struct VaultConfig {
    pub authority: Pubkey,
    pub supported_mint: Pubkey,
    pub decimals: u8,
}
