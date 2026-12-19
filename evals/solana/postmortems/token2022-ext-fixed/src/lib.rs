use anchor_lang::prelude::*;
use anchor_spl::token_interface::{Mint, TokenInterface};
use spl_token_2022::extension::{BaseStateWithExtensions, ExtensionType, StateWithExtensions};

#[program]
pub mod token2022_registry {
    use super::*;

    pub fn register_mint(ctx: Context<RegisterMint>) -> Result<()> {
        let mint_info = ctx.accounts.mint.to_account_info();
        if *mint_info.owner == spl_token_2022::ID {
            let mint_data = mint_info.try_borrow_data()?;
            let mint_state =
                StateWithExtensions::<spl_token_2022::state::Mint>::unpack(&mint_data)?;
            let ext_types = mint_state.get_extension_types()?;
            for ext in ext_types {
                match ext {
                    ExtensionType::PermanentDelegate
                    | ExtensionType::TransferHook
                    | ExtensionType::MintCloseAuthority
                    | ExtensionType::NonTransferable => {
                        return err!(RegistryError::UnsupportedMintExtension);
                    }
                    _ => {}
                }
            }
        }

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

#[error_code]
pub enum RegistryError {
    UnsupportedMintExtension,
}
