use anchor_lang::prelude::*;

#[program]
pub mod share_vault {
    use super::*;

    pub fn deposit(ctx: Context<Deposit>, assets: u64) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        let shares = if vault.total_shares == 0 {
            assets
        } else {
            let numerator = u128::from(assets)
                .checked_mul(u128::from(vault.total_shares))
                .ok_or(VaultError::MathOverflow)?;
            let raw = numerator
                .checked_div(u128::from(vault.total_assets))
                .ok_or(VaultError::MathOverflow)?;
            u64::try_from(raw).map_err(|_| VaultError::MathOverflow)?
        };

        vault.total_assets = vault
            .total_assets
            .checked_add(assets)
            .ok_or(VaultError::MathOverflow)?;
        vault.total_shares = vault
            .total_shares
            .checked_add(shares)
            .ok_or(VaultError::MathOverflow)?;
        ctx.accounts.position.shares = ctx
            .accounts
            .position
            .shares
            .checked_add(shares)
            .ok_or(VaultError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Deposit<'info> {
    #[account(mut)]
    pub vault: Account<'info, ShareVault>,
    #[account(mut, has_one = owner)]
    pub position: Account<'info, UserPosition>,
    pub owner: Signer<'info>,
}

#[account]
pub struct ShareVault {
    pub total_assets: u64,
    pub total_shares: u64,
}

#[account]
pub struct UserPosition {
    pub owner: Pubkey,
    pub shares: u64,
}

#[error_code]
pub enum VaultError {
    MathOverflow,
}
