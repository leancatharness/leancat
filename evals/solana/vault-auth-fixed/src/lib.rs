use anchor_lang::prelude::*;

#[program]
pub mod vault_auth {
    use super::*;

    pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        require!(amount > 0, VaultError::ZeroAmount);
        vault.balance = vault.balance.checked_sub(amount).ok_or(VaultError::InsufficientFunds)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Withdraw<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}

#[error_code]
pub enum VaultError {
    ZeroAmount,
    InsufficientFunds,
}
