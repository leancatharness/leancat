use anchor_lang::prelude::*;

#[program]
pub mod vault_contract_valid {
    use super::*;

    /// Withdraws funds from the vault for the authorized owner.
    /// @leancat requires { owner == vault.owner }
    /// @leancat ensures { vault'.balance == vault.balance - amount }
    /// @leancat total
    pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        require!(amount > 0, VaultError::ZeroAmount);
        vault.balance = vault
            .balance
            .checked_sub(amount)
            .ok_or(VaultError::InsufficientFunds)?;
        Ok(())
    }

    /// Updates the vault's configured maximum limit within protocol bounds.
    /// @leancat requires { owner == vault.owner }
    /// @leancat ensures { 1 <= vault'.max_limit && vault'.max_limit <= 10000 }
    /// @leancat total
    pub fn set_max_limit(ctx: Context<SetMaxLimit>, next_limit: u64) -> Result<()> {
        require!((1..=10000).contains(&next_limit), VaultError::OutOfRange);
        ctx.accounts.vault.max_limit = next_limit;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Withdraw<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[derive(Accounts)]
pub struct SetMaxLimit<'info> {
    #[account(mut, has_one = owner)]
    pub vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

/// Persistent vault account state.
/// @leancat invariant { 1 <= vault.max_limit && vault.max_limit <= 10000 }
#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
    pub max_limit: u64,
}

#[error_code]
pub enum VaultError {
    ZeroAmount,
    InsufficientFunds,
    OutOfRange,
}
