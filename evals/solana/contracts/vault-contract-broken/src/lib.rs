use anchor_lang::prelude::*;

#[program]
pub mod vault_contract_broken {
    use super::*;

    /// Withdraws funds from the vault (violates authority binding and checked subtraction).
    /// @leancat requires { owner == vault.owner }
    /// @leancat ensures { vault'.balance == vault.balance - amount }
    pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        vault.balance = vault.balance - amount;
        Ok(())
    }

    /// Updates the vault's maximum limit (violates inclusive range postcondition).
    /// @leancat requires { owner == vault.owner }
    /// @leancat ensures { 1 <= vault'.max_limit && vault'.max_limit <= 10000 }
    pub fn set_max_limit(ctx: Context<SetMaxLimit>, next_limit: u64) -> Result<()> {
        ctx.accounts.vault.max_limit = next_limit;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Withdraw<'info> {
    #[account(mut)]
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
