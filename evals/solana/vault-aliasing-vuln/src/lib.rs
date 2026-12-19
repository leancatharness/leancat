use anchor_lang::prelude::*;

#[program]
pub mod vault_transfer {
    use super::*;

    pub fn transfer(ctx: Context<Transfer>, amount: u64) -> Result<()> {
        ctx.accounts.from_vault.balance -= amount;
        ctx.accounts.to_vault.balance += amount;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Transfer<'info> {
    #[account(mut, has_one = owner)]
    pub from_vault: Account<'info, Vault>,
    #[account(mut)]
    pub to_vault: Account<'info, Vault>,
    pub owner: Signer<'info>,
}

#[account]
pub struct Vault {
    pub owner: Pubkey,
    pub balance: u64,
}
