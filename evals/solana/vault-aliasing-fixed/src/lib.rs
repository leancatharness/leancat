use anchor_lang::prelude::*;

#[program]
pub mod vault_transfer {
    use super::*;

    pub fn transfer(ctx: Context<Transfer>, amount: u64) -> Result<()> {
        ctx.accounts.from_vault.balance = ctx.accounts.from_vault.balance
            .checked_sub(amount)
            .ok_or(TransferError::InsufficientFunds)?;
        ctx.accounts.to_vault.balance = ctx.accounts.to_vault.balance
            .checked_add(amount)
            .ok_or(TransferError::Overflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct Transfer<'info> {
    #[account(mut, has_one = owner, constraint = from_vault.key() != to_vault.key())]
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

#[error_code]
pub enum TransferError {
    InsufficientFunds,
    Overflow,
}
