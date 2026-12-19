use anchor_lang::prelude::*;
use anchor_spl::token_interface::{self, Mint, TokenAccount, TokenInterface, TransferChecked};

#[program]
pub mod token2022_vault {
    use super::*;

    pub fn deposit_tokens(ctx: Context<DepositTokens>, amount: u64) -> Result<()> {
        let pre_balance = ctx.accounts.vault_ata.amount;
        let cpi_ctx = CpiContext::new(
            ctx.accounts.token_program.to_account_info(),
            TransferChecked {
                from: ctx.accounts.user_ata.to_account_info(),
                mint: ctx.accounts.mint.to_account_info(),
                to: ctx.accounts.vault_ata.to_account_info(),
                authority: ctx.accounts.owner.to_account_info(),
            },
        );
        token_interface::transfer_checked(cpi_ctx, amount, ctx.accounts.mint.decimals)?;

        ctx.accounts.vault_ata.reload()?;
        let post_balance = ctx.accounts.vault_ata.amount;
        let received = post_balance
            .checked_sub(pre_balance)
            .ok_or(VaultError::MathOverflow)?;
        require!(received > 0, VaultError::ZeroDeposit);

        ctx.accounts.user_ledger.deposited = ctx
            .accounts
            .user_ledger
            .deposited
            .checked_add(received)
            .ok_or(VaultError::MathOverflow)?;
        ctx.accounts.vault_state.total_deposited = ctx
            .accounts
            .vault_state
            .total_deposited
            .checked_add(received)
            .ok_or(VaultError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct DepositTokens<'info> {
    #[account(mut, constraint = vault_state.mint == mint.key())]
    pub vault_state: Account<'info, VaultState>,
    #[account(mut, has_one = owner)]
    pub user_ledger: Account<'info, UserLedger>,
    #[account(
        mut,
        token::mint = mint,
        token::authority = owner,
        constraint = user_ata.key() != vault_ata.key()
    )]
    pub user_ata: InterfaceAccount<'info, TokenAccount>,
    #[account(
        mut,
        token::mint = mint,
        token::authority = vault_state
    )]
    pub vault_ata: InterfaceAccount<'info, TokenAccount>,
    pub mint: InterfaceAccount<'info, Mint>,
    pub owner: Signer<'info>,
    pub token_program: Interface<'info, TokenInterface>,
}

#[account]
pub struct VaultState {
    pub mint: Pubkey,
    pub total_deposited: u64,
}

#[account]
pub struct UserLedger {
    pub owner: Pubkey,
    pub deposited: u64,
}

#[error_code]
pub enum VaultError {
    ZeroDeposit,
    MathOverflow,
}
