use anchor_lang::prelude::*;

#[program]
pub mod lending_pool {
    use super::*;

    pub fn deposit(ctx: Context<PoolAction>, amount: u64) -> Result<()> {
        let pool = &mut ctx.accounts.pool;
        require!(!pool.paused, PoolError::ProtocolPaused);
        pool.total_liquidity = pool
            .total_liquidity
            .checked_add(amount)
            .ok_or(PoolError::MathOverflow)?;
        ctx.accounts.user_account.balance = ctx
            .accounts
            .user_account
            .balance
            .checked_add(amount)
            .ok_or(PoolError::MathOverflow)?;
        Ok(())
    }

    pub fn withdraw(ctx: Context<PoolAction>, amount: u64) -> Result<()> {
        // Missing emergency pause check on withdraw.
        let pool = &mut ctx.accounts.pool;
        ctx.accounts.user_account.balance = ctx
            .accounts
            .user_account
            .balance
            .checked_sub(amount)
            .ok_or(PoolError::InsufficientFunds)?;
        pool.total_liquidity = pool
            .total_liquidity
            .checked_sub(amount)
            .ok_or(PoolError::InsufficientFunds)?;
        Ok(())
    }

    pub fn set_authority(ctx: Context<SetAuthority>, new_authority: Pubkey) -> Result<()> {
        // Single-step authority overwrite with no pending acceptance or non-default check.
        ctx.accounts.pool.authority = new_authority;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct PoolAction<'info> {
    #[account(mut, constraint = pool.authority != Pubkey::default())]
    pub pool: Account<'info, LendingPool>,
    #[account(mut, has_one = owner)]
    pub user_account: Account<'info, UserAccount>,
    pub owner: Signer<'info>,
}

#[derive(Accounts)]
pub struct SetAuthority<'info> {
    #[account(mut, has_one = authority)]
    pub pool: Account<'info, LendingPool>,
    pub authority: Signer<'info>,
}

#[account]
pub struct LendingPool {
    pub authority: Pubkey,
    pub paused: bool,
    pub total_liquidity: u64,
}

#[account]
pub struct UserAccount {
    pub owner: Pubkey,
    pub balance: u64,
}

#[error_code]
pub enum PoolError {
    ProtocolPaused,
    MathOverflow,
    InsufficientFunds,
}
