use anchor_lang::prelude::*;

pub const MAX_STAKERS: usize = 64;

#[program]
pub mod reward_registry {
    use super::*;

    pub fn register_staker(ctx: Context<RegisterStaker>) -> Result<()> {
        let registry = &mut ctx.accounts.registry;
        require!(
            registry.stakers.len() < MAX_STAKERS,
            RegistryError::MaxStakersReached
        );
        registry.stakers.push(ctx.accounts.staker.key());
        Ok(())
    }

    pub fn distribute_rewards(ctx: Context<DistributeRewards>, reward_per_staker: u64) -> Result<()> {
        let registry = &mut ctx.accounts.registry;
        require!(
            registry.stakers.len() <= MAX_STAKERS,
            RegistryError::MaxStakersReached
        );
        let mut total_paid: u64 = 0;
        for _staker in registry.stakers.iter().take(MAX_STAKERS) {
            total_paid = total_paid
                .checked_add(reward_per_staker)
                .ok_or(RegistryError::MathOverflow)?;
        }
        registry.total_distributed = registry
            .total_distributed
            .checked_add(total_paid)
            .ok_or(RegistryError::MathOverflow)?;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct RegisterStaker<'info> {
    #[account(mut, has_one = authority)]
    pub registry: Account<'info, RewardRegistry>,
    pub authority: Signer<'info>,
    pub staker: SystemAccount<'info>,
}

#[derive(Accounts)]
pub struct DistributeRewards<'info> {
    #[account(mut, has_one = authority)]
    pub registry: Account<'info, RewardRegistry>,
    pub authority: Signer<'info>,
}

#[account]
pub struct RewardRegistry {
    pub authority: Pubkey,
    pub stakers: Vec<Pubkey>,
    pub total_distributed: u64,
}

#[error_code]
pub enum RegistryError {
    MaxStakersReached,
    MathOverflow,
}
