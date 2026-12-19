use anchor_lang::prelude::*;

#[program]
pub mod namespace_registry {
    use super::*;

    pub fn create_record(
        ctx: Context<CreateRecord>,
        namespace: String,
        record_key: String,
        value: u64,
    ) -> Result<()> {
        require!(!namespace.is_empty(), RegistryError::EmptySeed);
        require!(!record_key.is_empty(), RegistryError::EmptySeed);

        let record = &mut ctx.accounts.record;
        record.authority = ctx.accounts.authority.key();
        record.value = value;
        Ok(())
    }
}

#[derive(Accounts)]
#[instruction(namespace: String, record_key: String)]
pub struct CreateRecord<'info> {
    // Vulnerable: adjacent variable-length byte slices can collide ("ab"+"c" == "a"+"bc").
    #[account(
        init,
        payer = authority,
        space = 8 + 32 + 8,
        seeds = [b"record", namespace.as_bytes(), record_key.as_bytes()],
        bump
    )]
    pub record: Account<'info, NamespaceRecord>,
    #[account(mut)]
    pub authority: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[account]
pub struct NamespaceRecord {
    pub authority: Pubkey,
    pub value: u64,
}

#[error_code]
pub enum RegistryError {
    EmptySeed,
}
