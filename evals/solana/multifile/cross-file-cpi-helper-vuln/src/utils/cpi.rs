use anchor_lang::prelude::*;
use anchor_lang::solana_program::instruction::Instruction;
use anchor_lang::solana_program::program::invoke;

pub fn execute_transfer<'info>(
    target_program: &AccountInfo<'info>,
    source: &AccountInfo<'info>,
    destination: &AccountInfo<'info>,
    authority: &AccountInfo<'info>,
    amount: u64,
) -> Result<()> {
    let ix = Instruction {
        program_id: target_program.key(),
        accounts: vec![],
        data: amount.to_le_bytes().to_vec(),
    };
    invoke(
        &ix,
        &[
            source.clone(),
            destination.clone(),
            authority.clone(),
            target_program.clone(),
        ],
    )?;
    Ok(())
}
