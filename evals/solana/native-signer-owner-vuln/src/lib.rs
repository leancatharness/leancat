use solana_program::{
    account_info::{next_account_info, AccountInfo},
    entrypoint,
    entrypoint::ProgramResult,
    program_error::ProgramError,
    pubkey::Pubkey,
};

entrypoint!(process_instruction);

pub fn process_instruction(
    _program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    let tag = instruction_data[0];
    if tag != 1 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let account_info_iter = &mut accounts.iter();
    let authority = next_account_info(account_info_iter)?;
    let vault_info = next_account_info(account_info_iter)?;

    let _ = authority.key;
    let mut vault_bytes = vault_info.try_borrow_mut_data()?;
    if let Some(slot) = vault_bytes.get_mut(0..8) {
        let current = u64::from_le_bytes([
            slot[0], slot[1], slot[2], slot[3],
            slot[4], slot[5], slot[6], slot[7],
        ]);
        let next_val = current.checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?;
        slot.copy_from_slice(&next_val.to_le_bytes());
    }
    Ok(())
}
