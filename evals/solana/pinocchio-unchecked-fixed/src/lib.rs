use pinocchio::{
    account_info::AccountView,
    program_entrypoint,
    program_error::ProgramError,
    pubkey::Pubkey,
    ProgramResult,
};

program_entrypoint!(process_instruction);

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    if instruction_data.len() < 8 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let [authority, src_vault, dst_vault, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };

    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !src_vault.is_owned_by(program_id) || !dst_vault.is_owned_by(program_id) {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !src_vault.is_writable() || !dst_vault.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    if !(src_vault.key() != dst_vault.key()) {
        return Err(ProgramError::InvalidArgument);
    }

    let amount_bytes: [u8; 8] = instruction_data
        .get(0..8)
        .ok_or(ProgramError::InvalidInstructionData)?
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let amount = u64::from_le_bytes(amount_bytes);

    unsafe {
        let src_bytes = src_vault.borrow_mut_data_unchecked();
        let dst_bytes = dst_vault.borrow_mut_data_unchecked();
        if src_bytes.len() < 8 || dst_bytes.len() < 8 {
            return Err(ProgramError::InvalidAccountData);
        }
        let src_bal = u64::from_le_bytes(
            src_bytes
                .get(0..8)
                .ok_or(ProgramError::InvalidAccountData)?
                .try_into()
                .map_err(|_| ProgramError::InvalidAccountData)?,
        );
        let dst_bal = u64::from_le_bytes(
            dst_bytes
                .get(0..8)
                .ok_or(ProgramError::InvalidAccountData)?
                .try_into()
                .map_err(|_| ProgramError::InvalidAccountData)?,
        );
        let new_src = src_bal
            .checked_sub(amount)
            .ok_or(ProgramError::InsufficientFunds)?;
        let new_dst = dst_bal
            .checked_add(amount)
            .ok_or(ProgramError::ArithmeticOverflow)?;
        if let Some(slot) = src_bytes.get_mut(0..8) {
            slot.copy_from_slice(&new_src.to_le_bytes());
        }
        if let Some(slot) = dst_bytes.get_mut(0..8) {
            slot.copy_from_slice(&new_dst.to_le_bytes());
        }
    }
    Ok(())
}
