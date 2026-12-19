use borsh::{BorshDeserialize, BorshSerialize};
use solana_program::{
    account_info::{next_account_info, AccountInfo},
    entrypoint,
    entrypoint::ProgramResult,
    program_error::ProgramError,
    pubkey::Pubkey,
};

const VAULT_DISCRIMINATOR: [u8; 8] = *b"VAULT_V1";

#[derive(BorshSerialize, BorshDeserialize, Debug)]
pub struct VaultState {
    pub is_initialized: bool,
    pub authority: Pubkey,
    pub balance: u64,
}

entrypoint!(process_instruction);

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&tag, payload) = instruction_data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    if tag != 1 || payload.len() < 8 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let account_info_iter = &mut accounts.iter();
    let authority = next_account_info(account_info_iter)?;
    let vault_info = next_account_info(account_info_iter)?;

    if !authority.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if vault_info.owner != program_id {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !vault_info.is_writable {
        return Err(ProgramError::InvalidAccountData);
    }

    let amount_bytes: [u8; 8] = payload
        .get(0..8)
        .ok_or(ProgramError::InvalidInstructionData)?
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let amount = u64::from_le_bytes(amount_bytes);

    let mut state = {
        let raw_data = vault_info.try_borrow_data()?;
        if raw_data.len() < 8 || raw_data.get(0..8) != Some(&VAULT_DISCRIMINATOR[..]) {
            return Err(ProgramError::InvalidAccountData);
        }
        let body_slice = raw_data.get(8..).ok_or(ProgramError::InvalidAccountData)?;
        VaultState::try_from_slice(body_slice)?
    };
    if !state.is_initialized {
        return Err(ProgramError::UninitializedAccount);
    }
    if state.authority != *authority.key {
        return Err(ProgramError::IllegalOwner);
    }
    state.balance = state
        .balance
        .checked_add(amount)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    let mut dst = vault_info.try_borrow_mut_data()?;
    if let Some(disc_slot) = dst.get_mut(0..8) {
        disc_slot.copy_from_slice(&VAULT_DISCRIMINATOR);
    }
    if let Some(body_slot) = dst.get_mut(8..) {
        state.serialize(&mut &mut body_slot[..])?;
    }
    Ok(())
}
