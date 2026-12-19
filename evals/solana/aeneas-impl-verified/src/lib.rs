//! Pure deterministic Solana vault accounting core for Charon + Aeneas
//! Lean 4 implementation proofs.

pub const MIN_VAULT_LIMIT: u64 = 1;
pub const MAX_VAULT_LIMIT: u64 = 10_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VaultCoreError {
    ZeroAmount,
    InsufficientFunds,
    Overflow,
    OutOfRange,
}

/// Pure checked withdrawal core transition for a Solana vault.
/// @leancat requires { amount > 0 && amount <= balance }
/// @leancat ensures { result == balance - amount }
/// @leancat invariant { result <= balance }
/// @leancat total
pub fn withdraw_core(balance: u64, amount: u64) -> Result<u64, VaultCoreError> {
    if amount == 0 {
        return Err(VaultCoreError::ZeroAmount);
    }
    balance
        .checked_sub(amount)
        .ok_or(VaultCoreError::InsufficientFunds)
}

/// Pure checked deposit core transition for a Solana vault.
/// @leancat requires { amount > 0 }
/// @leancat ensures { result == balance + amount }
/// @leancat invariant { result >= balance }
/// @leancat total
pub fn deposit_core(balance: u64, amount: u64) -> Result<u64, VaultCoreError> {
    if amount == 0 {
        return Err(VaultCoreError::ZeroAmount);
    }
    balance
        .checked_add(amount)
        .ok_or(VaultCoreError::Overflow)
}

/// Pure checked vault maximum-limit update within protocol bounds.
/// @leancat requires { 1 <= next_limit && next_limit <= 10000 }
/// @leancat ensures { 1 <= result && result <= 10000 }
/// @leancat invariant { 1 <= next_limit && next_limit <= 10000 }
/// @leancat total
pub fn set_max_limit_core(next_limit: u64) -> Result<u64, VaultCoreError> {
    if !(MIN_VAULT_LIMIT..=MAX_VAULT_LIMIT).contains(&next_limit) {
        return Err(VaultCoreError::OutOfRange);
    }
    Ok(next_limit)
}
