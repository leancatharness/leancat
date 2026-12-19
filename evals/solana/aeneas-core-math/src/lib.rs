/// Pure checked DeFi math core designed for zero-friction Charon + Aeneas extraction to Lean 4.

pub fn compute_lp_shares(deposit: u64, total_shares: u64, total_assets: u64) -> Option<u64> {
    const VIRTUAL_SHARES: u128 = 1_000;
    const VIRTUAL_ASSETS: u128 = 1_000;
    if deposit == 0 {
        return None;
    }
    let adj_shares = u128::from(total_shares).checked_add(VIRTUAL_SHARES)?;
    let adj_assets = u128::from(total_assets).checked_add(VIRTUAL_ASSETS)?;
    let numerator = u128::from(deposit).checked_mul(adj_shares)?;
    let shares = numerator.checked_div(adj_assets)?;
    if shares == 0 {
        return None;
    }
    u64::try_from(shares).ok()
}

pub fn compute_fee(amount: u64, fee_bps: u16) -> Option<u64> {
    const BPS_DENOMINATOR: u128 = 10_000;
    if fee_bps > 10_000 {
        return None;
    }
    let numerator = u128::from(amount).checked_mul(u128::from(fee_bps))?;
    let fee = numerator.checked_div(BPS_DENOMINATOR)?;
    u64::try_from(fee).ok()
}

pub fn apply_withdrawal(balance: u64, amount: u64, fee: u64) -> Option<u64> {
    let total_debit = amount.checked_add(fee)?;
    if total_debit > balance {
        return None;
    }
    balance.checked_sub(total_debit)
}
