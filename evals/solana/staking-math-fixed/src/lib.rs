pub fn compute_shares(deposit: u64, total_shares: u64, total_assets: u64) -> Option<u64> {
    if total_assets == 0 {
        return None;
    }
    let numerator = u128::from(deposit).checked_mul(u128::from(total_shares))?;
    let shares = numerator.checked_div(u128::from(total_assets))?;
    u64::try_from(shares).ok()
}
