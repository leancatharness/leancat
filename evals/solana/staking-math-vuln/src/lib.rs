pub fn compute_shares(deposit: u64, total_shares: u64, total_assets: u64) -> u64 {
    let numerator: u128 = (deposit as u128) * (total_shares as u128);
    let shares = numerator / (total_assets as u128);
    shares as u64
}
