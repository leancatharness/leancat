pub fn compute_protocol_fee(amount: u64, denom: u64, rate: u64) -> Option<u64> {
    if denom == 0 {
        return None;
    }
    let scaled = u128::from(amount).checked_mul(u128::from(rate))?;
    let fee = scaled.checked_div(u128::from(denom))?;
    u64::try_from(fee).ok()
}
