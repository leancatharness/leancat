pub fn compute_protocol_fee(amount: u64, denom: u64, rate: u64) -> Option<u64> {
    if denom == 0 {
        return None;
    }
    let fee = (amount / denom) * rate;
    Some(fee)
}
