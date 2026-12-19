use anchor_lang::prelude::*;

#[program]
pub mod dex_orderbook {
    use super::*;

    pub fn init_orderbook(ctx: Context<InitOrderBook>, market_id: u64) -> Result<()> {
        // Vulnerable: calls `load_mut()` instead of `load_init()` on an `#[account(init, ...)]`
        // zero-copy `AccountLoader`, failing discriminator initialization invariants.
        let mut book = ctx.accounts.orderbook.load_mut()?;
        book.authority = ctx.accounts.authority.key();
        book.market_id = market_id;
        book.total_orders = 0;
        Ok(())
    }
}

#[derive(Accounts)]
pub struct InitOrderBook<'info> {
    #[account(
        init,
        payer = authority,
        space = 8 + std::mem::size_of::<OrderBook>()
    )]
    pub orderbook: AccountLoader<'info, OrderBook>,
    #[account(mut)]
    pub authority: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[account(zero_copy)]
#[repr(C)]
pub struct OrderBook {
    pub authority: Pubkey,
    pub market_id: u64,
    pub total_orders: u64,
}
