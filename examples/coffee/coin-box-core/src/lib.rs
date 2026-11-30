//! Pure `#![no_std]` state-machine core of `CoinBox`.
//!
//! Zero external crates, zero `std::io`, zero `unsafe`, zero panics.
//! Executed directly at runtime by `coffee::agents::coin_box::CoinBox` AND translated
//! directly from `rustc` MIR into Lean 4 by Charon + Aeneas (`Option E`) to prove
//! `rust_coin_box_step_adheres` and 6-layer `Baugr.FullAutonomy` with zero drift!

#![no_std]

pub enum CoreAgent {
    Restocker,
    CoinBox,
    Dispenser,
    Display,
    Stdin,
    Stdout,
}

pub enum CoreDirKind {
    Offer,
    Accept,
    Impose,
}

pub enum CoinEvent {
    InsertCoin(u32),
    Deduct(u32),
    Other,
}

pub struct CoinBoxState {
    pub cents: u32,
}

pub struct EmittedCredit {
    pub source: CoreAgent,
    pub kind: CoreDirKind,
    pub cents: u32,
    pub target: CoreAgent,
}

/// Pure autonomous step of `CoinBox`: updates private `state.cents` with saturating
/// overflow-safe arithmetic and returns the `+credit(cents)` offer to `Dispenser`.
#[must_use]
pub fn coin_box_step(state: &mut CoinBoxState, ev: &CoinEvent) -> EmittedCredit {
    match *ev {
        CoinEvent::InsertCoin(amt) => {
            state.cents = state.cents.saturating_add(amt);
        }
        CoinEvent::Deduct(amt) => {
            state.cents = state.cents.saturating_sub(amt);
        }
        CoinEvent::Other => {}
    }

    EmittedCredit {
        source: CoreAgent::CoinBox,
        kind: CoreDirKind::Offer,
        cents: state.cents,
        target: CoreAgent::Dispenser,
    }
}
