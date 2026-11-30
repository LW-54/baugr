//! Implementation 2 Core (`coffee-aeneas-core`): ALL FOUR pure autonomous agents
//! (`Restocker`, `CoinBox`, `Dispenser`, `Display`) in ONE clean `#![no_std]` Rust file!
//!
//! Zero external crates, zero `std::io`, zero `unsafe`, zero panics.
//! Executed directly by `v2-aeneas/cli` at runtime AND translated from `rustc` MIR into
//! Lean 4 by Charon + Aeneas to prove totality, exact stock/balance accounting, no-free-drinks,
//! dynamic withdrawal equivalence, and 6-layer `FullAutonomy` for ALL 4 agents!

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

pub enum CoreDrink {
    Espresso,
    Latte,
    Cocoa,
}

#[must_use]
pub const fn drink_price(d: &CoreDrink) -> u32 {
    match d {
        CoreDrink::Espresso => 100,
        CoreDrink::Latte => 150,
        CoreDrink::Cocoa => 120,
    }
}

// ============================================================================
// 1. Restocker Core (pseudo-random stock strictly in [1, 3])
// ============================================================================

pub struct RestockerState {
    pub seed: u64,
}

pub struct RestockBatch {
    pub source: CoreAgent,
    pub kind: CoreDirKind,
    pub target: CoreAgent,
    pub esp_qty: u8,
    pub lat_qty: u8,
    pub coc_qty: u8,
}

fn next_seed(s: u64) -> u64 {
    let mut x = if s == 0 { 0x9E37_79B9_7F4A_7C15 } else { s };
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    x
}

fn qty_from_seed(s: u64) -> u8 {
    match s % 3 {
        0 => 1,
        1 => 2,
        _ => 3,
    }
}

#[must_use]
pub fn restocker_step(state: &mut RestockerState) -> RestockBatch {
    let s1 = next_seed(state.seed);
    let s2 = next_seed(s1);
    let s3 = next_seed(s2);
    state.seed = s3;
    RestockBatch {
        source: CoreAgent::Restocker,
        kind: CoreDirKind::Impose,
        target: CoreAgent::Dispenser,
        esp_qty: qty_from_seed(s1),
        lat_qty: qty_from_seed(s2),
        coc_qty: qty_from_seed(s3),
    }
}

// ============================================================================
// 2. CoinBox Core (overflow-safe saturating u32 credit balance)
// ============================================================================

pub enum CoinEvent {
    InsertCoin(u32),
    Deduct(u32),
    Noop,
}

pub struct CoinBoxState {
    pub cents: u32,
}

pub struct CreditOffer {
    pub source: CoreAgent,
    pub kind: CoreDirKind,
    pub cents: u32,
    pub target: CoreAgent,
}

#[must_use]
pub fn coin_box_step(state: &mut CoinBoxState, ev: &CoinEvent) -> CreditOffer {
    match *ev {
        CoinEvent::InsertCoin(amt) => {
            state.cents = state.cents.saturating_add(amt);
        }
        CoinEvent::Deduct(amt) => {
            state.cents = state.cents.saturating_sub(amt);
        }
        CoinEvent::Noop => {}
    }
    CreditOffer {
        source: CoreAgent::CoinBox,
        kind: CoreDirKind::Offer,
        cents: state.cents,
        target: CoreAgent::Dispenser,
    }
}

// ============================================================================
// 3. Dispenser Core (exact stock conservation + no free drinks + dynamic offer)
// ============================================================================

pub struct DispenserState {
    pub esp: u8,
    pub lat: u8,
    pub coc: u8,
}

pub struct DrinkOffers {
    pub esp: bool,
    pub lat: bool,
    pub coc: bool,
}

pub struct VendOutcome {
    pub source: CoreAgent,
    pub vended: bool,
    pub charged_cents: u32,
    pub offers: DrinkOffers,
}

#[must_use]
pub const fn stock_of(st: &DispenserState, d: &CoreDrink) -> u8 {
    match d {
        CoreDrink::Espresso => st.esp,
        CoreDrink::Latte => st.lat,
        CoreDrink::Cocoa => st.coc,
    }
}

#[must_use]
pub const fn offers_drink(st: &DispenserState, d: &CoreDrink) -> bool {
    stock_of(st, d) > 0
}

pub fn dispenser_restock(st: &mut DispenserState, batch: &RestockBatch) {
    st.esp = st.esp.saturating_add(batch.esp_qty);
    st.lat = st.lat.saturating_add(batch.lat_qty);
    st.coc = st.coc.saturating_add(batch.coc_qty);
}

#[must_use]
pub fn dispenser_vend(st: &mut DispenserState, credit: u32, drink: &CoreDrink) -> VendOutcome {
    let price = drink_price(drink);
    let mut vended = false;
    let mut charged = 0_u32;

    if credit >= price {
        match drink {
            CoreDrink::Espresso => {
                if st.esp > 0 {
                    st.esp = st.esp.saturating_sub(1);
                    vended = true;
                    charged = price;
                }
            }
            CoreDrink::Latte => {
                if st.lat > 0 {
                    st.lat = st.lat.saturating_sub(1);
                    vended = true;
                    charged = price;
                }
            }
            CoreDrink::Cocoa => {
                if st.coc > 0 {
                    st.coc = st.coc.saturating_sub(1);
                    vended = true;
                    charged = price;
                }
            }
        }
    }

    VendOutcome {
        source: CoreAgent::Dispenser,
        vended,
        charged_cents: charged,
        offers: DrinkOffers {
            esp: st.esp > 0,
            lat: st.lat > 0,
            coc: st.coc > 0,
        },
    }
}

// ============================================================================
// 4. Display Core (pure passive observer targeting ONLY Stdout)
// ============================================================================

pub struct DisplayState {
    pub seq: u64,
}

pub struct FrameOffer {
    pub source: CoreAgent,
    pub kind: CoreDirKind,
    pub target: CoreAgent,
    pub seq: u64,
}

#[must_use]
pub fn display_step(st: &mut DisplayState) -> FrameOffer {
    st.seq = st.seq.saturating_add(1);
    FrameOffer {
        source: CoreAgent::Display,
        kind: CoreDirKind::Offer,
        target: CoreAgent::Stdout,
        seq: st.seq,
    }
}
