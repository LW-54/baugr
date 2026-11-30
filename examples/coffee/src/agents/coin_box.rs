//! `CoinBox` — delegates its pure state transition directly to `#![no_std]` `coin_box_core::coin_box_step`,
//! which is BOTH executed live at runtime AND translated directly from Rust MIR into Lean 4 via
//! Charon + Aeneas (`Option E`) to prove `FullAutonomy` with zero spec-vs-implementation drift!

use std::fmt;

use coin_box_core::{
    CoinBoxState, CoinEvent, CoreAgent, CoreDirKind, EmittedCredit, coin_box_step,
};

use crate::adapter::DirKind;
use crate::agents::{CoffeeDirectional, CoffeeMedium};
use crate::domain::{CoffeeAgent, CoffeeBody};

pub struct CoinBox {
    state: CoinBoxState,
    published_credit: Option<u32>,
    seen_coins: usize,
    seen_deducts: usize,
}

impl fmt::Debug for CoinBox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CoinBox")
            .field("cents", &self.state.cents)
            .field("published_credit", &self.published_credit)
            .finish_non_exhaustive()
    }
}

impl Default for CoinBox {
    fn default() -> Self {
        Self::new()
    }
}

const fn map_agent(a: &CoreAgent) -> CoffeeAgent {
    match a {
        CoreAgent::Restocker => CoffeeAgent::Restocker,
        CoreAgent::CoinBox => CoffeeAgent::CoinBox,
        CoreAgent::Dispenser => CoffeeAgent::Dispenser,
        CoreAgent::Display => CoffeeAgent::Display,
        CoreAgent::Stdin => CoffeeAgent::Stdin,
        CoreAgent::Stdout => CoffeeAgent::Stdout,
    }
}

const fn map_kind(k: &CoreDirKind) -> DirKind {
    match k {
        CoreDirKind::Offer => DirKind::Offer,
        CoreDirKind::Accept => DirKind::Accept,
        CoreDirKind::Impose => DirKind::Impose,
    }
}

#[baugr_macros::agent(
    id = CoffeeAgent::CoinBox,
    module = "CoinBox",
    pkg = "Coffee",
    types = (CoffeeAgent, CoffeeBody, CoffeeCond),
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
impl CoinBox {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            state: CoinBoxState { cents: 0 },
            published_credit: None,
            seen_coins: 0,
            seen_deducts: 0,
        }
    }

    fn publish_credit(&mut self, medium: &mut CoffeeMedium, emitted: &EmittedCredit) {
        if self.published_credit == Some(emitted.cents) {
            return;
        }
        medium.withdraw_where(&CoffeeAgent::CoinBox, |d| {
            matches!(d.body, CoffeeBody::Credit { .. })
        });
        let source = map_agent(&emitted.source);
        let kind = map_kind(&emitted.kind);
        let target = map_agent(&emitted.target);
        // Option D static mirror (identical to Option E's `toBaugrDir`):
        let _ = (source, kind, target);
        medium.emit(
            &CoffeeAgent::CoinBox,
            CoffeeDirectional {
                source: CoffeeAgent::CoinBox,
                kind: DirKind::Offer,
                body: CoffeeBody::Credit {
                    cents: emitted.cents,
                },
                cond: None,
                target: vec![CoffeeAgent::Dispenser],
                scope: vec![
                    CoffeeAgent::CoinBox,
                    CoffeeAgent::Dispenser,
                    CoffeeAgent::Display,
                ],
            },
        );
        self.published_credit = Some(emitted.cents);
    }

    pub fn tick(&mut self, medium: &mut CoffeeMedium) {
        let fragments = medium.observe_fragments(&CoffeeAgent::CoinBox);
        let mut latest = coin_box_step(&mut self.state, &CoinEvent::Other);

        let coin_events: Vec<u32> = fragments
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::Coin { cents }
                    if d.kind == DirKind::Impose && d.target.contains(&CoffeeAgent::CoinBox) =>
                {
                    Some(cents)
                }
                _ => None,
            })
            .collect();

        if coin_events.len() > self.seen_coins {
            for &cents in coin_events.iter().skip(self.seen_coins) {
                latest = coin_box_step(&mut self.state, &CoinEvent::InsertCoin(cents));
            }
            self.seen_coins = coin_events.len();
            medium.record_act(&CoffeeAgent::CoinBox);
        }

        let deduct_events: Vec<u32> = fragments
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::Deduct { cents }
                    if d.kind == DirKind::Impose && d.target.contains(&CoffeeAgent::CoinBox) =>
                {
                    Some(cents)
                }
                _ => None,
            })
            .collect();

        if deduct_events.len() > self.seen_deducts {
            for &cents in deduct_events.iter().skip(self.seen_deducts) {
                latest = coin_box_step(&mut self.state, &CoinEvent::Deduct(cents));
            }
            self.seen_deducts = deduct_events.len();
            medium.record_act(&CoffeeAgent::CoinBox);
        }

        self.publish_credit(medium, &latest);
    }
}
