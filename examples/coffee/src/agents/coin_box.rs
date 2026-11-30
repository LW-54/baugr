//! `CoinBox` — owns private `cents` balance and dynamically offers `+credit(cents)`.

use crate::adapter::DirKind;
use crate::agents::{CoffeeDirectional, CoffeeMedium};
use crate::domain::{CoffeeAgent, CoffeeBody};

#[derive(Debug, Clone, Default)]
pub struct CoinBox {
    cents: u32,
    published_credit: Option<u32>,
    seen_coins: usize,
    seen_deducts: usize,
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
            cents: 0,
            published_credit: None,
            seen_coins: 0,
            seen_deducts: 0,
        }
    }

    fn publish_credit(&mut self, medium: &mut CoffeeMedium) {
        if self.published_credit == Some(self.cents) {
            return;
        }
        medium.withdraw_where(&CoffeeAgent::CoinBox, |d| {
            matches!(d.body, CoffeeBody::Credit { .. })
        });
        medium.emit(
            &CoffeeAgent::CoinBox,
            CoffeeDirectional {
                source: CoffeeAgent::CoinBox,
                kind: DirKind::Offer,
                body: CoffeeBody::Credit { cents: self.cents },
                cond: None,
                target: vec![CoffeeAgent::Dispenser],
                scope: vec![
                    CoffeeAgent::CoinBox,
                    CoffeeAgent::Dispenser,
                    CoffeeAgent::Display,
                ],
            },
        );
        self.published_credit = Some(self.cents);
    }

    pub fn tick(&mut self, medium: &mut CoffeeMedium) {
        let fragments = medium.observe_fragments(&CoffeeAgent::CoinBox);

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
            for cents in coin_events.iter().skip(self.seen_coins) {
                self.cents = self.cents.saturating_add(*cents);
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
            for cents in deduct_events.iter().skip(self.seen_deducts) {
                self.cents = self.cents.saturating_sub(*cents);
            }
            self.seen_deducts = deduct_events.len();
            medium.record_act(&CoffeeAgent::CoinBox);
        }

        self.publish_credit(medium);
    }
}
