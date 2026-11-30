//! `Restocker` — randomly stocks `Dispenser` via `!stock` impositions.

use crate::adapter::DirKind;
use crate::agents::{CoffeeDirectional, CoffeeMedium};
use crate::domain::{CoffeeAgent, CoffeeBody, Drink};

#[derive(Debug, Clone)]
struct PrivateRng(u64);

impl PrivateRng {
    const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_stock_qty(&mut self) -> u8 {
        match self.next_u64() % 3 {
            0 => 1,
            1 => 2,
            _ => 3,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Restocker {
    rng: PrivateRng,
    initialized: bool,
    processed_reqs: usize,
}

#[baugr_macros::agent(
    id = CoffeeAgent::Restocker,
    module = "Restocker",
    pkg = "Coffee",
    types = (CoffeeAgent, CoffeeBody, CoffeeCond),
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
impl Restocker {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self {
            rng: PrivateRng::new(seed),
            initialized: false,
            processed_reqs: 0,
        }
    }

    fn impose_random_stock(&mut self, medium: &mut CoffeeMedium) {
        medium.withdraw_where(&CoffeeAgent::Restocker, |d| {
            matches!(d.body, CoffeeBody::Stock { .. })
        });
        for drink in Drink::ALL {
            let qty = self.rng.next_stock_qty();
            medium.emit(
                &CoffeeAgent::Restocker,
                CoffeeDirectional {
                    source: CoffeeAgent::Restocker,
                    kind: DirKind::Impose,
                    body: CoffeeBody::Stock { drink, qty },
                    cond: None,
                    target: vec![CoffeeAgent::Dispenser],
                    scope: vec![CoffeeAgent::Restocker, CoffeeAgent::Dispenser],
                },
            );
        }
    }

    pub fn tick(&mut self, medium: &mut CoffeeMedium) {
        if !self.initialized {
            self.initialized = true;
            self.impose_random_stock(medium);
            return;
        }
        let fragments = medium.observe_fragments(&CoffeeAgent::Restocker);
        let req_count = fragments
            .iter()
            .filter(|d| {
                d.kind == DirKind::Impose
                    && d.target.contains(&CoffeeAgent::Restocker)
                    && matches!(d.body, CoffeeBody::RestockReq)
            })
            .count();
        if req_count > self.processed_reqs {
            self.processed_reqs = req_count;
            medium.record_act(&CoffeeAgent::Restocker);
            self.impose_random_stock(medium);
        }
    }
}
