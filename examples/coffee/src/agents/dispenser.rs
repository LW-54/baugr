//! `Dispenser` — private stock, conditional `+drink | creditRequired`, dynamically withdraws on 0.

use crate::adapter::DirKind;
use crate::agents::{CoffeeDirectional, CoffeeMedium};
use crate::domain::{CoffeeAgent, CoffeeBody, CoffeeCond, Drink};

#[derive(Debug, Clone, Default)]
pub struct Dispenser {
    stock: [u8; 3],
    declared_credit_accept: bool,
    offered_drinks: [bool; 3],
    applied_stocks: Vec<(Drink, u8)>,
    seen_orders: usize,
}

#[baugr_macros::agent(
    id = CoffeeAgent::Dispenser,
    module = "Dispenser",
    pkg = "Coffee",
    types = (CoffeeAgent, CoffeeBody, CoffeeCond),
    compat = coffeeCompat,
    satisfies = coffeeSatisfies
)]
impl Dispenser {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            stock: [0, 0, 0],
            declared_credit_accept: false,
            offered_drinks: [false, false, false],
            applied_stocks: Vec::new(),
            seen_orders: 0,
        }
    }

    fn get_stock(&self, drink: Drink) -> u8 {
        self.stock.get(drink.index()).copied().unwrap_or(0)
    }

    fn set_stock(&mut self, drink: Drink, val: u8) {
        if let Some(slot) = self.stock.get_mut(drink.index()) {
            *slot = val;
        }
    }

    fn is_offered(&self, drink: Drink) -> bool {
        self.offered_drinks
            .get(drink.index())
            .copied()
            .unwrap_or(false)
    }

    fn set_offered(&mut self, drink: Drink, val: bool) {
        if let Some(slot) = self.offered_drinks.get_mut(drink.index()) {
            *slot = val;
        }
    }

    fn drink_offer_dir(drink: Drink) -> CoffeeDirectional {
        CoffeeDirectional {
            source: CoffeeAgent::Dispenser,
            kind: DirKind::Offer,
            body: CoffeeBody::DrinkOffer(drink),
            cond: Some(CoffeeCond::CreditRequired),
            target: vec![CoffeeAgent::Stdin],
            scope: vec![
                CoffeeAgent::Dispenser,
                CoffeeAgent::Stdin,
                CoffeeAgent::Display,
            ],
        }
    }

    fn sync_drink_offers(&mut self, medium: &mut CoffeeMedium) {
        for drink in Drink::ALL {
            let in_stock = self.get_stock(drink) > 0;
            let offered = self.is_offered(drink);
            if in_stock && !offered {
                medium.emit(&CoffeeAgent::Dispenser, Self::drink_offer_dir(drink));
                self.set_offered(drink, true);
            } else if !in_stock && offered {
                medium.withdraw(&CoffeeAgent::Dispenser, &Self::drink_offer_dir(drink));
                self.set_offered(drink, false);
            }
        }
    }

    fn process_orders(
        &mut self,
        fragments: &[CoffeeDirectional],
        mut available_credit: u32,
        medium: &mut CoffeeMedium,
    ) {
        let orders: Vec<Drink> = fragments
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::DrinkOffer(drink)
                    if d.kind == DirKind::Accept && d.target.contains(&CoffeeAgent::Dispenser) =>
                {
                    Some(drink)
                }
                _ => None,
            })
            .collect();

        if orders.len() > self.seen_orders {
            for &drink in orders.iter().skip(self.seen_orders) {
                let stock = self.get_stock(drink);
                let price = drink.price_cents();
                if stock > 0 && available_credit >= price {
                    self.set_stock(drink, stock.saturating_sub(1));
                    available_credit = available_credit.saturating_sub(price);
                    medium.record_act(&CoffeeAgent::Dispenser);
                    medium.emit(
                        &CoffeeAgent::Dispenser,
                        CoffeeDirectional {
                            source: CoffeeAgent::Dispenser,
                            kind: DirKind::Impose,
                            body: CoffeeBody::Deduct { cents: price },
                            cond: None,
                            target: vec![CoffeeAgent::CoinBox],
                            scope: vec![CoffeeAgent::Dispenser, CoffeeAgent::CoinBox],
                        },
                    );
                    medium.emit(
                        &CoffeeAgent::Dispenser,
                        CoffeeDirectional {
                            source: CoffeeAgent::Dispenser,
                            kind: DirKind::Offer,
                            body: CoffeeBody::Vended(drink),
                            cond: None,
                            target: vec![CoffeeAgent::Stdout],
                            scope: vec![
                                CoffeeAgent::Dispenser,
                                CoffeeAgent::Stdout,
                                CoffeeAgent::Display,
                            ],
                        },
                    );
                }
            }
            self.seen_orders = orders.len();
        }
    }

    pub fn tick(&mut self, medium: &mut CoffeeMedium) {
        if !self.declared_credit_accept {
            self.declared_credit_accept = true;
            medium.emit(
                &CoffeeAgent::Dispenser,
                CoffeeDirectional {
                    source: CoffeeAgent::Dispenser,
                    kind: DirKind::Accept,
                    body: CoffeeBody::Credit { cents: 0 },
                    cond: None,
                    target: vec![CoffeeAgent::CoinBox],
                    scope: vec![
                        CoffeeAgent::Dispenser,
                        CoffeeAgent::CoinBox,
                        CoffeeAgent::Stdin,
                        CoffeeAgent::Display,
                    ],
                },
            );
        }

        let fragments = medium.observe_fragments(&CoffeeAgent::Dispenser);

        let current_stocks: Vec<(Drink, u8)> = fragments
            .iter()
            .filter_map(|d| match d.body {
                CoffeeBody::Stock { drink, qty }
                    if d.kind == DirKind::Impose && d.target.contains(&CoffeeAgent::Dispenser) =>
                {
                    Some((drink, qty))
                }
                _ => None,
            })
            .collect();

        if current_stocks != self.applied_stocks && !current_stocks.is_empty() {
            for &(drink, qty) in &current_stocks {
                let updated = self.get_stock(drink).saturating_add(qty);
                self.set_stock(drink, updated);
            }
            self.applied_stocks = current_stocks;
            medium.record_act(&CoffeeAgent::Dispenser);
        }

        let mut available_credit: u32 = 0;
        for d in &fragments {
            if d.kind == DirKind::Offer
                && d.source == CoffeeAgent::CoinBox
                && d.target.contains(&CoffeeAgent::Dispenser)
                && let CoffeeBody::Credit { cents } = d.body
            {
                available_credit = cents;
            }
        }

        self.process_orders(&fragments, available_credit, medium);
        self.sync_drink_offers(medium);
    }
}
