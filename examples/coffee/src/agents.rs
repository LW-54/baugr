//! The six autonomous Promise Theory agents of the Coffee Machine.
//!
//! Strict black-box discipline:
//!   - Every agent owns ONLY its own private state (`&mut self`).
//!   - Every agent reads ONLY `medium.observe_fragments(self_id)` (never inspects another agent!).
//!   - Every agent emits/withdraws ONLY directionals with `source = self_id`.

use crate::adapter::{DirKind, Directional, ScopedMedium};
use crate::domain::{CoffeeAgent, CoffeeBody, CoffeeCond, Drink};

pub type CoffeeDirectional = Directional<CoffeeAgent, CoffeeBody, CoffeeCond>;
pub type CoffeeMedium = ScopedMedium<CoffeeAgent, CoffeeBody, CoffeeCond>;

/// User commands decoded by the `Stdin` boundary agent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UserCommand {
    InsertCoin(u32),
    Order(Drink),
    Restock,
    Help,
    Quit,
}

/// Tiny deterministic xorshift64 PRNG (zero external crates!) owned privately by `Restocker`.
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

    /// Returns a pseudo-random stock count in `[1, 3]`.
    fn next_stock_qty(&mut self) -> u8 {
        let rem = self.next_u64() % 3;
        match rem {
            0 => 1,
            1 => 2,
            _ => 3,
        }
    }
}

// ============================================================================
// 1. Restocker — randomly stocks Dispenser via `!stock` impositions
// ============================================================================

#[derive(Debug, Clone)]
pub struct Restocker {
    rng: PrivateRng,
    initialized: bool,
    processed_reqs: usize,
}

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
        // Withdraw previous stock impositions before issuing fresh ones.
        medium.withdraw_where(&CoffeeAgent::Restocker, |d| {
            matches!(d.body, CoffeeBody::Stock { .. })
        });
        for drink in Drink::ALL {
            let qty = self.rng.next_stock_qty();
            medium.emit(
                CoffeeAgent::Restocker,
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
            medium.record_act(CoffeeAgent::Restocker);
            self.impose_random_stock(medium);
        }
    }
}

// ============================================================================
// 2. CoinBox — tracks private cents, dynamically offers `+credit(cents)`
// ============================================================================

#[derive(Debug, Clone)]
pub struct CoinBox {
    cents: u32,
    published_credit: Option<u32>,
    seen_coins: usize,
    seen_deducts: usize,
}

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
            CoffeeAgent::CoinBox,
            CoffeeDirectional {
                source: CoffeeAgent::CoinBox,
                kind: DirKind::Offer,
                body: CoffeeBody::Credit { cents: self.cents },
                cond: None,
                target: vec![CoffeeAgent::Dispenser],
                // Display is strictly in `scope \ target` (passive observer, cannot bind!)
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
            medium.record_act(CoffeeAgent::CoinBox);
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
            medium.record_act(CoffeeAgent::CoinBox);
        }

        self.publish_credit(medium);
    }
}

// ============================================================================
// 3. Dispenser — private stock, conditional `+drink | credit`, withdraws on 0!
// ============================================================================

#[derive(Debug, Clone)]
pub struct Dispenser {
    stock: [u8; 3],
    declared_credit_accept: bool,
    offered_drinks: [bool; 3],
    applied_stocks: Vec<(Drink, u8)>,
    seen_orders: usize,
}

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
            // Display sits in `scope \ target` to render live menu availability!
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
                medium.emit(CoffeeAgent::Dispenser, Self::drink_offer_dir(drink));
                self.set_offered(drink, true);
            } else if !in_stock && offered {
                // Dynamic withdrawal the instant stock hits zero!
                medium.withdraw(CoffeeAgent::Dispenser, &Self::drink_offer_dir(drink));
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
                    medium.record_act(CoffeeAgent::Dispenser);
                    medium.emit(
                        CoffeeAgent::Dispenser,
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
                        CoffeeAgent::Dispenser,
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
                CoffeeAgent::Dispenser,
                CoffeeDirectional {
                    source: CoffeeAgent::Dispenser,
                    kind: DirKind::Accept,
                    body: CoffeeBody::Credit { cents: 0 },
                    cond: None,
                    target: vec![CoffeeAgent::CoinBox],
                    // Stdin & Display in scope -> Burgess Complete Information!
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

        // 1. Voluntarily assess & accept `!stock` impositions from Restocker.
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
            medium.record_act(CoffeeAgent::Dispenser);
        }

        // 2. Assess current offered credit from CoinBox.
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

        // 3. Process voluntary `-drink` acceptances from Stdin.
        self.process_orders(&fragments, available_credit, medium);
        self.sync_drink_offers(medium);
    }
}

// ============================================================================
// 4. Display — passive observer in `scope \ target`, renders ASCII art
// ============================================================================

#[derive(Debug, Clone)]
pub struct Display {
    frame_seq: u64,
    last_rendered: String,
}

impl Display {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            frame_seq: 0,
            last_rendered: String::new(),
        }
    }

    #[must_use]
    pub fn latest_ascii(&self) -> &str {
        &self.last_rendered
    }

    pub fn tick(&mut self, medium: &mut CoffeeMedium) {
        let fragments = medium.observe_fragments(&CoffeeAgent::Display);

        let mut credit_cents: u32 = 0;
        let mut available = [false; 3];
        let mut last_vended: Option<Drink> = None;

        for d in &fragments {
            if d.kind == DirKind::Offer {
                match d.body {
                    CoffeeBody::Credit { cents } if d.source == CoffeeAgent::CoinBox => {
                        credit_cents = cents;
                    }
                    CoffeeBody::DrinkOffer(drink) if d.source == CoffeeAgent::Dispenser => {
                        if let Some(slot) = available.get_mut(drink.index()) {
                            *slot = true;
                        }
                    }
                    CoffeeBody::Vended(drink) if d.source == CoffeeAgent::Dispenser => {
                        last_vended = Some(drink);
                    }
                    _ => {}
                }
            }
        }

        let ascii = render_coffee_machine_ascii(credit_cents, available, last_vended);
        if ascii != self.last_rendered {
            self.last_rendered = ascii;
            self.frame_seq = self.frame_seq.saturating_add(1);
            medium.withdraw_where(&CoffeeAgent::Display, |d| {
                matches!(d.body, CoffeeBody::Frame { .. })
            });
            medium.emit(
                CoffeeAgent::Display,
                CoffeeDirectional {
                    source: CoffeeAgent::Display,
                    kind: DirKind::Offer,
                    body: CoffeeBody::Frame {
                        seq: self.frame_seq,
                    },
                    cond: None,
                    target: vec![CoffeeAgent::Stdout],
                    scope: vec![CoffeeAgent::Display, CoffeeAgent::Stdout],
                },
            );
        }
    }
}

fn render_coffee_machine_ascii(
    credit_cents: u32,
    available: [bool; 3],
    last_vended: Option<Drink>,
) -> String {
    let dollars = credit_cents / 100;
    let rem_cents = credit_cents % 100;
    let status = |drink: Drink| -> &'static str {
        if available.get(drink.index()).copied().unwrap_or(false) {
            "READY   "
        } else {
            "SOLD OUT"
        }
    };
    let credit_str = format!("${dollars}.{rem_cents:02}");
    let (cup_line1, cup_line2, cup_line3, banner) = match last_vended {
        Some(drink) => (
            "      ( (     ",
            "    .------.  ",
            "    |~~~~~~|] ",
            format!("Served hot {}!", drink.name()),
        ),
        None => (
            "              ",
            "    .------.  ",
            "    |      |] ",
            "Insert coin & pick a drink.".to_string(),
        ),
    };

    format!(
        "\
+-------------------------------------------+
|       BAUGR AUTONOMOUS COFFEE BAR         |
+-------------------------------------------+
|  CREDIT: {credit_str:<32} |
|  [1] Espresso  ($1.00)  [{esp}]        |
|  [2] Latte     ($1.50)  [{lat}]        |
|  [3] Cocoa     ($1.20)  [{coc}]        |
+----------------------+--------------------+
|    ______________    |  Commands:         |
|   |  __________  |   |   c [amt]  coin    |
|   | |__________| |   |   1/2/3    order   |
|   |     ||       |   |   r        restock |
|   |{cup1}|   |   q        quit    |
|   |{cup2}|   |                    |
|   |{cup3}|   |                    |
|   |____'----'____|   |                    |
+----------------------+--------------------+
|  {banner:<40} |
+-------------------------------------------+",
        esp = status(Drink::Espresso),
        lat = status(Drink::Latte),
        coc = status(Drink::Cocoa),
        cup1 = cup_line1,
        cup2 = cup_line2,
        cup3 = cup_line3,
    )
}

// ============================================================================
// 5. Stdin — autonomous input agent translating commands to directionals
// ============================================================================

#[derive(Debug, Clone, Default)]
pub struct StdinAgent {
    commands_handled: u64,
}

impl StdinAgent {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            commands_handled: 0,
        }
    }

    pub fn handle_command(&mut self, cmd: UserCommand, medium: &mut CoffeeMedium) {
        self.commands_handled = self.commands_handled.saturating_add(1);
        let _visible = medium.observe_fragments(&CoffeeAgent::Stdin);
        match cmd {
            UserCommand::InsertCoin(cents) => {
                medium.emit(
                    CoffeeAgent::Stdin,
                    CoffeeDirectional {
                        source: CoffeeAgent::Stdin,
                        kind: DirKind::Impose,
                        body: CoffeeBody::Coin { cents },
                        cond: None,
                        target: vec![CoffeeAgent::CoinBox],
                        scope: vec![CoffeeAgent::Stdin, CoffeeAgent::CoinBox],
                    },
                );
            }
            UserCommand::Order(drink) => {
                medium.emit(
                    CoffeeAgent::Stdin,
                    CoffeeDirectional {
                        source: CoffeeAgent::Stdin,
                        kind: DirKind::Accept,
                        body: CoffeeBody::DrinkOffer(drink),
                        cond: None,
                        target: vec![CoffeeAgent::Dispenser],
                        scope: vec![
                            CoffeeAgent::Stdin,
                            CoffeeAgent::Dispenser,
                            CoffeeAgent::Display,
                        ],
                    },
                );
            }
            UserCommand::Restock => {
                medium.emit(
                    CoffeeAgent::Stdin,
                    CoffeeDirectional {
                        source: CoffeeAgent::Stdin,
                        kind: DirKind::Impose,
                        body: CoffeeBody::RestockReq,
                        cond: None,
                        target: vec![CoffeeAgent::Restocker],
                        scope: vec![CoffeeAgent::Stdin, CoffeeAgent::Restocker],
                    },
                );
            }
            UserCommand::Help | UserCommand::Quit => {
                medium.record_act(CoffeeAgent::Stdin);
            }
        }
    }
}

// ============================================================================
// 6. Stdout — autonomous output agent accepting `-frame` & `-vended`
// ============================================================================

#[derive(Debug, Clone)]
pub struct StdoutAgent {
    declared_accepts: bool,
    last_frame_seq: u64,
}

impl StdoutAgent {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            declared_accepts: false,
            last_frame_seq: 0,
        }
    }

    /// Observes active `+frame` promises and returns `true` when a new frame should be printed.
    pub fn tick(&mut self, medium: &mut CoffeeMedium) -> bool {
        if !self.declared_accepts {
            self.declared_accepts = true;
            medium.emit(
                CoffeeAgent::Stdout,
                CoffeeDirectional {
                    source: CoffeeAgent::Stdout,
                    kind: DirKind::Accept,
                    body: CoffeeBody::Frame { seq: 0 },
                    cond: None,
                    target: vec![CoffeeAgent::Display],
                    scope: vec![CoffeeAgent::Stdout, CoffeeAgent::Display],
                },
            );
            medium.emit(
                CoffeeAgent::Stdout,
                CoffeeDirectional {
                    source: CoffeeAgent::Stdout,
                    kind: DirKind::Accept,
                    body: CoffeeBody::Vended(Drink::Espresso),
                    cond: None,
                    target: vec![CoffeeAgent::Dispenser],
                    scope: vec![CoffeeAgent::Stdout, CoffeeAgent::Dispenser],
                },
            );
        }

        let fragments = medium.observe_fragments(&CoffeeAgent::Stdout);
        let mut latest_seq = self.last_frame_seq;
        for d in &fragments {
            if d.kind == DirKind::Offer
                && d.source == CoffeeAgent::Display
                && d.target.contains(&CoffeeAgent::Stdout)
                && let CoffeeBody::Frame { seq } = d.body
                && seq > latest_seq
            {
                latest_seq = seq;
            }
        }

        if latest_seq > self.last_frame_seq {
            self.last_frame_seq = latest_seq;
            medium.record_act(CoffeeAgent::Stdout);
            true
        } else {
            false
        }
    }
}
