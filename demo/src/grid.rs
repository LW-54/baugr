//! Autonomous Hospital Microgrid domain model (`baugr` v0.8.0).
//!
//! Zero GPUI imports — this module defines purely autonomous agents and independent
//! `Promise<Agent, B, bool>` constructors. `Agent::UiConsole` is treated identically
//! to any other peer agent: grid agents never depend on the UI unless they voluntarily
//! declare a `-` acceptance promise targeting `Agent::UiConsole`.

use std::collections::{BTreeMap, BTreeSet};

use baugr::{
    ContainmentError, Observed, Polarity, Promise, PromiseGraph, PromiseHandle, PromiseId,
    PromiseRef, Resolved,
};

// ============================================================================
// Typed Agents (proving Baugr works with any `Ord + Clone` type, not just &str)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Agent {
    Alice,
    Bob,
    Mains,
    Aux,
    BankEast,
    EastCell1,
    EastCell2,
    EastCell3,
    BankWest,
    WestCell1,
    Hospital,
    Clinic,
    Lab,
    DcSensor,
    Factory,
    SiteAuditor,
    UiConsole,
}

impl Agent {
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Alice => "alice",
            Self::Bob => "bob",
            Self::Mains => "mains",
            Self::Aux => "aux_bus",
            Self::BankEast => "bank_east",
            Self::EastCell1 => "east_cell1",
            Self::EastCell2 => "east_cell2",
            Self::EastCell3 => "east_cell3",
            Self::BankWest => "bank_west",
            Self::WestCell1 => "west_cell1",
            Self::Hospital => "hospital",
            Self::Clinic => "clinic",
            Self::Lab => "lab",
            Self::DcSensor => "dc_sensor",
            Self::Factory => "factory",
            Self::SiteAuditor => "site_auditor",
            Self::UiConsole => "ui_console",
        }
    }
}

/// Progressive scenario scope so early tutorial steps build genuinely tiny `PromiseGraph`s
/// and compose step-by-step into the full hospital microgrid.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ScenarioScope {
    Step01Atom,
    Step02Bilateral,
    Step03UiAgent,
    Step04Subjective,
    Step05Conditional,
    Step06Opaque,
    Step07Scope,
    #[default]
    FullMicrogrid,
}

// ============================================================================
// Stable Logical Keys (UI selection survives snapshot graph rebuilds)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PromiseKey {
    // Atomic Step 01–02 promises (Alice & Bob)
    AliceOffer,
    BobAccept,

    // UI Agent's own outgoing `+` proposals (built in `ui_agent.rs` and merged!)
    UiShedHospital,
    UiClinicStrict,
    UiBankReserve,

    // Upstream power supplies
    MainsSupply,
    AuxSupply,

    // Bank East interior cells & surface promises
    EastCell1Power,
    EastCell2Power,
    EastCell3Power,
    EastSenseMains,
    EastRecvReqs,
    EastAcceptUi,
    EastGrantHospital,
    EastGrantClinic,
    EastGrantLab,
    EastGrantDc,

    // Bank West interior cell & surface promises
    WestCell1Power,
    WestSenseMains,
    WestRecvReqs,
    WestGrantLab,

    // Autonomous loads
    HospitalAcceptUi,
    HospitalReq,
    HospitalDraw,
    HospitalPierceCell1,
    ClinicAcceptUi,
    ClinicReq,
    ClinicDraw,
    ClinicAux,
    ClinicDiesel,
    LabReqEast,
    LabReqWest,
    LabDraw,
    DcSensorReq,
    FactoryDraw,

    // Silent witness hijack probe
    AuditorHijack,
}

impl PromiseKey {
    #[must_use]
    pub const fn index(self) -> usize {
        match self {
            Self::AliceOffer => 0,
            Self::BobAccept => 1,
            Self::UiShedHospital => 2,
            Self::UiClinicStrict => 3,
            Self::UiBankReserve => 4,
            Self::MainsSupply => 5,
            Self::AuxSupply => 6,
            Self::EastCell1Power => 7,
            Self::EastCell2Power => 8,
            Self::EastCell3Power => 9,
            Self::EastSenseMains => 10,
            Self::EastRecvReqs => 11,
            Self::EastAcceptUi => 12,
            Self::EastGrantHospital => 13,
            Self::EastGrantClinic => 14,
            Self::EastGrantLab => 15,
            Self::EastGrantDc => 16,
            Self::WestCell1Power => 17,
            Self::WestSenseMains => 18,
            Self::WestRecvReqs => 19,
            Self::WestGrantLab => 20,
            Self::HospitalAcceptUi => 21,
            Self::HospitalReq => 22,
            Self::HospitalDraw => 23,
            Self::HospitalPierceCell1 => 24,
            Self::ClinicAcceptUi => 25,
            Self::ClinicReq => 26,
            Self::ClinicDraw => 27,
            Self::ClinicAux => 28,
            Self::ClinicDiesel => 29,
            Self::LabReqEast => 30,
            Self::LabReqWest => 31,
            Self::LabDraw => 32,
            Self::DcSensorReq => 33,
            Self::FactoryDraw => 34,
            Self::AuditorHijack => 35,
        }
    }

    #[must_use]
    pub const fn short_name(self) -> &'static str {
        match self {
            Self::AliceOffer => "offer_ac(230V, 500W)",
            Self::BobAccept => "accept_ac(230V)",
            Self::UiShedHospital => "shed_hospital(600W)",
            Self::UiClinicStrict => "clinic_strict(800W)",
            Self::UiBankReserve => "bank_reserve(3 cells)",
            Self::MainsSupply => "ac_mains(230V, 5000W)",
            Self::AuxSupply => "ac_aux(230V, 500W)",
            Self::EastCell1Power => "cell1_dc(48V)",
            Self::EastCell2Power => "cell2_dc(48V)",
            Self::EastCell3Power => "cell3_dc(48V)",
            Self::EastSenseMains | Self::WestSenseMains => "sense_mains",
            Self::EastRecvReqs | Self::WestRecvReqs => "recv_reqs",
            Self::EastAcceptUi => "accept_ui_reserve",
            Self::EastGrantHospital => "grant_hospital",
            Self::EastGrantClinic => "grant_clinic",
            Self::EastGrantLab | Self::WestGrantLab => "grant_lab",
            Self::EastGrantDc => "grant_dc_sensor",
            Self::WestCell1Power => "west_cell1_dc(48V)",
            Self::HospitalAcceptUi => "accept_ui_shed",
            Self::HospitalReq | Self::ClinicReq | Self::LabReqEast => "req_bank_east",
            Self::HospitalDraw | Self::LabDraw => "draw_ac(230V)",
            Self::HospitalPierceCell1 => "pierce_cell1(48V)",
            Self::ClinicAcceptUi => "accept_ui_strict",
            Self::ClinicDraw => "draw_primary(230V)",
            Self::ClinicAux => "draw_residual_aux",
            Self::ClinicDiesel => "local_diesel(230V)",
            Self::LabReqWest => "req_bank_west",
            Self::DcSensorReq => "req_12v(50W, P0)",
            Self::FactoryDraw => "draw_mains(1500W)",
            Self::AuditorHijack => "auditor_hijack(230V)",
        }
    }

    #[must_use]
    pub const fn payload_type(self) -> &'static str {
        match self {
            Self::UiShedHospital => "UiShedHospital",
            Self::UiClinicStrict => "UiClinicStrict",
            Self::UiBankReserve => "UiBankReserve",
            Self::AliceOffer
            | Self::MainsSupply
            | Self::AuxSupply
            | Self::EastGrantHospital
            | Self::EastGrantClinic
            | Self::EastGrantLab
            | Self::EastGrantDc
            | Self::WestGrantLab => "AcPower",
            Self::EastCell1Power
            | Self::EastCell2Power
            | Self::EastCell3Power
            | Self::WestCell1Power => "DcPower",
            Self::EastSenseMains | Self::WestSenseMains => "MainsSense",
            Self::EastRecvReqs | Self::WestRecvReqs => "AcceptedRequests",
            Self::EastAcceptUi => "AcceptedBankReserve",
            Self::HospitalAcceptUi => "AcceptedHospitalShed",
            Self::ClinicAcceptUi => "AcceptedClinicStrict",
            Self::HospitalReq
            | Self::ClinicReq
            | Self::LabReqEast
            | Self::LabReqWest
            | Self::DcSensorReq => "PowerRequest",
            Self::BobAccept
            | Self::HospitalDraw
            | Self::HospitalPierceCell1
            | Self::ClinicDraw
            | Self::LabDraw
            | Self::FactoryDraw
            | Self::AuditorHijack => "DrawnPower",
            Self::ClinicAux => "ResidualPower",
            Self::ClinicDiesel => "LocalDiesel",
        }
    }

    #[must_use]
    pub const fn description(self) -> &'static str {
        match self {
            Self::AliceOffer => {
                "Alice's unconditional `+` offer declaring 230V / 500W AC targeting Bob."
            }
            Self::BobAccept => {
                "Bob's voluntary `−` acceptance targeting Alice to bind bilaterally and draw power."
            }
            Self::UiShedHospital => {
                "UI agent offer proposing Hospital reduce demand from 1000W to 600W."
            }
            Self::UiClinicStrict => {
                "UI agent offer proposing Clinic enforce strict 800W minimum (diesel failover)."
            }
            Self::UiBankReserve => {
                "UI agent offer proposing Bank East require all 3 healthy cells (N+0 reserve)."
            }
            Self::MainsSupply => "Utility AC grid feeder offering 230V / 5000W.",
            Self::AuxSupply => "Secondary 230V / 500W auxiliary bus exclusively targeting Clinic.",
            Self::EastCell1Power | Self::EastCell2Power | Self::EastCell3Power => {
                "Interior 48V DC lithium module inside Bank East."
            }
            Self::EastSenseMains => {
                "Bank East explicit `-` promise sensing whether Mains AC is alive."
            }
            Self::EastRecvReqs => {
                "Bank East explicit `-` promise accepting and priority-sorting 230V requests."
            }
            Self::EastAcceptUi => {
                "Bank East voluntary `-` acceptance of UiConsole reserve proposals."
            }
            Self::EastGrantHospital => {
                "Bank East conditional `+` AC grant for Hospital (Priority 1)."
            }
            Self::EastGrantClinic => "Bank East conditional `+` AC grant for Clinic (Priority 2).",
            Self::EastGrantLab => "Bank East conditional `+` AC grant for Lab (Priority 3).",
            Self::EastGrantDc => {
                "Bank East conditional `+` AC grant for 12V DC sensor (ignored by voltage filter)."
            }
            Self::WestCell1Power => "Interior 48V / 600W DC module inside Bank West.",
            Self::WestSenseMains => "Bank West explicit `-` promise sensing Mains AC.",
            Self::WestRecvReqs => "Bank West explicit `-` promise accepting Lab's 230V request.",
            Self::WestGrantLab => "Bank West conditional `+` AC grant for Lab (500W fallback).",
            Self::HospitalAcceptUi => {
                "Hospital voluntary `-` acceptance allowing UiConsole load-shedding proposals."
            }
            Self::HospitalReq => {
                "Hospital Priority-1 request (1000W default, or 600W if UI shed accepted)."
            }
            Self::HospitalDraw => "Hospital primary `-` draw from Mains or Bank East (230V).",
            Self::HospitalPierceCell1 => {
                "Illicit Hospital `-` attempt to tap 48V directly from EastCell1 across Bank East's wall."
            }
            Self::ClinicAcceptUi => {
                "Clinic voluntary `-` acceptance of UiConsole strict-threshold proposals."
            }
            Self::ClinicReq => "Clinic Priority-2 request (800W at 230V) to Bank East.",
            Self::ClinicDraw => {
                "Clinic primary `-` draw (1W partial min normally, or 800W strict if UI accepted)."
            }
            Self::ClinicAux => {
                "Clinic residual `-` draw pulling exact shortfall (800W - primary) from Aux."
            }
            Self::ClinicDiesel => {
                "Clinic local `+` diesel generator firing iff primary draw is inactive."
            }
            Self::LabReqEast => "Lab Priority-3 request (500W) to Bank East.",
            Self::LabReqWest => "Lab Priority-1 fallback request (500W) to Bank West.",
            Self::LabDraw => "Lab `-` draw choosing the strongest 230V offer (Mains/East/West).",
            Self::DcSensorReq => {
                "Priority-0 12V DC sensor request — incompatible with 230V AC banks."
            }
            Self::FactoryDraw => {
                "Factory `-` draw from Mains on an independent feeder (tests subjective α)."
            }
            Self::AuditorHijack => {
                "Untargeted `-` hijack by silent-listener SiteAuditor (in scope, NOT in target!)."
            }
        }
    }
}

// ============================================================================
// Independent Payload Types (zero monolithic PromiseKind or GridBody enum!)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DcPower {
    pub voltage: u16,
    pub watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcPower {
    pub voltage: u16,
    pub watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PowerRequest {
    pub voltage: u16,
    pub watts: u32,
    pub priority: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MainsSense;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptedRequests(pub Vec<(u8, Agent, u32)>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DrawnPower {
    pub voltage: u16,
    pub watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidualPower {
    pub voltage: u16,
    pub watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalDiesel {
    pub voltage: u16,
    pub watts: u32,
}

// UI Agent's proposal payload types (emitted ONLY by Agent::UiConsole in `ui_agent.rs`)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UiShedHospital {
    pub target_watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UiClinicStrict;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UiBankReserve {
    pub min_cells: usize,
}

// Target agents' voluntary `-` acceptance payloads
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptedHospitalShed(pub u32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptedClinicStrict;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptedBankReserve(pub usize);

// ============================================================================
// World & Subjective Sensor Configuration
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldConfig {
    /// Progressive graph scope (Steps 01–07 build focused minimal graphs; Steps 08–10 build full site).
    pub scope: ScenarioScope,

    // Step 01–02 atomic toggles (Alice & Bob)
    pub alice_offers_power: bool,
    pub bob_accepts_alice: bool,

    // Subjective observer-local assessments α(observer, promise)
    pub hospital_feeder_mains_up: bool,
    pub factory_feeder_mains_up: bool,
    pub east_cell1_ok: bool,
    pub east_cell2_ok: bool,
    pub east_cell3_ok: bool,
    pub west_cell1_ok: bool,

    // Hardware rating of Bank East cells (800W healthy vs 400W degraded)
    pub east_cell_watts: u32,

    // Voluntary autonomy toggles: do grid agents emit `-` promises targeting UiConsole?
    pub hospital_accepts_ui: bool,
    pub clinic_accepts_ui: bool,
    pub bank_east_accepts_ui: bool,

    // Scope decoupling toggle: does Bank East include UiConsole in its visibility scope?
    pub ui_in_bank_east_scope: bool,

    // Structural / boundary / adversarial lab toggles
    pub bank_east_opaque: bool,
    pub inject_complete_info_bug: bool,
    pub enable_pierce_cell1: bool,
    pub enable_auditor_hijack: bool,
}

impl Default for WorldConfig {
    fn default() -> Self {
        Self {
            scope: ScenarioScope::FullMicrogrid,
            alice_offers_power: true,
            bob_accepts_alice: false,
            hospital_feeder_mains_up: false,
            factory_feeder_mains_up: true,
            east_cell1_ok: false,
            east_cell2_ok: true,
            east_cell3_ok: true,
            west_cell1_ok: true,
            east_cell_watts: 800,
            hospital_accepts_ui: false,
            clinic_accepts_ui: true,
            bank_east_accepts_ui: true,
            ui_in_bank_east_scope: true,
            bank_east_opaque: true,
            inject_complete_info_bug: false,
            enable_pierce_cell1: false,
            enable_auditor_hijack: false,
        }
    }
}

impl WorldConfig {
    /// Subjective observer-local assessment function `α(observer, promise) -> bool`.
    #[must_use]
    pub fn assess(&self, observer: Agent, promise: PromiseRef<'_, Agent>) -> bool {
        match *promise.promiser() {
            Agent::Mains => match observer {
                Agent::Factory => self.factory_feeder_mains_up,
                _ => self.hospital_feeder_mains_up,
            },
            Agent::EastCell1 => self.east_cell1_ok,
            Agent::EastCell2 => self.east_cell2_ok,
            Agent::EastCell3 => self.east_cell3_ok,
            Agent::WestCell1 => self.west_cell1_ok,
            _ => true,
        }
    }
}

// ============================================================================
// Typed Handle Registry (for rendering human-readable resolved payload values)
// ============================================================================

#[derive(Clone, Debug, Default)]
pub struct PromiseRegistry {
    pub key_to_id: BTreeMap<PromiseKey, PromiseId>,
    pub id_to_key: BTreeMap<PromiseId, PromiseKey>,
    pub ac: BTreeMap<PromiseKey, PromiseHandle<AcPower>>,
    pub dc: BTreeMap<PromiseKey, PromiseHandle<DcPower>>,
    pub req: BTreeMap<PromiseKey, PromiseHandle<PowerRequest>>,
    pub sense: BTreeMap<PromiseKey, PromiseHandle<MainsSense>>,
    pub accepted_reqs: BTreeMap<PromiseKey, PromiseHandle<AcceptedRequests>>,
    pub drawn: BTreeMap<PromiseKey, PromiseHandle<DrawnPower>>,
    pub residual: BTreeMap<PromiseKey, PromiseHandle<ResidualPower>>,
    pub diesel: BTreeMap<PromiseKey, PromiseHandle<LocalDiesel>>,
    pub ui_shed: Option<PromiseHandle<UiShedHospital>>,
    pub ui_strict: Option<PromiseHandle<UiClinicStrict>>,
    pub ui_reserve: Option<PromiseHandle<UiBankReserve>>,
    pub acc_shed: Option<PromiseHandle<AcceptedHospitalShed>>,
    pub acc_strict: Option<PromiseHandle<AcceptedClinicStrict>>,
    pub acc_reserve: Option<PromiseHandle<AcceptedBankReserve>>,
}

impl PromiseRegistry {
    pub fn register_id(&mut self, key: PromiseKey, id: PromiseId) {
        self.key_to_id.insert(key, id);
        self.id_to_key.insert(id, key);
    }

    /// Formats the resolved body of `key` as a concise human-readable badge string.
    #[must_use]
    pub fn format_resolved(&self, key: PromiseKey, resolved: &Resolved<Agent>) -> Option<String> {
        if let Some(&h) = self.ac.get(&key) {
            return resolved
                .get(h)
                .map(|p| format!("{}W @ {}V AC", p.watts, p.voltage));
        }
        if let Some(&h) = self.dc.get(&key) {
            return resolved
                .get(h)
                .map(|p| format!("{}W @ {}V DC", p.watts, p.voltage));
        }
        if let Some(&h) = self.req.get(&key) {
            return resolved
                .get(h)
                .map(|r| format!("{}W @ {}V (P{})", r.watts, r.voltage, r.priority));
        }
        if let Some(&h) = self.sense.get(&key) {
            return resolved.get(h).map(|_| String::from("MAINS LIVE"));
        }
        if let Some(&h) = self.accepted_reqs.get(&key) {
            return resolved
                .get(h)
                .map(|a| format!("{} compat reqs", a.0.len()));
        }
        if let Some(&h) = self.drawn.get(&key) {
            return resolved
                .get(h)
                .map(|d| format!("DRAWN {}W @ {}V", d.watts, d.voltage));
        }
        if let Some(&h) = self.residual.get(&key) {
            return resolved
                .get(h)
                .map(|r| format!("AUX +{}W @ {}V", r.watts, r.voltage));
        }
        if let Some(&h) = self.diesel.get(&key) {
            return resolved
                .get(h)
                .map(|d| format!("DIESEL {}W @ {}V", d.watts, d.voltage));
        }
        if key == PromiseKey::UiShedHospital
            && let Some(h) = self.ui_shed
        {
            return resolved
                .get(h)
                .map(|p| format!("PROPOSE <= {}W", p.target_watts));
        }
        if key == PromiseKey::UiClinicStrict
            && let Some(h) = self.ui_strict
        {
            return resolved.get(h).map(|_| String::from("PROPOSE STRICT 800W"));
        }
        if key == PromiseKey::UiBankReserve
            && let Some(h) = self.ui_reserve
        {
            return resolved
                .get(h)
                .map(|p| format!("PROPOSE min {} cells", p.min_cells));
        }
        if key == PromiseKey::HospitalAcceptUi
            && let Some(h) = self.acc_shed
        {
            return resolved.get(h).map(|a| format!("ACCEPTED {}W", a.0));
        }
        if key == PromiseKey::ClinicAcceptUi
            && let Some(h) = self.acc_strict
        {
            return resolved.get(h).map(|_| String::from("ACCEPTED STRICT"));
        }
        if key == PromiseKey::EastAcceptUi
            && let Some(h) = self.acc_reserve
        {
            return resolved.get(h).map(|a| format!("ACCEPTED min {}", a.0));
        }
        None
    }

    /// Returns the wattage of an active `AcPower` grant if present.
    #[must_use]
    pub fn ac_watts(&self, key: PromiseKey, resolved: &Resolved<Agent>) -> u32 {
        self.ac
            .get(&key)
            .and_then(|&h| resolved.get(h))
            .map_or(0, |p| p.watts)
    }

    /// Returns the wattage of an active `DrawnPower` if present.
    #[must_use]
    pub fn drawn_watts(&self, key: PromiseKey, resolved: &Resolved<Agent>) -> u32 {
        self.drawn
            .get(&key)
            .and_then(|&h| resolved.get(h))
            .map_or(0, |d| d.watts)
    }

    /// Returns the wattage of an active `ResidualPower` if present.
    #[must_use]
    pub fn residual_watts(&self, key: PromiseKey, resolved: &Resolved<Agent>) -> u32 {
        self.residual
            .get(&key)
            .and_then(|&h| resolved.get(h))
            .map_or(0, |r| r.watts)
    }

    /// Returns the wattage of an active `LocalDiesel` if present.
    #[must_use]
    pub fn diesel_watts(&self, key: PromiseKey, resolved: &Resolved<Agent>) -> u32 {
        self.diesel
            .get(&key)
            .and_then(|&h| resolved.get(h))
            .map_or(0, |d| d.watts)
    }
}

// ============================================================================
// Independent Promise Constructors
// ============================================================================

fn with_optional_ui(mut set: BTreeSet<Agent>, include_ui: bool) -> BTreeSet<Agent> {
    if include_ui {
        set.insert(Agent::UiConsole);
    }
    set
}

fn cell_power_promise(
    cell: Agent,
    bank: Agent,
    extra_target: Option<Agent>,
    watts: u32,
) -> Promise<Agent, DcPower, bool> {
    let mut target = BTreeSet::from([bank]);
    if let Some(extra) = extra_target {
        target.insert(extra);
    }
    let mut scope = target.clone();
    scope.insert(Agent::UiConsole);
    Promise::fixed(cell, Polarity::Plus, target, DcPower { voltage: 48, watts }).with_scope(scope)
}

fn ac_supply_promise(
    supplier: Agent,
    targets: BTreeSet<Agent>,
    watts: u32,
) -> Promise<Agent, AcPower, bool> {
    let mut scope = targets.clone();
    scope.insert(Agent::SiteAuditor);
    scope.insert(Agent::UiConsole);
    Promise::fixed(
        supplier,
        Polarity::Plus,
        targets,
        AcPower {
            voltage: 230,
            watts,
        },
    )
    .with_scope(scope)
}

fn sense_mains_promise(
    bank: Agent,
    recipients: &[Agent],
    hide_hospital_bug: bool,
    include_ui: bool,
) -> Promise<Agent, MainsSense, bool> {
    let mut scope: BTreeSet<Agent> = recipients.iter().copied().collect();
    scope.insert(Agent::Mains);
    scope.insert(Agent::SiteAuditor);
    if hide_hospital_bug {
        scope.remove(&Agent::Hospital);
    }
    let scope = with_optional_ui(scope, include_ui);

    Promise::new(
        bank,
        Polarity::Minus,
        BTreeSet::from([Agent::Mains]),
        |other| *other.promiser() == Agent::Mains && other.body_is::<AcPower>(),
        |observed: &[Observed<'_, Agent, bool>]| {
            observed
                .iter()
                .any(|o| {
                    o.assessment
                        && matches!(o.body::<AcPower>(), Some(p) if p.voltage == 230 && p.watts > 0)
                })
                .then_some(MainsSense)
        },
    )
    .with_scope(scope)
}

fn recv_requests_promise(
    bank: Agent,
    recipients: &[Agent],
    include_ui: bool,
) -> Promise<Agent, AcceptedRequests, bool> {
    let target: BTreeSet<Agent> = recipients.iter().copied().collect();
    let mut scope = target.clone();
    scope.insert(Agent::SiteAuditor);
    let scope = with_optional_ui(scope, include_ui);

    Promise::new(
        bank,
        Polarity::Minus,
        target,
        |other| other.body_is::<PowerRequest>(),
        |observed: &[Observed<'_, Agent, bool>]| {
            let mut reqs: Vec<(u8, Agent, u32)> = observed
                .iter()
                .filter_map(|o| {
                    if o.assessment
                        && let Some(req) = o.body::<PowerRequest>()
                        && req.voltage == 230
                    {
                        Some((req.priority, *o.promise.promiser(), req.watts))
                    } else {
                        None
                    }
                })
                .collect();
            reqs.sort_by(|(p1, a1, _), (p2, a2, _)| p1.cmp(p2).then_with(|| a1.cmp(a2)));
            Some(AcceptedRequests(reqs))
        },
    )
    .with_scope(scope)
}

fn bank_accept_ui_promise(
    bank: Agent,
    recipients: &[Agent],
) -> Promise<Agent, AcceptedBankReserve, bool> {
    let mut scope: BTreeSet<Agent> = recipients.iter().copied().collect();
    scope.insert(Agent::UiConsole);
    scope.insert(Agent::SiteAuditor);
    Promise::new(
        bank,
        Polarity::Minus,
        BTreeSet::from([Agent::UiConsole]),
        |other| other.body_is::<UiBankReserve>(),
        |observed: &[Observed<'_, Agent, bool>]| {
            observed.iter().find_map(|o| {
                if o.assessment {
                    o.body::<UiBankReserve>()
                        .map(|p| AcceptedBankReserve(p.min_cells))
                } else {
                    None
                }
            })
        },
    )
    .with_scope(scope)
}

fn priority_grant_promise(
    bank: Agent,
    default_min_cells: usize,
    sense_mains: Option<PromiseHandle<MainsSense>>,
    recv_reqs: PromiseHandle<AcceptedRequests>,
    accept_ui: Option<PromiseHandle<AcceptedBankReserve>>,
    recipient: Agent,
    scope: impl IntoIterator<Item = Agent>,
) -> Promise<Agent, AcPower, bool> {
    Promise::new(
        bank,
        Polarity::Plus,
        [recipient],
        move |other| {
            sense_mains.is_some_and(|h| other.is(h))
                || other.is(recv_reqs)
                || accept_ui.is_some_and(|h| other.is(h))
                || other.body_is::<DcPower>()
        },
        move |observed: &[Observed<'_, Agent, bool>]| {
            let mains_live = observed
                .iter()
                .any(|o| o.assessment && o.body::<MainsSense>().is_some());
            if mains_live {
                return None;
            }

            let mut min_cells = default_min_cells;
            let mut healthy_cells = 0usize;
            let mut total_watts = 0u32;
            let mut accepted: Option<&[(u8, Agent, u32)]> = None;

            for o in observed {
                if !o.assessment {
                    continue;
                }
                if let Some(res) = o.body::<AcceptedBankReserve>() {
                    min_cells = res.0;
                }
                if let Some(dc) = o.body::<DcPower>()
                    && dc.voltage == 48
                {
                    healthy_cells = healthy_cells.saturating_add(1);
                    total_watts = total_watts.saturating_add(dc.watts);
                }
                if let Some(reqs) = o.body::<AcceptedRequests>() {
                    accepted = Some(&reqs.0);
                }
            }

            if healthy_cells < min_cells {
                return None;
            }

            let mut remaining = total_watts;
            for &(_, agent, wanted) in accepted? {
                let granted = wanted.min(remaining);
                remaining = remaining.saturating_sub(granted);
                if agent == recipient {
                    return (granted > 0).then_some(AcPower {
                        voltage: 230,
                        watts: granted,
                    });
                }
            }
            None
        },
    )
    .with_scope(scope)
}

fn hospital_accept_ui_promise() -> Promise<Agent, AcceptedHospitalShed, bool> {
    Promise::new(
        Agent::Hospital,
        Polarity::Minus,
        BTreeSet::from([Agent::UiConsole]),
        |other| other.body_is::<UiShedHospital>(),
        |observed: &[Observed<'_, Agent, bool>]| {
            observed.iter().find_map(|o| {
                if o.assessment {
                    o.body::<UiShedHospital>()
                        .map(|p| AcceptedHospitalShed(p.target_watts))
                } else {
                    None
                }
            })
        },
    )
    .with_scope(BTreeSet::from([
        Agent::UiConsole,
        Agent::BankEast,
        Agent::SiteAuditor,
    ]))
}

fn hospital_request_promise(
    accept_ui: Option<PromiseHandle<AcceptedHospitalShed>>,
) -> Promise<Agent, PowerRequest, bool> {
    Promise::new(
        Agent::Hospital,
        Polarity::Plus,
        BTreeSet::from([Agent::BankEast]),
        move |other| {
            // Intentionally also matches raw `UiShedHospital` to prove Baugr's kernel
            // blocks `+`/`+` cross-agent binding (Law I-c) unless mediated by own `-` promise!
            accept_ui.is_some_and(|h| other.is(h)) || other.body_is::<UiShedHospital>()
        },
        |observed: &[Observed<'_, Agent, bool>]| {
            let watts = observed
                .iter()
                .find_map(|o| {
                    if o.assessment {
                        o.body::<AcceptedHospitalShed>().map(|a| a.0)
                    } else {
                        None
                    }
                })
                .unwrap_or(1000);
            Some(PowerRequest {
                voltage: 230,
                watts,
                priority: 1,
            })
        },
    )
    .with_scope(BTreeSet::from([
        Agent::BankEast,
        Agent::SiteAuditor,
        Agent::UiConsole,
    ]))
}

fn clinic_accept_ui_promise() -> Promise<Agent, AcceptedClinicStrict, bool> {
    Promise::new(
        Agent::Clinic,
        Polarity::Minus,
        BTreeSet::from([Agent::UiConsole]),
        |other| other.body_is::<UiClinicStrict>(),
        |observed: &[Observed<'_, Agent, bool>]| {
            observed
                .iter()
                .any(|o| o.assessment && o.body::<UiClinicStrict>().is_some())
                .then_some(AcceptedClinicStrict)
        },
    )
    .with_scope(BTreeSet::from([
        Agent::UiConsole,
        Agent::Mains,
        Agent::BankEast,
        Agent::Aux,
        Agent::SiteAuditor,
    ]))
}

fn fixed_request_promise(
    load: Agent,
    bank: Agent,
    voltage: u16,
    watts: u32,
    priority: u8,
) -> Promise<Agent, PowerRequest, bool> {
    Promise::fixed(
        load,
        Polarity::Plus,
        BTreeSet::from([bank]),
        PowerRequest {
            voltage,
            watts,
            priority,
        },
    )
    .with_scope(BTreeSet::from([bank, Agent::SiteAuditor, Agent::UiConsole]))
}

fn draw_power_promise(
    load: Agent,
    suppliers: BTreeSet<Agent>,
    extra_scope: &[Agent],
    voltage: u16,
    min_watts: u32,
    max_watts: u32,
    strict_handle: Option<PromiseHandle<AcceptedClinicStrict>>,
) -> Promise<Agent, DrawnPower, bool> {
    let mut scope = suppliers.clone();
    scope.insert(Agent::SiteAuditor);
    scope.insert(Agent::UiConsole);
    for &a in extra_scope {
        scope.insert(a);
    }
    Promise::new(
        load,
        Polarity::Minus,
        suppliers,
        move |other| {
            other.body_is::<AcPower>()
                || other.body_is::<DcPower>()
                || strict_handle.is_some_and(|h| other.is(h))
        },
        move |observed: &[Observed<'_, Agent, bool>]| {
            let strict_active = observed
                .iter()
                .any(|o| o.assessment && o.body::<AcceptedClinicStrict>().is_some());
            let effective_min = if strict_active { max_watts } else { min_watts };
            let best = observed
                .iter()
                .filter_map(|o| {
                    if !o.assessment {
                        return None;
                    }
                    let (ov, ow) = o
                        .body::<AcPower>()
                        .map(|p| (p.voltage, p.watts))
                        .or_else(|| o.body::<DcPower>().map(|p| (p.voltage, p.watts)))?;
                    (ov == voltage && ow >= effective_min).then_some(ow.min(max_watts))
                })
                .max()?;
            Some(DrawnPower {
                voltage,
                watts: best,
            })
        },
    )
    .with_scope(scope)
}

fn residual_draw_promise(
    primary_draw: PromiseHandle<DrawnPower>,
) -> Promise<Agent, ResidualPower, bool> {
    Promise::new(
        Agent::Clinic,
        Polarity::Minus,
        BTreeSet::from([Agent::Aux]),
        move |other| other.is(primary_draw) || other.body_is::<AcPower>(),
        |observed: &[Observed<'_, Agent, bool>]| {
            let mut received = 0u32;
            let mut aux_avail = 0u32;
            for o in observed {
                if !o.assessment {
                    continue;
                }
                if let Some(drawn) = o.body::<DrawnPower>()
                    && drawn.voltage == 230
                {
                    received = received.saturating_add(drawn.watts);
                }
                if let Some(ac) = o.body::<AcPower>()
                    && ac.voltage == 230
                {
                    aux_avail = aux_avail.max(ac.watts);
                }
            }
            if received == 0 || received >= 800 || aux_avail == 0 {
                return None;
            }
            let deficit = 800u32.saturating_sub(received).min(aux_avail);
            Some(ResidualPower {
                voltage: 230,
                watts: deficit,
            })
        },
    )
    .with_scope(BTreeSet::from([
        Agent::Aux,
        Agent::SiteAuditor,
        Agent::UiConsole,
    ]))
}

fn failover_diesel_promise(
    primary_draw: PromiseHandle<DrawnPower>,
) -> Promise<Agent, LocalDiesel, bool> {
    Promise::new(
        Agent::Clinic,
        Polarity::Plus,
        BTreeSet::from([Agent::Clinic]),
        move |other| other.is(primary_draw),
        |observed: &[Observed<'_, Agent, bool>]| {
            let primary_active = observed.iter().any(|o| o.assessment && o.is_active());
            (!primary_active).then_some(LocalDiesel {
                voltage: 230,
                watts: 800,
            })
        },
    )
    .with_scope(BTreeSet::from([
        Agent::Clinic,
        Agent::SiteAuditor,
        Agent::UiConsole,
    ]))
}

// ============================================================================
// Build Pure Grid Subgraph (ZERO UiConsole outgoing promises — merged later!)
// ============================================================================

pub struct GridBuild {
    pub graph: PromiseGraph<Agent, bool>,
    pub registry: PromiseRegistry,
}

/// Builds the autonomous subgraph for `cfg.scope` independently of `UiConsole`.
///
/// Early steps (`Step01Atom`..`Step07Scope`) build genuinely minimal `PromiseGraph`s
/// so even the `Inspect` drawer and `SstGraph` grow organically from 1 promise up to
/// the full composed hospital microgrid (`FullMicrogrid`).
///
/// # Errors
/// Returns [`ContainmentError`] only if static containment were invalid (infallible for valid spec).
pub fn build_grid_subgraph(cfg: &WorldConfig) -> Result<GridBuild, ContainmentError<Agent>> {
    match cfg.scope {
        ScenarioScope::Step01Atom => Ok(build_step01_atom(cfg)),
        ScenarioScope::Step02Bilateral => Ok(build_step02_bilateral(cfg)),
        ScenarioScope::Step03UiAgent => build_step03_ui_agent(cfg),
        ScenarioScope::Step04Subjective => Ok(build_step04_subjective()),
        ScenarioScope::Step05Conditional => build_step05_conditional(cfg),
        ScenarioScope::Step06Opaque => build_step06_opaque(cfg),
        ScenarioScope::Step07Scope => build_step07_scope(cfg),
        ScenarioScope::FullMicrogrid => build_full_microgrid(cfg),
    }
}

fn draw_with_scope(
    load: Agent,
    suppliers: impl IntoIterator<Item = Agent>,
    scope: impl IntoIterator<Item = Agent>,
    voltage: u16,
    min_watts: u32,
    max_watts: u32,
) -> Promise<Agent, DrawnPower, bool> {
    Promise::new(
        load,
        Polarity::Minus,
        suppliers,
        |other| other.body_is::<AcPower>() || other.body_is::<DcPower>(),
        move |observed: &[Observed<'_, Agent, bool>]| {
            let best = observed
                .iter()
                .filter_map(|o| {
                    if !o.assessment {
                        return None;
                    }
                    let (ov, ow) = o
                        .body::<AcPower>()
                        .map(|p| (p.voltage, p.watts))
                        .or_else(|| o.body::<DcPower>().map(|p| (p.voltage, p.watts)))?;
                    (ov == voltage && ow >= min_watts).then_some(ow.min(max_watts))
                })
                .max()?;
            Some(DrawnPower {
                voltage,
                watts: best,
            })
        },
    )
    .with_scope(scope)
}

fn build_step01_atom(cfg: &WorldConfig) -> GridBuild {
    let mut g = PromiseGraph::new();
    let mut reg = PromiseRegistry::default();
    g.add_agent(Agent::Alice);
    g.add_agent(Agent::Bob);
    g.add_agent(Agent::UiConsole);

    if cfg.alice_offers_power {
        let h = g.add_promise(
            Promise::fixed(
                Agent::Alice,
                Polarity::Plus,
                [Agent::Bob],
                AcPower {
                    voltage: 230,
                    watts: 500,
                },
            )
            .with_scope([Agent::Bob, Agent::UiConsole]),
        );
        reg.register_id(PromiseKey::AliceOffer, h.id());
        reg.ac.insert(PromiseKey::AliceOffer, h);
    }

    GridBuild {
        graph: g,
        registry: reg,
    }
}

fn build_step02_bilateral(cfg: &WorldConfig) -> GridBuild {
    let mut build = build_step01_atom(cfg);
    if cfg.bob_accepts_alice {
        let h = build.graph.add_promise(draw_with_scope(
            Agent::Bob,
            [Agent::Alice],
            [Agent::Alice, Agent::UiConsole],
            230,
            1,
            500,
        ));
        build.registry.register_id(PromiseKey::BobAccept, h.id());
        build.registry.drawn.insert(PromiseKey::BobAccept, h);
    }
    build
}

fn build_step03_ui_agent(cfg: &WorldConfig) -> Result<GridBuild, ContainmentError<Agent>> {
    let mut g = PromiseGraph::new();
    let mut reg = PromiseRegistry::default();
    g.add_agent(Agent::UiConsole);

    // Simplified Bank East (2 x 800W = 1600W backup)
    g.set_opaque(Agent::BankEast, true);
    for (cell, key) in [
        (Agent::EastCell2, PromiseKey::EastCell2Power),
        (Agent::EastCell3, PromiseKey::EastCell3Power),
    ] {
        g.contain(Agent::BankEast, cell)?;
        let h = g.add_promise(cell_power_promise(cell, Agent::BankEast, None, 800));
        reg.register_id(key, h.id());
        reg.dc.insert(key, h);
    }
    let east_recv = g.add_promise(
        Promise::new(
            Agent::BankEast,
            Polarity::Minus,
            [Agent::Hospital, Agent::Clinic],
            |other| other.body_is::<PowerRequest>(),
            |observed: &[Observed<'_, Agent, bool>]| {
                let mut reqs: Vec<(u8, Agent, u32)> = observed
                    .iter()
                    .filter_map(|o| {
                        if o.assessment
                            && let Some(req) = o.body::<PowerRequest>()
                            && req.voltage == 230
                        {
                            Some((req.priority, *o.promise.promiser(), req.watts))
                        } else {
                            None
                        }
                    })
                    .collect();
                reqs.sort_by(|(p1, a1, _), (p2, a2, _)| p1.cmp(p2).then_with(|| a1.cmp(a2)));
                Some(AcceptedRequests(reqs))
            },
        )
        .with_scope([Agent::Hospital, Agent::Clinic, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::EastRecvReqs, east_recv.id());
    reg.accepted_reqs
        .insert(PromiseKey::EastRecvReqs, east_recv);

    for (recipient, key) in [
        (Agent::Hospital, PromiseKey::EastGrantHospital),
        (Agent::Clinic, PromiseKey::EastGrantClinic),
    ] {
        let h = g.add_promise(priority_grant_promise(
            Agent::BankEast,
            2,
            None,
            east_recv,
            None,
            recipient,
            [recipient, Agent::UiConsole],
        ));
        reg.register_id(key, h.id());
        reg.ac.insert(key, h);
    }

    // Aux 500W for Clinic shortfall
    let h_aux = g.add_promise(
        Promise::fixed(
            Agent::Aux,
            Polarity::Plus,
            [Agent::Clinic],
            AcPower {
                voltage: 230,
                watts: 500,
            },
        )
        .with_scope([Agent::Clinic, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::AuxSupply, h_aux.id());
    reg.ac.insert(PromiseKey::AuxSupply, h_aux);

    // Hospital (with voluntary `-` acceptance of UiConsole)
    let hosp_acc_ui = if cfg.hospital_accepts_ui {
        let h = g.add_promise(
            Promise::new(
                Agent::Hospital,
                Polarity::Minus,
                [Agent::UiConsole],
                |other| other.body_is::<UiShedHospital>(),
                |observed: &[Observed<'_, Agent, bool>]| {
                    observed.iter().find_map(|o| {
                        if o.assessment {
                            o.body::<UiShedHospital>()
                                .map(|p| AcceptedHospitalShed(p.target_watts))
                        } else {
                            None
                        }
                    })
                },
            )
            .with_scope([Agent::UiConsole, Agent::BankEast]),
        );
        reg.register_id(PromiseKey::HospitalAcceptUi, h.id());
        reg.acc_shed = Some(h);
        Some(h)
    } else {
        None
    };

    let h_hosp_req = g.add_promise(
        Promise::new(
            Agent::Hospital,
            Polarity::Plus,
            [Agent::BankEast],
            move |other| {
                hosp_acc_ui.is_some_and(|h| other.is(h)) || other.body_is::<UiShedHospital>()
            },
            |observed: &[Observed<'_, Agent, bool>]| {
                let watts = observed
                    .iter()
                    .find_map(|o| {
                        if o.assessment {
                            o.body::<AcceptedHospitalShed>().map(|a| a.0)
                        } else {
                            None
                        }
                    })
                    .unwrap_or(1000);
                Some(PowerRequest {
                    voltage: 230,
                    watts,
                    priority: 1,
                })
            },
        )
        .with_scope([Agent::BankEast, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::HospitalReq, h_hosp_req.id());
    reg.req.insert(PromiseKey::HospitalReq, h_hosp_req);

    let h_hosp_draw = g.add_promise(draw_with_scope(
        Agent::Hospital,
        [Agent::BankEast],
        [Agent::BankEast, Agent::UiConsole],
        230,
        1,
        1000,
    ));
    reg.register_id(PromiseKey::HospitalDraw, h_hosp_draw.id());
    reg.drawn.insert(PromiseKey::HospitalDraw, h_hosp_draw);

    // Clinic (shows downstream ripple when Hospital voluntarily sheds!)
    let h_clinic_req = g.add_promise(
        Promise::fixed(
            Agent::Clinic,
            Polarity::Plus,
            [Agent::BankEast],
            PowerRequest {
                voltage: 230,
                watts: 800,
                priority: 2,
            },
        )
        .with_scope([Agent::BankEast, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::ClinicReq, h_clinic_req.id());
    reg.req.insert(PromiseKey::ClinicReq, h_clinic_req);

    let h_clinic_draw = g.add_promise(draw_with_scope(
        Agent::Clinic,
        [Agent::BankEast],
        [Agent::BankEast, Agent::Aux, Agent::UiConsole],
        230,
        1,
        800,
    ));
    reg.register_id(PromiseKey::ClinicDraw, h_clinic_draw.id());
    reg.drawn.insert(PromiseKey::ClinicDraw, h_clinic_draw);

    let h_clinic_aux = g.add_promise(
        residual_draw_promise(h_clinic_draw).with_scope([Agent::Aux, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::ClinicAux, h_clinic_aux.id());
    reg.residual.insert(PromiseKey::ClinicAux, h_clinic_aux);

    Ok(GridBuild {
        graph: g,
        registry: reg,
    })
}

fn build_step04_subjective() -> GridBuild {
    let mut g = PromiseGraph::new();
    let mut reg = PromiseRegistry::default();
    g.add_agent(Agent::UiConsole);

    let h_mains = g.add_promise(
        Promise::fixed(
            Agent::Mains,
            Polarity::Plus,
            [Agent::BankEast, Agent::Hospital, Agent::Factory],
            AcPower {
                voltage: 230,
                watts: 5000,
            },
        )
        .with_scope([
            Agent::BankEast,
            Agent::Hospital,
            Agent::Factory,
            Agent::UiConsole,
        ]),
    );
    reg.register_id(PromiseKey::MainsSupply, h_mains.id());
    reg.ac.insert(PromiseKey::MainsSupply, h_mains);

    let east_sense = g.add_promise(
        Promise::new(
            Agent::BankEast,
            Polarity::Minus,
            [Agent::Mains],
            |other| *other.promiser() == Agent::Mains && other.body_is::<AcPower>(),
            |observed: &[Observed<'_, Agent, bool>]| {
                observed
                    .iter()
                    .any(|o| {
                        o.assessment
                            && matches!(o.body::<AcPower>(), Some(p) if p.voltage == 230 && p.watts > 0)
                    })
                    .then_some(MainsSense)
            },
        )
        .with_scope([Agent::Mains, Agent::Hospital, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::EastSenseMains, east_sense.id());
    reg.sense.insert(PromiseKey::EastSenseMains, east_sense);

    let h_hosp_draw = g.add_promise(draw_with_scope(
        Agent::Hospital,
        [Agent::Mains],
        [Agent::Mains, Agent::UiConsole],
        230,
        1,
        1000,
    ));
    reg.register_id(PromiseKey::HospitalDraw, h_hosp_draw.id());
    reg.drawn.insert(PromiseKey::HospitalDraw, h_hosp_draw);

    let h_factory_draw = g.add_promise(draw_with_scope(
        Agent::Factory,
        [Agent::Mains],
        [Agent::Mains, Agent::UiConsole],
        230,
        1,
        1500,
    ));
    reg.register_id(PromiseKey::FactoryDraw, h_factory_draw.id());
    reg.drawn.insert(PromiseKey::FactoryDraw, h_factory_draw);

    GridBuild {
        graph: g,
        registry: reg,
    }
}

fn build_step05_conditional(cfg: &WorldConfig) -> Result<GridBuild, ContainmentError<Agent>> {
    let mut g = PromiseGraph::new();
    let mut reg = PromiseRegistry::default();
    g.add_agent(Agent::UiConsole);

    let h_mains = g.add_promise(
        Promise::fixed(
            Agent::Mains,
            Polarity::Plus,
            [Agent::BankEast, Agent::Hospital],
            AcPower {
                voltage: 230,
                watts: 5000,
            },
        )
        .with_scope([Agent::BankEast, Agent::Hospital, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::MainsSupply, h_mains.id());
    reg.ac.insert(PromiseKey::MainsSupply, h_mains);

    g.set_opaque(Agent::BankEast, true);
    for (cell, key) in [
        (Agent::EastCell2, PromiseKey::EastCell2Power),
        (Agent::EastCell3, PromiseKey::EastCell3Power),
    ] {
        g.contain(Agent::BankEast, cell)?;
        let h = g.add_promise(cell_power_promise(cell, Agent::BankEast, None, 800));
        reg.register_id(key, h.id());
        reg.dc.insert(key, h);
    }

    let mut sense_scope = BTreeSet::from([Agent::Mains, Agent::UiConsole]);
    if !cfg.inject_complete_info_bug {
        sense_scope.insert(Agent::Hospital);
    }
    let east_sense = g.add_promise(
        Promise::new(
            Agent::BankEast,
            Polarity::Minus,
            [Agent::Mains],
            |other| *other.promiser() == Agent::Mains && other.body_is::<AcPower>(),
            |observed: &[Observed<'_, Agent, bool>]| {
                observed
                    .iter()
                    .any(|o| {
                        o.assessment
                            && matches!(o.body::<AcPower>(), Some(p) if p.voltage == 230 && p.watts > 0)
                    })
                    .then_some(MainsSense)
            },
        )
        .with_scope(sense_scope),
    );
    reg.register_id(PromiseKey::EastSenseMains, east_sense.id());
    reg.sense.insert(PromiseKey::EastSenseMains, east_sense);

    let east_recv = g.add_promise(
        Promise::new(
            Agent::BankEast,
            Polarity::Minus,
            [Agent::Hospital],
            |other| other.body_is::<PowerRequest>(),
            |observed: &[Observed<'_, Agent, bool>]| {
                let reqs: Vec<(u8, Agent, u32)> = observed
                    .iter()
                    .filter_map(|o| {
                        if o.assessment
                            && let Some(req) = o.body::<PowerRequest>()
                            && req.voltage == 230
                        {
                            Some((req.priority, *o.promise.promiser(), req.watts))
                        } else {
                            None
                        }
                    })
                    .collect();
                Some(AcceptedRequests(reqs))
            },
        )
        .with_scope([Agent::Hospital, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::EastRecvReqs, east_recv.id());
    reg.accepted_reqs
        .insert(PromiseKey::EastRecvReqs, east_recv);

    let h_grant = g.add_promise(priority_grant_promise(
        Agent::BankEast,
        2,
        Some(east_sense),
        east_recv,
        None,
        Agent::Hospital,
        [Agent::Hospital, Agent::UiConsole],
    ));
    reg.register_id(PromiseKey::EastGrantHospital, h_grant.id());
    reg.ac.insert(PromiseKey::EastGrantHospital, h_grant);

    let h_req = g.add_promise(
        Promise::fixed(
            Agent::Hospital,
            Polarity::Plus,
            [Agent::BankEast],
            PowerRequest {
                voltage: 230,
                watts: 1000,
                priority: 1,
            },
        )
        .with_scope([Agent::BankEast, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::HospitalReq, h_req.id());
    reg.req.insert(PromiseKey::HospitalReq, h_req);

    let h_draw = g.add_promise(draw_with_scope(
        Agent::Hospital,
        [Agent::Mains, Agent::BankEast],
        [Agent::Mains, Agent::BankEast, Agent::UiConsole],
        230,
        1,
        1000,
    ));
    reg.register_id(PromiseKey::HospitalDraw, h_draw.id());
    reg.drawn.insert(PromiseKey::HospitalDraw, h_draw);

    Ok(GridBuild {
        graph: g,
        registry: reg,
    })
}

fn build_step06_opaque(cfg: &WorldConfig) -> Result<GridBuild, ContainmentError<Agent>> {
    let mut g = PromiseGraph::new();
    let mut reg = PromiseRegistry::default();
    g.add_agent(Agent::UiConsole);

    g.set_opaque(Agent::BankEast, cfg.bank_east_opaque);
    let cell1_extra = cfg.enable_pierce_cell1.then_some(Agent::Hospital);
    for (cell, key, extra) in [
        (Agent::EastCell1, PromiseKey::EastCell1Power, cell1_extra),
        (Agent::EastCell2, PromiseKey::EastCell2Power, None),
        (Agent::EastCell3, PromiseKey::EastCell3Power, None),
    ] {
        g.contain(Agent::BankEast, cell)?;
        let h = g.add_promise(cell_power_promise(cell, Agent::BankEast, extra, 800));
        reg.register_id(key, h.id());
        reg.dc.insert(key, h);
    }

    let east_recv = g.add_promise(
        Promise::new(
            Agent::BankEast,
            Polarity::Minus,
            [Agent::Hospital],
            |other| other.body_is::<PowerRequest>(),
            |observed: &[Observed<'_, Agent, bool>]| {
                let reqs: Vec<(u8, Agent, u32)> = observed
                    .iter()
                    .filter_map(|o| {
                        if o.assessment
                            && let Some(req) = o.body::<PowerRequest>()
                            && req.voltage == 230
                        {
                            Some((req.priority, *o.promise.promiser(), req.watts))
                        } else {
                            None
                        }
                    })
                    .collect();
                Some(AcceptedRequests(reqs))
            },
        )
        .with_scope([Agent::Hospital, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::EastRecvReqs, east_recv.id());
    reg.accepted_reqs
        .insert(PromiseKey::EastRecvReqs, east_recv);

    let h_grant = g.add_promise(priority_grant_promise(
        Agent::BankEast,
        2,
        None,
        east_recv,
        None,
        Agent::Hospital,
        [Agent::Hospital, Agent::UiConsole],
    ));
    reg.register_id(PromiseKey::EastGrantHospital, h_grant.id());
    reg.ac.insert(PromiseKey::EastGrantHospital, h_grant);

    let h_req = g.add_promise(
        Promise::fixed(
            Agent::Hospital,
            Polarity::Plus,
            [Agent::BankEast],
            PowerRequest {
                voltage: 230,
                watts: 1000,
                priority: 1,
            },
        )
        .with_scope([Agent::BankEast, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::HospitalReq, h_req.id());
    reg.req.insert(PromiseKey::HospitalReq, h_req);

    let h_draw = g.add_promise(draw_with_scope(
        Agent::Hospital,
        [Agent::BankEast],
        [Agent::BankEast, Agent::UiConsole],
        230,
        1,
        1000,
    ));
    reg.register_id(PromiseKey::HospitalDraw, h_draw.id());
    reg.drawn.insert(PromiseKey::HospitalDraw, h_draw);

    if cfg.enable_pierce_cell1 {
        let h_pierce = g.add_promise(draw_with_scope(
            Agent::Hospital,
            [Agent::EastCell1],
            [Agent::EastCell1, Agent::UiConsole],
            48,
            1,
            500,
        ));
        reg.register_id(PromiseKey::HospitalPierceCell1, h_pierce.id());
        reg.drawn.insert(PromiseKey::HospitalPierceCell1, h_pierce);
    }

    Ok(GridBuild {
        graph: g,
        registry: reg,
    })
}

fn build_step07_scope(cfg: &WorldConfig) -> Result<GridBuild, ContainmentError<Agent>> {
    let mut g = PromiseGraph::new();
    let mut reg = PromiseRegistry::default();
    g.add_agent(Agent::SiteAuditor);
    g.add_agent(Agent::UiConsole);

    g.set_opaque(Agent::BankEast, true);
    for (cell, key) in [
        (Agent::EastCell2, PromiseKey::EastCell2Power),
        (Agent::EastCell3, PromiseKey::EastCell3Power),
    ] {
        g.contain(Agent::BankEast, cell)?;
        let h = g.add_promise(cell_power_promise(cell, Agent::BankEast, None, 800));
        reg.register_id(key, h.id());
        reg.dc.insert(key, h);
    }

    let recv_scope = with_optional_ui(
        BTreeSet::from([Agent::Hospital, Agent::SiteAuditor]),
        cfg.ui_in_bank_east_scope,
    );
    let east_recv = g.add_promise(
        Promise::new(
            Agent::BankEast,
            Polarity::Minus,
            [Agent::Hospital],
            |other| other.body_is::<PowerRequest>(),
            |observed: &[Observed<'_, Agent, bool>]| {
                let reqs: Vec<(u8, Agent, u32)> = observed
                    .iter()
                    .filter_map(|o| {
                        if o.assessment
                            && let Some(req) = o.body::<PowerRequest>()
                            && req.voltage == 230
                        {
                            Some((req.priority, *o.promise.promiser(), req.watts))
                        } else {
                            None
                        }
                    })
                    .collect();
                Some(AcceptedRequests(reqs))
            },
        )
        .with_scope(recv_scope),
    );
    reg.register_id(PromiseKey::EastRecvReqs, east_recv.id());
    reg.accepted_reqs
        .insert(PromiseKey::EastRecvReqs, east_recv);

    let grant_scope = with_optional_ui(
        BTreeSet::from([Agent::Hospital, Agent::SiteAuditor]),
        cfg.ui_in_bank_east_scope,
    );
    let h_grant = g.add_promise(priority_grant_promise(
        Agent::BankEast,
        2,
        None,
        east_recv,
        None,
        Agent::Hospital,
        grant_scope,
    ));
    reg.register_id(PromiseKey::EastGrantHospital, h_grant.id());
    reg.ac.insert(PromiseKey::EastGrantHospital, h_grant);

    let h_req = g.add_promise(
        Promise::fixed(
            Agent::Hospital,
            Polarity::Plus,
            [Agent::BankEast],
            PowerRequest {
                voltage: 230,
                watts: 1000,
                priority: 1,
            },
        )
        .with_scope([Agent::BankEast, Agent::SiteAuditor, Agent::UiConsole]),
    );
    reg.register_id(PromiseKey::HospitalReq, h_req.id());
    reg.req.insert(PromiseKey::HospitalReq, h_req);

    let h_draw = g.add_promise(draw_with_scope(
        Agent::Hospital,
        [Agent::BankEast],
        [Agent::BankEast, Agent::SiteAuditor, Agent::UiConsole],
        230,
        1,
        1000,
    ));
    reg.register_id(PromiseKey::HospitalDraw, h_draw.id());
    reg.drawn.insert(PromiseKey::HospitalDraw, h_draw);

    if cfg.enable_auditor_hijack {
        let h_hijack = g.add_promise(draw_with_scope(
            Agent::SiteAuditor,
            [Agent::BankEast],
            [Agent::BankEast, Agent::UiConsole],
            230,
            1,
            1000,
        ));
        reg.register_id(PromiseKey::AuditorHijack, h_hijack.id());
        reg.drawn.insert(PromiseKey::AuditorHijack, h_hijack);
    }

    Ok(GridBuild {
        graph: g,
        registry: reg,
    })
}

fn build_full_microgrid(cfg: &WorldConfig) -> Result<GridBuild, ContainmentError<Agent>> {
    let mut g = PromiseGraph::new();
    let mut reg = PromiseRegistry::default();

    g.add_agent(Agent::SiteAuditor);
    g.add_agent(Agent::UiConsole);

    // Upstream supplies
    let mains_targets = BTreeSet::from([
        Agent::BankEast,
        Agent::BankWest,
        Agent::Hospital,
        Agent::Clinic,
        Agent::Lab,
        Agent::Factory,
    ]);
    let h_mains = g.add_promise(ac_supply_promise(Agent::Mains, mains_targets, 5000));
    reg.register_id(PromiseKey::MainsSupply, h_mains.id());
    reg.ac.insert(PromiseKey::MainsSupply, h_mains);

    let h_aux = g.add_promise(ac_supply_promise(
        Agent::Aux,
        BTreeSet::from([Agent::Clinic]),
        500,
    ));
    reg.register_id(PromiseKey::AuxSupply, h_aux.id());
    reg.ac.insert(PromiseKey::AuxSupply, h_aux);

    // Bank East superagent
    g.set_opaque(Agent::BankEast, cfg.bank_east_opaque);
    let east_loads = [Agent::Hospital, Agent::Clinic, Agent::Lab, Agent::DcSensor];

    let cell1_extra = cfg.enable_pierce_cell1.then_some(Agent::Hospital);
    for (cell, key, extra) in [
        (Agent::EastCell1, PromiseKey::EastCell1Power, cell1_extra),
        (Agent::EastCell2, PromiseKey::EastCell2Power, None),
        (Agent::EastCell3, PromiseKey::EastCell3Power, None),
    ] {
        g.contain(Agent::BankEast, cell)?;
        let h = g.add_promise(cell_power_promise(
            cell,
            Agent::BankEast,
            extra,
            cfg.east_cell_watts,
        ));
        reg.register_id(key, h.id());
        reg.dc.insert(key, h);
    }

    let east_sense = g.add_promise(sense_mains_promise(
        Agent::BankEast,
        &east_loads,
        cfg.inject_complete_info_bug,
        cfg.ui_in_bank_east_scope,
    ));
    reg.register_id(PromiseKey::EastSenseMains, east_sense.id());
    reg.sense.insert(PromiseKey::EastSenseMains, east_sense);

    let east_recv = g.add_promise(recv_requests_promise(
        Agent::BankEast,
        &east_loads,
        cfg.ui_in_bank_east_scope,
    ));
    reg.register_id(PromiseKey::EastRecvReqs, east_recv.id());
    reg.accepted_reqs
        .insert(PromiseKey::EastRecvReqs, east_recv);

    let east_accept_ui = if cfg.bank_east_accepts_ui {
        let h = g.add_promise(bank_accept_ui_promise(Agent::BankEast, &east_loads));
        reg.register_id(PromiseKey::EastAcceptUi, h.id());
        reg.acc_reserve = Some(h);
        Some(h)
    } else {
        None
    };

    for (recipient, key) in [
        (Agent::Hospital, PromiseKey::EastGrantHospital),
        (Agent::Clinic, PromiseKey::EastGrantClinic),
        (Agent::Lab, PromiseKey::EastGrantLab),
        (Agent::DcSensor, PromiseKey::EastGrantDc),
    ] {
        let grant_scope = with_optional_ui(
            BTreeSet::from([recipient, Agent::SiteAuditor]),
            cfg.ui_in_bank_east_scope,
        );
        let h = g.add_promise(priority_grant_promise(
            Agent::BankEast,
            2,
            Some(east_sense),
            east_recv,
            east_accept_ui,
            recipient,
            grant_scope,
        ));
        reg.register_id(key, h.id());
        reg.ac.insert(key, h);
    }

    // Bank West superagent (always opaque)
    g.set_opaque(Agent::BankWest, true);
    g.contain(Agent::BankWest, Agent::WestCell1)?;
    let h_wcell = g.add_promise(cell_power_promise(
        Agent::WestCell1,
        Agent::BankWest,
        None,
        600,
    ));
    reg.register_id(PromiseKey::WestCell1Power, h_wcell.id());
    reg.dc.insert(PromiseKey::WestCell1Power, h_wcell);

    let west_sense = g.add_promise(sense_mains_promise(
        Agent::BankWest,
        &[Agent::Lab],
        false,
        true,
    ));
    reg.register_id(PromiseKey::WestSenseMains, west_sense.id());
    reg.sense.insert(PromiseKey::WestSenseMains, west_sense);

    let west_recv = g.add_promise(recv_requests_promise(Agent::BankWest, &[Agent::Lab], true));
    reg.register_id(PromiseKey::WestRecvReqs, west_recv.id());
    reg.accepted_reqs
        .insert(PromiseKey::WestRecvReqs, west_recv);

    let h_wgrant = g.add_promise(priority_grant_promise(
        Agent::BankWest,
        1,
        Some(west_sense),
        west_recv,
        None,
        Agent::Lab,
        [Agent::Lab, Agent::SiteAuditor, Agent::UiConsole],
    ));
    reg.register_id(PromiseKey::WestGrantLab, h_wgrant.id());
    reg.ac.insert(PromiseKey::WestGrantLab, h_wgrant);

    // Hospital
    let hosp_acc_ui = if cfg.hospital_accepts_ui {
        let h = g.add_promise(hospital_accept_ui_promise());
        reg.register_id(PromiseKey::HospitalAcceptUi, h.id());
        reg.acc_shed = Some(h);
        Some(h)
    } else {
        None
    };

    let h_hosp_req = g.add_promise(hospital_request_promise(hosp_acc_ui));
    reg.register_id(PromiseKey::HospitalReq, h_hosp_req.id());
    reg.req.insert(PromiseKey::HospitalReq, h_hosp_req);

    let h_hosp_draw = g.add_promise(draw_power_promise(
        Agent::Hospital,
        BTreeSet::from([Agent::Mains, Agent::BankEast]),
        &[],
        230,
        1,
        1000,
        None,
    ));
    reg.register_id(PromiseKey::HospitalDraw, h_hosp_draw.id());
    reg.drawn.insert(PromiseKey::HospitalDraw, h_hosp_draw);

    if cfg.enable_pierce_cell1 {
        let h_pierce = g.add_promise(draw_power_promise(
            Agent::Hospital,
            BTreeSet::from([Agent::EastCell1]),
            &[],
            48,
            1,
            500,
            None,
        ));
        reg.register_id(PromiseKey::HospitalPierceCell1, h_pierce.id());
        reg.drawn.insert(PromiseKey::HospitalPierceCell1, h_pierce);
    }

    // Clinic
    let clinic_acc_ui = if cfg.clinic_accepts_ui {
        let h = g.add_promise(clinic_accept_ui_promise());
        reg.register_id(PromiseKey::ClinicAcceptUi, h.id());
        reg.acc_strict = Some(h);
        Some(h)
    } else {
        None
    };

    let h_clinic_req = g.add_promise(fixed_request_promise(
        Agent::Clinic,
        Agent::BankEast,
        230,
        800,
        2,
    ));
    reg.register_id(PromiseKey::ClinicReq, h_clinic_req.id());
    reg.req.insert(PromiseKey::ClinicReq, h_clinic_req);

    let h_clinic_draw = g.add_promise(draw_power_promise(
        Agent::Clinic,
        BTreeSet::from([Agent::Mains, Agent::BankEast]),
        &[Agent::Aux],
        230,
        1,
        800,
        clinic_acc_ui,
    ));
    reg.register_id(PromiseKey::ClinicDraw, h_clinic_draw.id());
    reg.drawn.insert(PromiseKey::ClinicDraw, h_clinic_draw);

    let h_clinic_aux = g.add_promise(residual_draw_promise(h_clinic_draw));
    reg.register_id(PromiseKey::ClinicAux, h_clinic_aux.id());
    reg.residual.insert(PromiseKey::ClinicAux, h_clinic_aux);

    let h_clinic_diesel = g.add_promise(failover_diesel_promise(h_clinic_draw));
    reg.register_id(PromiseKey::ClinicDiesel, h_clinic_diesel.id());
    reg.diesel.insert(PromiseKey::ClinicDiesel, h_clinic_diesel);

    // Lab & 12V DC sensor
    let h_lab_req_e = g.add_promise(fixed_request_promise(
        Agent::Lab,
        Agent::BankEast,
        230,
        500,
        3,
    ));
    reg.register_id(PromiseKey::LabReqEast, h_lab_req_e.id());
    reg.req.insert(PromiseKey::LabReqEast, h_lab_req_e);

    let h_lab_req_w = g.add_promise(fixed_request_promise(
        Agent::Lab,
        Agent::BankWest,
        230,
        500,
        1,
    ));
    reg.register_id(PromiseKey::LabReqWest, h_lab_req_w.id());
    reg.req.insert(PromiseKey::LabReqWest, h_lab_req_w);

    let h_lab_draw = g.add_promise(draw_power_promise(
        Agent::Lab,
        BTreeSet::from([Agent::Mains, Agent::BankEast, Agent::BankWest]),
        &[],
        230,
        1,
        500,
        None,
    ));
    reg.register_id(PromiseKey::LabDraw, h_lab_draw.id());
    reg.drawn.insert(PromiseKey::LabDraw, h_lab_draw);

    let h_dc_req = g.add_promise(fixed_request_promise(
        Agent::DcSensor,
        Agent::BankEast,
        12,
        50,
        0,
    ));
    reg.register_id(PromiseKey::DcSensorReq, h_dc_req.id());
    reg.req.insert(PromiseKey::DcSensorReq, h_dc_req);

    // Factory neighbor (separate Mains feeder — proves subjective observer-local α!)
    let h_factory_draw = g.add_promise(draw_power_promise(
        Agent::Factory,
        BTreeSet::from([Agent::Mains]),
        &[],
        230,
        1,
        1500,
        None,
    ));
    reg.register_id(PromiseKey::FactoryDraw, h_factory_draw.id());
    reg.drawn.insert(PromiseKey::FactoryDraw, h_factory_draw);

    // Silent listener hijack attempt (in scope, NOT in target!)
    if cfg.enable_auditor_hijack {
        let h_hijack = g.add_promise(draw_power_promise(
            Agent::SiteAuditor,
            BTreeSet::from([Agent::BankEast]),
            &[],
            230,
            1,
            1000,
            None,
        ));
        reg.register_id(PromiseKey::AuditorHijack, h_hijack.id());
        reg.drawn.insert(PromiseKey::AuditorHijack, h_hijack);
    }

    Ok(GridBuild {
        graph: g,
        registry: reg,
    })
}
