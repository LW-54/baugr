//! Deterministic, verified Promise Theory workloads across realistic domains,
//! scaling ladders, structural corner cases, and agent key types.

use std::sync::OnceLock;

use baugr::{Polarity, Promise, PromiseGraph, PromiseHandle, PromiseId, SstNode, project_sst};

// ── Heterogeneous Domain Payload Types ───────────────────────────────────────

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcPower {
    pub voltage: u16,
    pub watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MainsSense {
    pub healthy: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatteryCharge {
    pub soc_pct: u8,
    pub max_watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadGrant {
    pub watts: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditDigest {
    pub active_sources: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MeshEndpoint {
    pub generation: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecretLease {
    pub epoch: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadyToken {
    pub epoch: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServiceReady {
    pub port: u16,
    pub epoch: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostHealth {
    pub host_idx: usize,
    pub healthy: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FleetStatus {
    pub healthy_hosts: usize,
    pub total_hosts: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayTick {
    pub hop: usize,
}

// ── Workload Descriptor ──────────────────────────────────────────────────────

/// Self-contained constructed workload with probes for fault-sweep & light-cone benchmarks.
pub struct BuiltWorkload<A> {
    pub graph: PromiseGraph<A, bool>,
    pub root_probe: PromiseId,
    pub sink_probe: PromiseId,
    pub toggle_observer: A,
    pub expected_promises: usize,
}

impl<A: Ord + Clone> BuiltWorkload<A> {
    /// Runs a realistic subjective assessment toggle: when `fault` is `true`,
    /// `toggle_observer` assesses `root_probe` as broken (`false`).
    pub fn resolve_sweep(&self, fault: bool) -> baugr::Resolved<A> {
        let obs_target = &self.toggle_observer;
        let probe = self.root_probe;
        self.graph
            .resolve(|obs, p| !(fault && obs == obs_target && p.id() == probe))
            .expect("workload graph must be acyclic")
    }

    /// Runs the identical subjective assessment toggle against a pre-compiled plan.
    pub fn resolve_compiled_sweep(
        &self,
        compiled: &baugr::CompiledGraph<A, bool>,
        fault: bool,
    ) -> baugr::Resolved<A> {
        let obs_target = &self.toggle_observer;
        let probe = self.root_probe;
        compiled.resolve(|obs, p| !(fault && obs == obs_target && p.id() == probe))
    }
}

// ── Static String Pool (avoids heap allocations during `&'static str` benchmarks) ──

static FLEET_STR_POOL: OnceLock<Vec<&'static str>> = OnceLock::new();
static GENERIC_STR_POOL: OnceLock<Vec<&'static str>> = OnceLock::new();

fn fleet_str_key(slot: usize) -> &'static str {
    let pool = FLEET_STR_POOL.get_or_init(|| {
        // Supports up to 250 hosts (4 + 250 * 6 = 1504 agent names).
        let mut names = Vec::with_capacity(4 + 250 * 6);
        names.push("mesh-control");
        names.push("secret-authority");
        names.push("obs-hub");
        names.push("fleet-root");
        for h in 0..250 {
            names.push(Box::leak(format!("host-{h:03}").into_boxed_str()));
            names.push(Box::leak(format!("host-{h:03}/svc-pull").into_boxed_str()));
            names.push(Box::leak(
                format!("host-{h:03}/cred-store").into_boxed_str(),
            ));
            names.push(Box::leak(format!("host-{h:03}/svc-db").into_boxed_str()));
            names.push(Box::leak(format!("host-{h:03}/svc-web").into_boxed_str()));
            names.push(Box::leak(
                format!("host-{h:03}/svc-metrics").into_boxed_str(),
            ));
        }
        names
    });
    pool[slot]
}

fn fleet_string_key(slot: usize) -> String {
    match slot {
        0 => "mesh-control".to_owned(),
        1 => "secret-authority".to_owned(),
        2 => "obs-hub".to_owned(),
        3 => "fleet-root".to_owned(),
        _ => {
            let rem = slot - 4;
            let h = rem / 6;
            match rem % 6 {
                0 => format!("host-{h:03}"),
                1 => format!("host-{h:03}/svc-pull"),
                2 => format!("host-{h:03}/cred-store"),
                3 => format!("host-{h:03}/svc-db"),
                4 => format!("host-{h:03}/svc-web"),
                _ => format!("host-{h:03}/svc-metrics"),
            }
        }
    }
}

fn generic_str_key(idx: usize) -> &'static str {
    let pool = GENERIC_STR_POOL.get_or_init(|| {
        (0..2500)
            .map(|i| -> &'static str { Box::leak(format!("agent-{i:04}").into_boxed_str()) })
            .collect()
    });
    pool[idx]
}

// ── 1. Realistic Domain: Microgrid (24 promises, 10 agents, 2 opaque chambers) ──

pub fn build_microgrid() -> BuiltWorkload<&'static str> {
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();

    for a in [
        "utility",
        "solar-panel",
        "site",
        "battery-vault",
        "cell-a",
        "cell-b",
        "inverter",
        "hvac",
        "server-rack",
        "auditor",
    ] {
        g.add_agent(a);
    }

    // Opaque BatteryVault superagent inside transparent Site.
    g.contain("site", "battery-vault").unwrap();
    g.set_opaque("battery-vault", true);
    g.contain("battery-vault", "cell-a").unwrap();
    g.contain("battery-vault", "cell-b").unwrap();
    g.contain("site", "inverter").unwrap();
    g.contain("site", "hvac").unwrap();
    g.contain("site", "server-rack").unwrap();

    // Stratum 0: External utility mains & solar offers + internal battery cells.
    let mains = g.add_promise(
        Promise::fixed(
            "utility",
            Polarity::Plus,
            ["inverter", "hvac"],
            AcPower {
                voltage: 230,
                watts: 6000,
            },
        )
        .with_scope(["inverter", "hvac", "auditor"]),
    );
    let solar = g.add_promise(
        Promise::fixed(
            "solar-panel",
            Polarity::Plus,
            ["inverter"],
            AcPower {
                voltage: 230,
                watts: 2500,
            },
        )
        .with_scope(["inverter", "auditor"]),
    );

    let cell_a = g.add_promise(
        Promise::fixed(
            "cell-a",
            Polarity::Plus,
            ["battery-vault"],
            BatteryCharge {
                soc_pct: 92,
                max_watts: 1800,
            },
        )
        .with_scope(["battery-vault", "cell-b"]),
    );
    let cell_b = g.add_promise(
        Promise::fixed(
            "cell-b",
            Polarity::Plus,
            ["battery-vault"],
            BatteryCharge {
                soc_pct: 88,
                max_watts: 1800,
            },
        )
        .with_scope(["battery-vault", "cell-a"]),
    );

    // Cell balance check inside opaque vault.
    let cell_a_accept = g.add_promise(Promise::new(
        "cell-a",
        Polarity::Minus,
        ["cell-b"],
        move |o| o.is(cell_b),
        |obs| {
            obs.iter()
                .filter(|o| o.assessment)
                .find_map(|o| o.body::<BatteryCharge>())
                .map(|c| ReadyToken {
                    epoch: u32::from(c.soc_pct),
                })
        },
    ));
    let cell_b_accept = g.add_promise(Promise::new(
        "cell-b",
        Polarity::Minus,
        ["cell-a"],
        move |o| o.is(cell_a),
        |obs| {
            obs.iter()
                .filter(|o| o.assessment)
                .find_map(|o| o.body::<BatteryCharge>())
                .map(|c| ReadyToken {
                    epoch: u32::from(c.soc_pct),
                })
        },
    ));

    // Opaque superagent surface emergence (`battery-vault` observes its interior).
    let vault_power = g.add_promise(
        Promise::new(
            "battery-vault",
            Polarity::Plus,
            ["inverter"],
            move |o| o.is(cell_a) || o.is(cell_b) || o.is(cell_a_accept) || o.is(cell_b_accept),
            |obs| {
                let total_w: u32 = obs
                    .iter()
                    .filter(|o| o.assessment)
                    .filter_map(|o| o.body::<BatteryCharge>())
                    .map(|c| c.max_watts)
                    .sum();
                (total_w > 0).then_some(AcPower {
                    voltage: 230,
                    watts: total_w,
                })
            },
        )
        .with_scope(["inverter", "auditor"]),
    );

    // Inverter bilateral `-` acceptances (Conditional Promise Law).
    let inv_mains_sense = g.add_promise(
        Promise::new(
            "inverter",
            Polarity::Minus,
            ["utility"],
            move |o| o.is(mains),
            |obs| {
                obs.iter()
                    .any(|o| o.assessment && o.body::<AcPower>().is_some())
                    .then_some(MainsSense { healthy: true })
            },
        )
        .with_scope(["utility", "server-rack", "hvac", "auditor"]),
    );
    let inv_solar_sense = g.add_promise(
        Promise::new(
            "inverter",
            Polarity::Minus,
            ["solar-panel"],
            move |o| o.is(solar),
            |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<AcPower>())
                    .cloned()
            },
        )
        .with_scope(["solar-panel", "server-rack", "hvac", "auditor"]),
    );
    let inv_vault_sense = g.add_promise(
        Promise::new(
            "inverter",
            Polarity::Minus,
            ["battery-vault"],
            move |o| o.is(vault_power),
            |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<AcPower>())
                    .cloned()
            },
        )
        .with_scope(["battery-vault", "server-rack", "hvac", "site", "auditor"]),
    );

    // Inverter offers `+AcPower` to critical `server-rack` (mains OR solar OR battery backup).
    let inv_crit_bus = g.add_promise(
        Promise::new(
            "inverter",
            Polarity::Plus,
            ["server-rack"],
            move |o| o.is(inv_mains_sense) || o.is(inv_solar_sense) || o.is(inv_vault_sense),
            |obs| {
                let mains_ok = obs
                    .iter()
                    .any(|o| o.assessment && o.body::<MainsSense>().is_some());
                let backup_w: u32 = obs
                    .iter()
                    .filter(|o| o.assessment)
                    .filter_map(|o| o.body::<AcPower>())
                    .map(|p| p.watts)
                    .sum();
                let watts = if mains_ok { 5000 } else { backup_w };
                (watts >= 1000).then_some(AcPower {
                    voltage: 230,
                    watts,
                })
            },
        )
        .with_scope(["server-rack", "auditor"]),
    );

    // Inverter offers `+AcPower` sheddable bus to `hvac` only when mains or >= 4kW backup.
    let inv_hvac_bus = g.add_promise(
        Promise::new(
            "inverter",
            Polarity::Plus,
            ["hvac"],
            move |o| o.is(inv_mains_sense) || o.is(inv_solar_sense),
            |obs| {
                let mains_ok = obs
                    .iter()
                    .any(|o| o.assessment && o.body::<MainsSense>().is_some());
                mains_ok.then_some(AcPower {
                    voltage: 230,
                    watts: 3000,
                })
            },
        )
        .with_scope(["hvac", "auditor"]),
    );

    // Loads accept power bilaterally.
    let rack_in = g.add_promise(
        Promise::new(
            "server-rack",
            Polarity::Minus,
            ["inverter"],
            move |o| o.is(inv_crit_bus),
            |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<AcPower>())
                    .map(|p| LoadGrant { watts: p.watts })
            },
        )
        .with_scope(["inverter", "site", "auditor"]),
    );
    let hvac_in = g.add_promise(
        Promise::new(
            "hvac",
            Polarity::Minus,
            ["inverter", "utility"],
            move |o| o.is(inv_hvac_bus) || o.is(mains),
            |obs| {
                let w: u32 = obs
                    .iter()
                    .filter(|o| o.assessment)
                    .filter_map(|o| o.body::<AcPower>())
                    .map(|p| p.watts)
                    .sum();
                (w >= 2000).then_some(LoadGrant { watts: w })
            },
        )
        .with_scope(["inverter", "utility", "site", "auditor"]),
    );

    // Loads publish operational readiness to `site`.
    let rack_up = g.add_promise(
        Promise::new(
            "server-rack",
            Polarity::Plus,
            ["site"],
            move |o| o.is(rack_in),
            |obs| {
                obs.iter()
                    .any(|o| o.assessment && o.is_active())
                    .then_some(ServiceReady {
                        port: 443,
                        epoch: 1,
                    })
            },
        )
        .with_scope(["site", "auditor"]),
    );
    let hvac_up = g.add_promise(
        Promise::new(
            "hvac",
            Polarity::Plus,
            ["site"],
            move |o| o.is(hvac_in),
            |obs| {
                obs.iter()
                    .any(|o| o.assessment && o.is_active())
                    .then_some(ServiceReady {
                        port: 502,
                        epoch: 1,
                    })
            },
        )
        .with_scope(["site", "auditor"]),
    );

    // Site-level telemetry & reserve offers (filling out to 24 promises).
    let site_rack_ok = g.add_promise(
        Promise::new(
            "site",
            Polarity::Minus,
            ["server-rack"],
            move |o| o.is(rack_up),
            |obs| {
                obs.iter()
                    .any(|o| o.assessment && o.is_active())
                    .then_some(ReadyToken { epoch: 1 })
            },
        )
        .with_scope(["server-rack", "auditor"]),
    );
    let site_hvac_ok = g.add_promise(
        Promise::new(
            "site",
            Polarity::Minus,
            ["hvac"],
            move |o| o.is(hvac_up),
            |obs| {
                obs.iter()
                    .any(|o| o.assessment && o.is_active())
                    .then_some(ReadyToken { epoch: 1 })
            },
        )
        .with_scope(["hvac", "auditor"]),
    );
    let site_sla = g.add_promise(
        Promise::new(
            "site",
            Polarity::Plus,
            ["auditor"],
            move |o| o.is(site_rack_ok) || o.is(site_hvac_ok),
            |obs| {
                let active = obs.iter().filter(|o| o.assessment && o.is_active()).count();
                (active >= 1).then_some(AuditDigest {
                    active_sources: active,
                })
            },
        )
        .with_scope(["auditor"]),
    );
    let site_reserve_status = g.add_promise(
        Promise::new(
            "site",
            Polarity::Plus,
            ["auditor"],
            move |o| o.is(inv_vault_sense),
            |obs| {
                let active = obs.iter().filter(|o| o.assessment && o.is_active()).count();
                (active >= 1).then_some(ReadyToken { epoch: 2 })
            },
        )
        .with_scope(["auditor"]),
    );

    // Auditor bilateral acceptances + compliance digest.
    let audit_sla = g.add_promise(Promise::new(
        "auditor",
        Polarity::Minus,
        ["site"],
        move |o| o.is(site_sla),
        |obs| {
            obs.iter()
                .filter(|o| o.assessment)
                .find_map(|o| o.body::<AuditDigest>())
                .cloned()
        },
    ));
    let audit_res = g.add_promise(Promise::new(
        "auditor",
        Polarity::Minus,
        ["site"],
        move |o| o.is(site_reserve_status),
        |obs| {
            obs.iter()
                .any(|o| o.assessment && o.is_active())
                .then_some(ReadyToken { epoch: 2 })
        },
    ));
    let audit_report = g.add_promise(Promise::new(
        "auditor",
        Polarity::Plus,
        ["site"],
        move |o| o.is(audit_sla) || o.is(audit_res),
        |obs| {
            let count = obs.iter().filter(|o| o.assessment && o.is_active()).count();
            (count == 2).then_some(AuditDigest {
                active_sources: count,
            })
        },
    ));
    let site_ack = g.add_promise(Promise::new(
        "site",
        Polarity::Minus,
        ["auditor"],
        move |o| o.is(audit_report),
        |obs| {
            obs.iter()
                .any(|o| o.assessment && o.is_active())
                .then_some(ReadyToken { epoch: 99 })
        },
    ));

    BuiltWorkload {
        graph: g,
        root_probe: mains.id(),
        sink_probe: site_ack.id(),
        toggle_observer: "inverter",
        expected_promises: 24,
    }
}

// ── 2. Realistic Fleet Topology (Polymorphic over Agent Key Type A) ──────────

/// Builds a realistic multi-host fleet with `n_hosts` opaque host superagents,
/// 6 agents per host (`10 * n_hosts + 4` promises, 10 causal strata, zero lint warnings).
pub fn build_fleet_generic<A, K>(n_hosts: usize, key: K) -> BuiltWorkload<A>
where
    A: Ord + Clone + core::fmt::Debug + Send + Sync + 'static,
    K: Fn(usize) -> A,
{
    assert!(n_hosts >= 1);
    let mut g: PromiseGraph<A, bool> = PromiseGraph::new();

    let mesh_ctrl = key(0);
    let secret_auth = key(1);
    let obs_hub = key(2);
    let fleet_root = key(3);

    g.add_agent(mesh_ctrl.clone());
    g.add_agent(secret_auth.clone());
    g.add_agent(obs_hub.clone());
    g.add_agent(fleet_root.clone());

    let mut host_agents = Vec::with_capacity(n_hosts);
    for h in 0..n_hosts {
        let base = 4 + h * 6;
        let host = key(base);
        g.add_agent(host.clone());
        g.set_opaque(host.clone(), true);
        for offset in 1..6 {
            let child = key(base + offset);
            g.contain(host.clone(), child).unwrap();
        }
        host_agents.push(host);
    }

    // Global stratum-0 offers targeting every host surface.
    let mut global_scope = host_agents.clone();
    global_scope.push(fleet_root.clone());

    let g_mesh = g.add_promise(
        Promise::fixed(
            mesh_ctrl.clone(),
            Polarity::Plus,
            host_agents.clone(),
            MeshEndpoint { generation: 42 },
        )
        .with_scope(global_scope.clone()),
    );
    let g_sec = g.add_promise(
        Promise::fixed(
            secret_auth.clone(),
            Polarity::Plus,
            host_agents.clone(),
            SecretLease { epoch: 7 },
        )
        .with_scope(global_scope),
    );

    let mut host_health_handles: Vec<PromiseHandle<HostHealth>> = Vec::with_capacity(n_hosts);

    for (h, host) in host_agents.iter().enumerate() {
        let base = 4 + h * 6;
        let svc_pull = key(base + 1);
        let cred_store = key(base + 2);
        let svc_db = key(base + 3);
        let svc_web = key(base + 4);
        let svc_metrics = key(base + 5);

        // 1. Host accepts mesh offer bilaterally.
        let h_mesh_in = g.add_promise(
            Promise::new(
                host.clone(),
                Polarity::Minus,
                [mesh_ctrl.clone()],
                move |o| o.is(g_mesh),
                |obs| {
                    obs.iter()
                        .filter(|o| o.assessment)
                        .find_map(|o| o.body::<MeshEndpoint>())
                        .map(|m| ReadyToken {
                            epoch: m.generation,
                        })
                },
            )
            .with_scope([
                mesh_ctrl.clone(),
                svc_pull.clone(),
                svc_web.clone(),
                svc_metrics.clone(),
            ]),
        );

        // 2. Host accepts secret lease bilaterally.
        let h_sec_in = g.add_promise(
            Promise::new(
                host.clone(),
                Polarity::Minus,
                [secret_auth.clone()],
                move |o| o.is(g_sec),
                |obs| {
                    obs.iter()
                        .filter(|o| o.assessment)
                        .find_map(|o| o.body::<SecretLease>())
                        .map(|s| ReadyToken { epoch: s.epoch })
                },
            )
            .with_scope([secret_auth.clone(), cred_store.clone()]),
        );

        // 3. Host forwards mesh availability into its opaque interior.
        let h_mesh_fwd = g.add_promise(Promise::new(
            host.clone(),
            Polarity::Plus,
            [svc_pull.clone(), svc_web.clone(), svc_metrics.clone()],
            move |o| o.is(h_mesh_in),
            |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<ReadyToken>())
                    .map(|t| MeshEndpoint {
                        generation: t.epoch,
                    })
            },
        ));

        // 4. Host forwards credentials to interior `cred-store`.
        let h_cred_fwd = g.add_promise(Promise::new(
            host.clone(),
            Polarity::Plus,
            [cred_store.clone()],
            move |o| o.is(h_sec_in),
            |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<ReadyToken>())
                    .map(|t| SecretLease { epoch: t.epoch })
            },
        ));

        // 5. Interior `cred-store` accepts forwarded lease.
        let int_cred_in = g.add_promise(
            Promise::new(
                cred_store.clone(),
                Polarity::Minus,
                [host.clone()],
                move |o| o.is(h_cred_fwd),
                |obs| {
                    obs.iter()
                        .filter(|o| o.assessment)
                        .find_map(|o| o.body::<SecretLease>())
                        .map(|s| ReadyToken { epoch: s.epoch })
                },
            )
            .with_scope([host.clone(), svc_db.clone()]),
        );

        // 6. Interior `cred-store` offers secret material to `svc-db`.
        let int_cred_pub = g.add_promise(Promise::new(
            cred_store.clone(),
            Polarity::Plus,
            [svc_db.clone()],
            move |o| o.is(int_cred_in),
            |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<ReadyToken>())
                    .map(|t| SecretLease { epoch: t.epoch })
            },
        ));

        // 7. Interior `svc-db` accepts secret lease.
        let int_db_in = g.add_promise(
            Promise::new(
                svc_db.clone(),
                Polarity::Minus,
                [cred_store.clone()],
                move |o| o.is(int_cred_pub),
                |obs| {
                    obs.iter()
                        .filter(|o| o.assessment)
                        .find_map(|o| o.body::<SecretLease>())
                        .map(|s| ReadyToken { epoch: s.epoch })
                },
            )
            .with_scope([cred_store.clone(), svc_web.clone()]),
        );

        // 8. Interior `svc-db` offers database readiness to `svc-web`.
        let int_db_out = g.add_promise(Promise::new(
            svc_db.clone(),
            Polarity::Plus,
            [svc_web.clone()],
            move |o| o.is(int_db_in),
            |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<ReadyToken>())
                    .map(|t| ServiceReady {
                        port: 5432,
                        epoch: t.epoch,
                    })
            },
        ));

        // 9. Interior `svc-web` accepts both `svc-db` AND `host` mesh forward.
        let int_web = g.add_promise(
            Promise::new(
                svc_web.clone(),
                Polarity::Minus,
                [svc_db.clone(), host.clone()],
                move |o| o.is(int_db_out) || o.is(h_mesh_fwd),
                |obs| {
                    let db_ok = obs
                        .iter()
                        .any(|o| o.assessment && o.body::<ServiceReady>().is_some());
                    let mesh_ok = obs
                        .iter()
                        .any(|o| o.assessment && o.body::<MeshEndpoint>().is_some());
                    (db_ok && mesh_ok).then_some(ServiceReady {
                        port: 8080,
                        epoch: 1,
                    })
                },
            )
            .with_scope([svc_db.clone(), host.clone()]),
        );

        // 10. Opaque host surface emergence: `host` observes `int_web` via containment boundary.
        let h_health = g.add_promise(Promise::new(
            host.clone(),
            Polarity::Plus,
            [fleet_root.clone(), obs_hub.clone()],
            move |o| o.is(int_web),
            move |obs| {
                let ok = obs
                    .iter()
                    .any(|o| o.assessment && o.body::<ServiceReady>().is_some());
                ok.then_some(HostHealth {
                    host_idx: h,
                    healthy: true,
                })
            },
        ));
        host_health_handles.push(h_health);
    }

    // Global sinks observing every host's surface health.
    let _g_obs = g.add_promise(Promise::new(
        obs_hub,
        Polarity::Minus,
        host_agents.clone(),
        |o| o.body_is::<HostHealth>(),
        move |obs| {
            let healthy = obs
                .iter()
                .filter(|o| o.assessment && o.body::<HostHealth>().is_some())
                .count();
            (healthy > 0).then_some(AuditDigest {
                active_sources: healthy,
            })
        },
    ));

    let g_fleet = g.add_promise(Promise::new(
        fleet_root,
        Polarity::Minus,
        host_agents.clone(),
        |o| o.body_is::<HostHealth>(),
        move |obs| {
            let healthy = obs
                .iter()
                .filter(|o| o.assessment && o.body::<HostHealth>().is_some())
                .count();
            (healthy == n_hosts).then_some(FleetStatus {
                healthy_hosts: healthy,
                total_hosts: n_hosts,
            })
        },
    ));

    BuiltWorkload {
        graph: g,
        root_probe: g_mesh.id(),
        sink_probe: g_fleet.id(),
        toggle_observer: host_agents[0].clone(),
        expected_promises: 10 * n_hosts + 4,
    }
}

pub fn build_fleet_str(n_hosts: usize) -> BuiltWorkload<&'static str> {
    build_fleet_generic(n_hosts, fleet_str_key)
}

pub fn build_fleet_u32(n_hosts: usize) -> BuiltWorkload<u32> {
    build_fleet_generic(n_hosts, |slot| slot as u32)
}

pub fn build_fleet_string(n_hosts: usize) -> BuiltWorkload<String> {
    build_fleet_generic(n_hosts, fleet_string_key)
}

// ── 3. Corner Case: Deep Causal Chain (maximum strata = N) ───────────────────

/// Builds a linear bilateral chain of `n` promises across `n` agents (`n >= 2`),
/// producing exact topological depth `n` (stratum `0..n`).
pub fn build_chain(n: usize) -> BuiltWorkload<&'static str> {
    assert!(n >= 2);
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();

    for i in 0..n {
        g.add_agent(generic_str_key(i));
    }

    let first = g.add_promise(Promise::fixed(
        generic_str_key(0),
        Polarity::Plus,
        [generic_str_key(1)],
        RelayTick { hop: 0 },
    ));
    let mut prev = first;

    for i in 1..n {
        let cur_agent = generic_str_key(i);
        let prev_agent = generic_str_key(i - 1);
        let polarity = if i % 2 == 1 {
            Polarity::Minus
        } else {
            Polarity::Plus
        };

        let mut targets = vec![prev_agent];
        if i + 1 < n {
            targets.push(generic_str_key(i + 1));
        }

        let watch = prev;
        prev = g.add_promise(Promise::new(
            cur_agent,
            polarity,
            targets,
            move |o| o.is(watch),
            move |obs| {
                obs.iter()
                    .filter(|o| o.assessment)
                    .find_map(|o| o.body::<RelayTick>())
                    .map(|t| RelayTick { hop: t.hop + 1 })
            },
        ));
    }

    BuiltWorkload {
        graph: g,
        root_probe: first.id(),
        sink_probe: prev.id(),
        toggle_observer: generic_str_key(1),
        expected_promises: n,
    }
}

// ── 4. Corner Case: Wide Fan-Out Hub (stress-tests O(|P|^2) deps & large BTreeSet) ──

/// Builds 1 hub offering 4 `+` promises targeted at `n_leaves` leaf agents,
/// each leaf accepting `-` and offering `+` back to an aggregator sink (`2 * n_leaves + 5` promises).
pub fn build_wide_hub(n_leaves: usize) -> BuiltWorkload<&'static str> {
    assert!(n_leaves >= 2);
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();

    let hub = "hub-core";
    let agg = "hub-sink";
    g.add_agent(hub);
    g.add_agent(agg);

    let leaves: Vec<&'static str> = (0..n_leaves).map(generic_str_key).collect();
    for &leaf in &leaves {
        g.add_agent(leaf);
    }

    let mut hub_offers = Vec::with_capacity(4);
    for ch in 0..4u32 {
        let h = g.add_promise(Promise::fixed(
            hub,
            Polarity::Plus,
            leaves.iter().copied(),
            MeshEndpoint { generation: ch + 1 },
        ));
        hub_offers.push(h);
    }

    let primary_offer = hub_offers[0];

    for (idx, &leaf) in leaves.iter().enumerate() {
        let watch = hub_offers[idx % hub_offers.len()];
        let leaf_in = g.add_promise(
            Promise::new(
                leaf,
                Polarity::Minus,
                [hub],
                move |o| o.is(watch),
                |obs| {
                    obs.iter()
                        .filter(|o| o.assessment)
                        .find_map(|o| o.body::<MeshEndpoint>())
                        .map(|m| ReadyToken {
                            epoch: m.generation,
                        })
                },
            )
            .with_scope([hub, agg]),
        );

        let _leaf_out = g.add_promise(Promise::new(
            leaf,
            Polarity::Plus,
            [agg],
            move |o| o.is(leaf_in),
            move |obs| {
                obs.iter()
                    .any(|o| o.assessment && o.is_active())
                    .then_some(HostHealth {
                        host_idx: idx,
                        healthy: true,
                    })
            },
        ));
    }

    let sink = g.add_promise(Promise::new(
        agg,
        Polarity::Minus,
        leaves.iter().copied(),
        |o| o.body_is::<HostHealth>(),
        move |obs| {
            let count = obs
                .iter()
                .filter(|o| o.assessment && o.body::<HostHealth>().is_some())
                .count();
            (count == n_leaves).then_some(FleetStatus {
                healthy_hosts: count,
                total_hosts: n_leaves,
            })
        },
    ));

    BuiltWorkload {
        graph: g,
        root_probe: primary_offer.id(),
        sink_probe: sink.id(),
        toggle_observer: leaves[0],
        expected_promises: 2 * n_leaves + 5,
    }
}

// ── 5. Corner Case: Deep Nested Opaque Chambers ──────────────────────────────

/// Builds a containment tower of `depth` nested superagents (alternating opaque/transparent),
/// each hosting `width` sibling leaves communicating bilaterally inside their chamber,
/// plus upward surface emergence from deepest chamber to root (`depth * (2 * width + 1)` promises).
pub fn build_deep_chambers(depth: usize, width: usize) -> BuiltWorkload<&'static str> {
    assert!(depth >= 2 && width >= 1);
    let mut g: PromiseGraph<&'static str, bool> = PromiseGraph::new();

    let mut levels = Vec::with_capacity(depth);
    let mut next_id = 0usize;

    for d in 0..depth {
        let lvl = generic_str_key(next_id);
        next_id += 1;
        g.add_agent(lvl);
        if d % 2 == 1 {
            g.set_opaque(lvl, true);
        }
        if d > 0 {
            g.contain(levels[d - 1], lvl).unwrap();
        }
        levels.push(lvl);
    }

    let mut root_probe = None;
    let mut child_surface: Option<PromiseHandle<RelayTick>> = None;

    // Build bottom-up so each enclosing superagent observes its immediate child level's surface.
    for d in (0..depth).rev() {
        let lvl = levels[d];
        let mut level_leaves = Vec::with_capacity(width);
        for _ in 0..width {
            let leaf = generic_str_key(next_id);
            next_id += 1;
            g.contain(lvl, leaf).unwrap();
            level_leaves.push(leaf);
        }

        let mut leaf_sinks = Vec::with_capacity(width);
        for (w, &leaf) in level_leaves.iter().enumerate() {
            let peer = level_leaves[(w + 1) % width];
            let offer = g.add_promise(
                Promise::fixed(leaf, Polarity::Plus, [peer, lvl], RelayTick { hop: d })
                    .with_scope([peer, lvl]),
            );
            if root_probe.is_none() {
                root_probe = Some(offer.id());
            }
            let accept = g.add_promise(
                Promise::new(
                    leaf,
                    Polarity::Minus,
                    [lvl],
                    move |o| o.is(offer),
                    move |obs| {
                        obs.iter()
                            .any(|o| o.assessment && o.is_active())
                            .then_some(RelayTick { hop: d })
                    },
                )
                .with_scope([lvl]),
            );
            leaf_sinks.push(accept);
        }

        let watch_child = child_surface;
        let targets: Vec<&'static str> = if d > 0 { vec![levels[d - 1]] } else { vec![] };
        let scope: Vec<&'static str> = if d > 0 { vec![levels[d - 1]] } else { vec![] };
        let surface = g.add_promise(
            Promise::new(
                lvl,
                Polarity::Plus,
                targets,
                move |o| {
                    leaf_sinks.iter().any(|h| o.is(*h)) || watch_child.is_some_and(|c| o.is(c))
                },
                move |obs| {
                    let active = obs.iter().filter(|o| o.assessment && o.is_active()).count();
                    (active > 0).then_some(RelayTick { hop: active })
                },
            )
            .with_scope(scope),
        );
        child_surface = Some(surface);
    }

    BuiltWorkload {
        graph: g,
        root_probe: root_probe.unwrap(),
        sink_probe: child_surface.unwrap().id(),
        toggle_observer: levels[depth - 1],
        expected_promises: depth * (2 * width + 1),
    }
}

/// Runs the complete CI one-shot pipeline (`lint` + `resolve` + `project_sst` + light cones).
pub fn run_ci_pipeline<A: Ord + Clone>(w: &BuiltWorkload<A>) -> (usize, bool, usize, usize) {
    let diags = w.graph.lint().len();
    let res = w.resolve_sweep(false);
    let sink_active = res.is_active(w.sink_probe);
    let sst = project_sst(&w.graph);
    let fwd = sst
        .forward_causal_cone(&SstNode::Promise(w.root_probe))
        .len();
    let rev = sst
        .reverse_causal_cone(&SstNode::Promise(w.sink_probe))
        .len();
    (diags, sink_active, fwd, rev)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn microgrid_is_valid_and_live() {
        let w = build_microgrid();
        assert_eq!(w.graph.promises().count(), w.expected_promises);
        assert!(w.graph.lint().is_empty(), "lint: {:?}", w.graph.lint());
        let ok = w.resolve_sweep(false);
        assert!(ok.is_active(w.sink_probe));
        let (diags, active, fwd, rev) = run_ci_pipeline(&w);
        assert_eq!(diags, 0);
        assert!(active);
        assert!(fwd > 1);
        assert!(rev > 5);
    }

    #[test]
    fn fleet_key_variants_match_and_pass_lint() {
        let ws = build_fleet_str(15);
        let wu = build_fleet_u32(15);
        let wg = build_fleet_string(15);

        for (p_cnt, lint_len, ok_active, fault_active) in [
            (
                ws.graph.promises().count(),
                ws.graph.lint().len(),
                ws.resolve_sweep(false).is_active(ws.sink_probe),
                ws.resolve_sweep(true).is_active(ws.sink_probe),
            ),
            (
                wu.graph.promises().count(),
                wu.graph.lint().len(),
                wu.resolve_sweep(false).is_active(wu.sink_probe),
                wu.resolve_sweep(true).is_active(wu.sink_probe),
            ),
            (
                wg.graph.promises().count(),
                wg.graph.lint().len(),
                wg.resolve_sweep(false).is_active(wg.sink_probe),
                wg.resolve_sweep(true).is_active(wg.sink_probe),
            ),
        ] {
            assert_eq!(p_cnt, 154);
            assert_eq!(lint_len, 0);
            assert!(ok_active, "optimistic fleet must be healthy");
            assert!(!fault_active, "fault on host-000 mesh must drop fleet sink");
        }
    }

    #[test]
    fn corner_cases_are_valid_and_live() {
        let c = build_chain(32);
        assert_eq!(c.graph.promises().count(), 32);
        assert!(
            c.graph.lint().is_empty(),
            "chain lint: {:?}",
            c.graph.lint()
        );
        let strata = c.graph.stratify().unwrap();
        assert_eq!(strata.values().copied().max(), Some(31));
        assert!(c.resolve_sweep(false).is_active(c.sink_probe));
        assert!(!c.resolve_sweep(true).is_active(c.sink_probe));

        let h = build_wide_hub(64);
        assert_eq!(h.graph.promises().count(), 133);
        assert!(h.graph.lint().is_empty(), "hub lint: {:?}", h.graph.lint());
        assert!(h.resolve_sweep(false).is_active(h.sink_probe));
        assert!(!h.resolve_sweep(true).is_active(h.sink_probe));

        let d = build_deep_chambers(16, 2);
        assert_eq!(d.graph.promises().count(), 80);
        assert!(d.graph.lint().is_empty(), "deep lint: {:?}", d.graph.lint());
        assert!(d.resolve_sweep(false).is_active(d.sink_probe));
    }
}
