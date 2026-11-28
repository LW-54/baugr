//! Multi-tenant exclusive port leasing with NON-BOOLEAN subjective trust assessments
//! (`V = f32`), Bilateral Promise Law (`-recv_reqs` -> `+exclusive_grant` <-> `-accept_lease`),
//! silent-listener `scope \ target` visibility, and blocked untargeted lease hijacking (`baugr` v0.8).
//!
//! Run with: `cargo run --example tenancy`

use std::collections::BTreeSet;

use baugr::{Observed, Polarity, Promise, PromiseGraph, PromiseHandle};

#[derive(Clone, Debug, PartialEq, Eq)]
struct PortRequest {
    port: u16,
    proto_ver: u8,
    priority: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SelectedWinner {
    winner: &'static str,
    port: u16,
    proto_ver: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PortLease {
    leased_to: &'static str,
    port: u16,
    proto_ver: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AcceptedLease {
    port: u16,
    proto_ver: u8,
}

fn port_request_promise(
    tenant: &'static str,
    host: &'static str,
    port: u16,
    proto_ver: u8,
    priority: u8,
) -> Promise<&'static str, PortRequest, f32> {
    Promise::fixed(
        tenant,
        Polarity::Plus,
        BTreeSet::from([host]),
        PortRequest {
            port,
            proto_ver,
            priority,
        },
    )
}

/// Host's explicit `-` acceptance promise evaluating incoming requests under continuous trust `f32`.
fn accept_requests_promise(
    host: &'static str,
    tenants: &[&'static str],
    port: u16,
    min_proto: u8,
    min_trust: f32,
) -> Promise<&'static str, SelectedWinner, f32> {
    let target: BTreeSet<&'static str> = tenants.iter().copied().collect();
    Promise::new(
        host,
        Polarity::Minus,
        target,
        |other| other.body_is::<PortRequest>(),
        move |observed: &[Observed<'_, _, f32>]| {
            let mut candidates: Vec<(u8, &'static str, u8)> = observed
                .iter()
                .filter_map(|o| {
                    if o.assessment >= min_trust
                        && let Some(req) = o.body::<PortRequest>()
                        && req.port == port
                        && req.proto_ver >= min_proto
                    {
                        Some((req.priority, *o.promise.promiser(), req.proto_ver))
                    } else {
                        None
                    }
                })
                .collect();
            candidates.sort_by(|(p1, a1, _), (p2, a2, _)| p1.cmp(p2).then_with(|| a1.cmp(a2)));
            let &(_, winner, proto_ver) = candidates.first()?;
            Some(SelectedWinner {
                winner,
                port,
                proto_ver,
            })
        },
    )
}

/// Host's `+` exclusive lease offer conditioned strictly on its own `-accept_requests` promise.
fn exclusive_grant_promise(
    host: &'static str,
    selection: PromiseHandle<SelectedWinner>,
    recipient: &'static str,
    auditor: &'static str,
) -> Promise<&'static str, PortLease, f32> {
    Promise::new(
        host,
        Polarity::Plus,
        BTreeSet::from([recipient]),
        move |other| other.is(&selection),
        move |observed: &[Observed<'_, _, f32>]| {
            let sel = observed
                .iter()
                .find_map(|o| (o.assessment >= 0.5).then(|| o.body::<SelectedWinner>())?)?;
            (sel.winner == recipient).then_some(PortLease {
                leased_to: recipient,
                port: sel.port,
                proto_ver: sel.proto_ver,
            })
        },
    )
    // Silent listener `auditor` is in `scope` (can observe) but NOT in `target` (cannot bind)!
    .with_scope(BTreeSet::from([recipient, auditor]))
}

/// Tenant's `-` voluntary acceptance of a `+PortLease` addressed to it.
fn accept_lease_promise(
    tenant: &'static str,
    host: &'static str,
    port: u16,
    min_proto: u8,
) -> Promise<&'static str, AcceptedLease, f32> {
    Promise::new(
        tenant,
        Polarity::Minus,
        BTreeSet::from([host]),
        |other| other.body_is::<PortLease>(),
        move |observed: &[Observed<'_, _, f32>]| {
            observed.iter().find_map(|o| {
                let lease = o.body::<PortLease>()?;
                (o.assessment >= 0.5 && lease.port == port && lease.proto_ver >= min_proto)
                    .then_some(AcceptedLease {
                        port: lease.port,
                        proto_ver: lease.proto_ver,
                    })
            })
        },
    )
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut g: PromiseGraph<&'static str, f32> = PromiseGraph::new();
    g.add_agent("sec-audit");
    let tenants = [("t0-untrusted", 0u8), ("t1-alpha", 1), ("t2-beta", 2)];
    let tenant_names = ["t0-untrusted", "t1-alpha", "t2-beta"];

    for (tenant, prio) in tenants {
        g.add_promise(port_request_promise(tenant, "edge-host", 80, 2, prio));
    }

    let selection = g.add_promise(accept_requests_promise(
        "edge-host",
        &tenant_names,
        80,
        2,
        0.80,
    ));
    let grant_t0 = g.add_promise(exclusive_grant_promise(
        "edge-host",
        selection,
        "t0-untrusted",
        "sec-audit",
    ));
    let grant_t1 = g.add_promise(exclusive_grant_promise(
        "edge-host",
        selection,
        "t1-alpha",
        "sec-audit",
    ));
    let grant_t2 = g.add_promise(exclusive_grant_promise(
        "edge-host",
        selection,
        "t2-beta",
        "sec-audit",
    ));
    let accept_t1 = g.add_promise(accept_lease_promise("t1-alpha", "edge-host", 80, 2));
    // Even though `sec-audit` is in `scope(grant_t1)`, target enforcement prevents hijacking it!
    let audit_hijack = g.add_promise(accept_lease_promise("sec-audit", "edge-host", 80, 2));

    if !g.lint().is_empty() {
        return Err(format!("unexpected diagnostics: {:?}", g.lint()).into());
    }

    // Continuous trust α: `edge-host` trusts `t0-untrusted` only at 0.35 (< 0.80), so `t1` wins!
    let r = g.resolve(|obs, p| {
        if *obs == "edge-host" && *p.promiser() == "t0-untrusted" {
            0.35
        } else {
            0.95
        }
    })?;

    let expected_lease = PortLease {
        leased_to: "t1-alpha",
        port: 80,
        proto_ver: 2,
    };
    let expected_accept = AcceptedLease {
        port: 80,
        proto_ver: 2,
    };

    if r.get(&grant_t0).is_some()
        || r.get(&grant_t1) != Some(&expected_lease)
        || r.get(&grant_t2).is_some()
        || r.get(&accept_t1) != Some(&expected_accept)
        || r.is_active(audit_hijack)
        || !g.can_observe(&"sec-audit", grant_t1)
    {
        return Err("unexpected tenancy resolution".into());
    }

    println!(
        "Exclusive tenancy (trust α ∈ [0,1]): t0={:?}, t1={:?}, t2={:?}, t1_accept={:?}, auditor_observes={}, hijack_blocked={}",
        r.get(&grant_t0),
        r.get(&grant_t1),
        r.get(&grant_t2),
        r.get(&accept_t1),
        g.can_observe(&"sec-audit", grant_t1),
        !r.is_active(audit_hijack),
    );
    Ok(())
}
