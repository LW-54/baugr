//! Multi-tenant exclusive port leasing with NON-BOOLEAN subjective trust assessments
//! (`V = f32`), independent per-promise payloads (`PortRequest`, `PortLease`,
//! `AcceptedLease`, `AuditRecord`), explicit `+`/`-` acceptance, and a silent-listener
//! auditor (`scope` vs `target`) (`baugr` v0.7).
//!
//! Run with: `cargo run --example tenancy`

use std::collections::BTreeSet;

use baugr::{Polarity, Promise, PromiseGraph};

#[derive(Clone, Debug, PartialEq, Eq)]
struct PortRequest {
    port: u16,
    proto_ver: u8,
    priority: u8,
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

#[derive(Clone, Debug, PartialEq, Eq)]
struct AuditRecord {
    leased_to: &'static str,
    port: u16,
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
        BTreeSet::from([host]),
        PortRequest {
            port,
            proto_ver,
            priority,
        },
    )
}

fn exclusive_grant_promise(
    host: &'static str,
    recipient: &'static str,
    auditor: &'static str,
    port: u16,
    min_proto: u8,
    min_trust: f32,
) -> Promise<&'static str, PortLease, f32> {
    Promise::new(
        host,
        Polarity::Plus,
        BTreeSet::from([recipient]),
        // Silent listener `auditor` observes via `scope` without being in `target`!
        BTreeSet::from([recipient, auditor]),
        move |other| {
            other.polarity() == Polarity::Plus
                && other.target().contains(&host)
                && other.body_is::<PortRequest>()
        },
        move |observed| {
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
            let (_, winner, ver) = candidates.first()?;
            (*winner == recipient).then_some(PortLease {
                leased_to: recipient,
                port,
                proto_ver: *ver,
            })
        },
    )
}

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
        BTreeSet::from([host]),
        move |other| {
            other.polarity() == Polarity::Plus
                && *other.promiser() == host
                && other.target().contains(&tenant)
                && other.body_is::<PortLease>()
        },
        move |observed| {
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

fn audit_leases_promise(auditor: &'static str) -> Promise<&'static str, AuditRecord, f32> {
    Promise::new(
        auditor,
        Polarity::Plus,
        BTreeSet::from([auditor]),
        BTreeSet::from([auditor]),
        |other| other.polarity() == Polarity::Plus && other.body_is::<PortLease>(),
        |observed| {
            observed.iter().find_map(|o| {
                let lease = o.body::<PortLease>()?;
                (o.assessment >= 0.5).then_some(AuditRecord {
                    leased_to: lease.leased_to,
                    port: lease.port,
                })
            })
        },
    )
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut g: PromiseGraph<&'static str, f32> = PromiseGraph::new();
    let tenants = [("t0-untrusted", 0u8), ("t1-alpha", 1), ("t2-beta", 2)];

    for (tenant, prio) in tenants {
        g.add_promise(port_request_promise(tenant, "edge-host", 80, 2, prio));
    }

    let grant_t0 = g.add_promise(exclusive_grant_promise(
        "edge-host",
        "t0-untrusted",
        "sec-audit",
        80,
        2,
        0.80,
    ));
    let grant_t1 = g.add_promise(exclusive_grant_promise(
        "edge-host",
        "t1-alpha",
        "sec-audit",
        80,
        2,
        0.80,
    ));
    let grant_t2 = g.add_promise(exclusive_grant_promise(
        "edge-host",
        "t2-beta",
        "sec-audit",
        80,
        2,
        0.80,
    ));
    let accept_t1 = g.add_promise(accept_lease_promise("t1-alpha", "edge-host", 80, 2));
    let audit = g.add_promise(audit_leases_promise("sec-audit"));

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
    let expected_audit = AuditRecord {
        leased_to: "t1-alpha",
        port: 80,
    };

    if r.get(&grant_t0).is_some()
        || r.get(&grant_t1) != Some(&expected_lease)
        || r.get(&grant_t2).is_some()
        || r.get(&accept_t1) != Some(&expected_accept)
        || r.get(&audit) != Some(&expected_audit)
    {
        return Err("unexpected tenancy resolution".into());
    }

    println!(
        "Exclusive tenancy (trust α ∈ [0,1]): t0={:?}, t1={:?}, t2={:?}, t1_accept={:?}, audit={:?}",
        r.get(&grant_t0),
        r.get(&grant_t1),
        r.get(&grant_t2),
        r.get(&accept_t1),
        r.get(&audit),
    );
    Ok(())
}
