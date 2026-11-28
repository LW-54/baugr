//! Multi-tenant exclusive port leasing with NON-BOOLEAN subjective trust assessments
//! (`type Assessment = f32`), explicit `+`/`-` complementary acceptance, and a
//! silent-listener auditor (`scope` vs `target`) (`baugr` v0.6).
//!
//! Run with: `cargo run --example tenancy`

use std::collections::BTreeSet;

use baugr::{Polarity, Promise, PromiseGraph};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CloudAgent {
    Host(&'static str),
    Tenant { name: &'static str, priority: u8 },
    Auditor(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CloudBody {
    PortRequest { port: u16, proto_ver: u8 },
    PortLease { port: u16, proto_ver: u8 },
    AcceptedLease { port: u16, proto_ver: u8 },
    AuditRecord { leased_to: &'static str, port: u16 },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CloudKind {
    RequestPort {
        port: u16,
        proto_ver: u8,
    },
    ExclusiveGrant {
        port: u16,
        min_proto: u8,
        min_trust_pct: u8, // integer percentage for `Ord`
        recipient: CloudAgent,
    },
    AcceptLease {
        port: u16,
        min_proto: u8,
    },
    AuditLeases,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct CloudPromise {
    promiser: CloudAgent,
    polarity: Polarity,
    target: BTreeSet<CloudAgent>,
    scope: BTreeSet<CloudAgent>,
    kind: CloudKind,
}

impl Promise for CloudPromise {
    type Agent = CloudAgent;
    type Body = CloudBody;
    /// Non-boolean continuous trust score `α(observer, promise) ∈ [0.0, 1.0]`!
    type Assessment = f32;

    fn promiser(&self) -> &CloudAgent {
        &self.promiser
    }

    fn polarity(&self) -> Polarity {
        self.polarity
    }

    fn target(&self) -> &BTreeSet<CloudAgent> {
        &self.target
    }

    fn scope(&self) -> &BTreeSet<CloudAgent> {
        &self.scope
    }

    fn observes(&self, other: &Self) -> bool {
        if other == self {
            return false;
        }
        match self.kind {
            CloudKind::RequestPort { .. } => false,
            CloudKind::ExclusiveGrant { .. } => {
                other.polarity == Polarity::Plus
                    && other.target.contains(&self.promiser)
                    && matches!(other.kind, CloudKind::RequestPort { .. })
            }
            CloudKind::AcceptLease { .. } => {
                other.polarity == Polarity::Plus
                    && other.target.contains(&self.promiser)
                    && matches!(other.kind, CloudKind::ExclusiveGrant { .. })
            }
            CloudKind::AuditLeases => {
                // Silent listener observes grants in its scope even though NOT in `target`!
                other.polarity == Polarity::Plus
                    && matches!(other.kind, CloudKind::ExclusiveGrant { .. })
            }
        }
    }

    fn eval(&self, observed: &[(&Self, Option<&CloudBody>, f32)]) -> Option<CloudBody> {
        match &self.kind {
            CloudKind::RequestPort { port, proto_ver } => Some(CloudBody::PortRequest {
                port: *port,
                proto_ver: *proto_ver,
            }),
            CloudKind::ExclusiveGrant {
                port,
                min_proto,
                min_trust_pct,
                recipient,
            } => {
                let threshold = f32::from(*min_trust_pct) / 100.0;
                // Deterministic priority winner among trusted, protocol-compatible requests for `port`.
                let mut candidates: Vec<(u8, &CloudAgent, u8)> = observed
                    .iter()
                    .filter_map(|(pr, body, trust)| {
                        if *trust >= threshold
                            && let Some(CloudBody::PortRequest {
                                port: rp,
                                proto_ver,
                            }) = body
                            && *rp == *port
                            && *proto_ver >= *min_proto
                            && let CloudAgent::Tenant { priority, .. } = pr.promiser
                        {
                            Some((priority, &pr.promiser, *proto_ver))
                        } else {
                            None
                        }
                    })
                    .collect();
                candidates.sort_by(|(p1, a1, _), (p2, a2, _)| p1.cmp(p2).then_with(|| a1.cmp(a2)));
                let (_, winner, ver) = candidates.first()?;
                (*winner == recipient).then_some(CloudBody::PortLease {
                    port: *port,
                    proto_ver: *ver,
                })
            }
            CloudKind::AcceptLease { port, min_proto } => {
                observed.iter().find_map(|(_, body, trust)| match body {
                    Some(CloudBody::PortLease {
                        port: lp,
                        proto_ver,
                    }) if *trust >= 0.5 && *lp == *port && *proto_ver >= *min_proto => {
                        Some(CloudBody::AcceptedLease {
                            port: *lp,
                            proto_ver: *proto_ver,
                        })
                    }
                    _ => None,
                })
            }
            CloudKind::AuditLeases => observed.iter().find_map(|(pr, body, trust)| {
                if *trust >= 0.5
                    && let Some(CloudBody::PortLease { port, .. }) = body
                    && let CloudKind::ExclusiveGrant {
                        recipient: CloudAgent::Tenant { name, .. },
                        ..
                    } = &pr.kind
                {
                    Some(CloudBody::AuditRecord {
                        leased_to: name,
                        port: *port,
                    })
                } else {
                    None
                }
            }),
        }
    }
}

struct TenancyHandles {
    graph: PromiseGraph<CloudPromise>,
    host: CloudAgent,
    untrusted_t0: CloudAgent,
    grant_t0: CloudPromise,
    grant_t1: CloudPromise,
    grant_t2: CloudPromise,
    accept_t1: CloudPromise,
    audit: CloudPromise,
}

fn build_tenancy() -> Result<TenancyHandles, Box<dyn std::error::Error>> {
    let host = CloudAgent::Host("edge-host");
    let untrusted_t0 = CloudAgent::Tenant {
        name: "t0-untrusted",
        priority: 0,
    };
    let t1 = CloudAgent::Tenant {
        name: "t1-alpha",
        priority: 1,
    };
    let t2 = CloudAgent::Tenant {
        name: "t2-beta",
        priority: 2,
    };
    let auditor = CloudAgent::Auditor("sec-audit");

    let mut g = PromiseGraph::new();
    for tenant in [&untrusted_t0, &t1, &t2] {
        g.add_promise(CloudPromise {
            promiser: tenant.clone(),
            polarity: Polarity::Plus,
            target: BTreeSet::from([host.clone()]),
            scope: BTreeSet::from([host.clone()]),
            kind: CloudKind::RequestPort {
                port: 80,
                proto_ver: 2,
            },
        });
    }

    let mut grants = Vec::new();
    for tenant in [&untrusted_t0, &t1, &t2] {
        let grant = CloudPromise {
            promiser: host.clone(),
            polarity: Polarity::Plus,
            target: BTreeSet::from([tenant.clone()]),
            // Silent listener `auditor` observes via `scope` without being in `target`!
            scope: BTreeSet::from([tenant.clone(), auditor.clone()]),
            kind: CloudKind::ExclusiveGrant {
                port: 80,
                min_proto: 2,
                min_trust_pct: 80,
                recipient: tenant.clone(),
            },
        };
        g.add_promise(grant.clone());
        grants.push(grant);
    }

    let [grant_t0, grant_t1, grant_t2]: [CloudPromise; 3] =
        grants.try_into().map_err(|_| "expected 3 tenant grants")?;

    let accept_t1 = CloudPromise {
        promiser: t1,
        polarity: Polarity::Minus,
        target: BTreeSet::from([host.clone()]),
        scope: BTreeSet::from([host.clone()]),
        kind: CloudKind::AcceptLease {
            port: 80,
            min_proto: 2,
        },
    };
    g.add_promise(accept_t1.clone());

    let audit = CloudPromise {
        promiser: auditor.clone(),
        polarity: Polarity::Plus,
        target: BTreeSet::from([auditor.clone()]),
        scope: BTreeSet::from([auditor]),
        kind: CloudKind::AuditLeases,
    };
    g.add_promise(audit.clone());

    Ok(TenancyHandles {
        graph: g,
        host,
        untrusted_t0,
        grant_t0,
        grant_t1,
        grant_t2,
        accept_t1,
        audit,
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let h = build_tenancy()?;
    if !h.graph.lint().is_empty() {
        return Err(format!("unexpected diagnostics: {:?}", h.graph.lint()).into());
    }

    // Continuous trust α: `host` trusts `t0` only at 0.35 (< 0.80), so `t1` wins exclusively!
    let r = h.graph.resolve(|obs, p| {
        if *obs == h.host && p.promiser == h.untrusted_t0 {
            0.35
        } else {
            0.95
        }
    })?;

    let lease = CloudBody::PortLease {
        port: 80,
        proto_ver: 2,
    };
    let accept = CloudBody::AcceptedLease {
        port: 80,
        proto_ver: 2,
    };
    let audit = CloudBody::AuditRecord {
        leased_to: "t1-alpha",
        port: 80,
    };
    if r.get(&h.grant_t0).is_some()
        || r.get(&h.grant_t1) != Some(&lease)
        || r.get(&h.grant_t2).is_some()
        || r.get(&h.accept_t1) != Some(&accept)
        || r.get(&h.audit) != Some(&audit)
    {
        return Err("unexpected tenancy resolution".into());
    }

    println!(
        "Exclusive tenancy (trust α ∈ [0,1]): t0={:?}, t1={:?}, t2={:?}, t1_accept={:?}, audit={:?}",
        r.get(&h.grant_t0),
        r.get(&h.grant_t1),
        r.get(&h.grant_t2),
        r.get(&h.accept_t1),
        r.get(&h.audit),
    );
    Ok(())
}
