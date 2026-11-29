//! Static structural & Burgess Complete Information (`arXiv:1505.01716v1` Def. L475) linter.

use alloc::vec::Vec;

use super::engine::index::DenseIndex;
use super::kernel::{Behavior, ErasedPromise};
use crate::backend::containment::Containment;
use crate::backend::repr::search::to_usize;
use crate::promise::{Diagnostic, PromiseId};

pub(super) fn lint_graph<A: Ord + Clone, V>(
    containment: &Containment<A>,
    promises: &[ErasedPromise<A, V>],
) -> Vec<Diagnostic<A, PromiseId>> {
    if promises.is_empty() {
        return Vec::new();
    }
    let idx = DenseIndex::build(containment, promises, false);
    let mut out = Vec::new();
    let mut owned_buf: Vec<u32> = Vec::new();
    let mut reachable_targets: Vec<&A> = Vec::new();

    for (p_i, p) in idx.promises.iter().enumerate() {
        let owner = &p.promiser;
        let a_id = idx.promiser.get(p_i).copied().unwrap_or(u32::MAX);
        let check_ci = matches!(p.behavior, Behavior::Computed(_)) && idx.owned_count(a_id) > 1;
        reachable_targets.clear();

        idx.for_each_agent_lookup(&p.target, |t, t_id| {
            if t_id.is_none() {
                out.push(Diagnostic::UnknownAgent {
                    promise: p.id,
                    agent: t.clone(),
                });
            }
            if let Some(explicit_scope) = &p.scope
                && t != owner
                && !explicit_scope.contains(t)
            {
                out.push(Diagnostic::TargetOutsideScope {
                    promise: p.id,
                    target: t.clone(),
                });
            }
            if idx.no_opaque_wall_opt(a_id, t_id) {
                if check_ci {
                    reachable_targets.push(t);
                }
            } else {
                out.push(Diagnostic::TargetBehindOpaqueWall {
                    promise: p.id,
                    target: t.clone(),
                });
            }
        });
        if let Some(explicit_scope) = &p.scope {
            idx.for_each_agent_lookup(explicit_scope, |s, s_id| {
                if s_id.is_none() && !p.target.contains(s) {
                    out.push(Diagnostic::UnknownAgent {
                        promise: p.id,
                        agent: s.clone(),
                    });
                }
            });
        }

        // Complete Information: if `p` depends on another promise `d` by the SAME promiser,
        // every reachable target of `p` should be able to observe `d`.
        if reachable_targets.is_empty() {
            continue;
        }
        let Behavior::Computed(kernel) = &p.behavior else {
            continue;
        };
        idx.owned_into(a_id, &mut owned_buf);
        for &d_idx in &owned_buf {
            if to_usize(d_idx) == p_i {
                continue;
            }
            let Some(dep) = idx.promises.get(to_usize(d_idx)) else {
                continue;
            };
            if !kernel.observes(dep.as_ref()) {
                continue;
            }
            for &t in &reachable_targets {
                let target_sees_dep = t == &dep.promiser || dep.effective_scope().contains(t);
                if !target_sees_dep {
                    out.push(Diagnostic::IncompleteInformation {
                        promise: p.id,
                        dependency: dep.id,
                        blind_target: t.clone(),
                    });
                }
            }
        }
    }

    out
}
