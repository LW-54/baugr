//! Acyclic spatial containment forest & Opaque-Chamber boundaries (`arXiv:1505.01716v1` §§3.3–3.7).
//!
//! Internally branches across adaptive tiers:
//! - Flat / Transparent fast paths (`opaque.is_empty()` or `parent.is_empty()`)
//! - Zero-scratch small-forest walks (`|A| <= 32`)
//! - $O(|A|)$ memoized bit-packed dense chamber computation (`|A| > 32`)

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;

use crate::backend::repr::search::{gallop_agent, to_u32, to_usize};
use crate::promise::ContainmentError;

/// Acyclic containment forest with opaque event-horizon boundary flags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::backend) struct Containment<A> {
    pub(in crate::backend) agents: BTreeSet<A>,
    pub(in crate::backend) parent: BTreeMap<A, A>,
    pub(in crate::backend) opaque: BTreeSet<A>,
}

impl<A: Ord + Clone> Containment<A> {
    pub(in crate::backend) const fn new() -> Self {
        Self {
            agents: BTreeSet::new(),
            parent: BTreeMap::new(),
            opaque: BTreeSet::new(),
        }
    }

    pub(in crate::backend) fn add_agent(&mut self, agent: A) {
        self.agents.insert(agent);
    }

    pub(in crate::backend) fn set_opaque(&mut self, agent: A, opaque: bool) {
        self.agents.insert(agent.clone());
        if opaque {
            self.opaque.insert(agent);
        } else {
            self.opaque.remove(&agent);
        }
    }

    pub(in crate::backend) fn contain(
        &mut self,
        superagent: A,
        child: A,
    ) -> Result<(), ContainmentError<A>> {
        if superagent == child {
            return Err(ContainmentError::SelfContainment(child));
        }
        if self.is_strict_ancestor(&child, &superagent) {
            return Err(ContainmentError::Cycle { superagent, child });
        }
        if let Some(existing) = self.parent.get(&child) {
            if existing == &superagent {
                return Ok(());
            }
            return Err(ContainmentError::AlreadyContained {
                child,
                existing_parent: existing.clone(),
                attempted_parent: superagent,
            });
        }
        self.agents.insert(superagent.clone());
        self.agents.insert(child.clone());
        self.parent.insert(child, superagent);
        Ok(())
    }

    pub(in crate::backend) fn parent_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
    {
        self.parent.get(agent)
    }

    pub(in crate::backend) fn is_opaque<Q: ?Sized + Ord>(&self, agent: &Q) -> bool
    where
        A: Borrow<Q>,
    {
        self.opaque.contains(agent)
    }

    /// Nearest strict opaque ancestor ("chamber") of `agent`, or `None` at top level.
    pub(in crate::backend) fn chamber_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
    {
        if self.opaque.is_empty() {
            return None;
        }
        let mut cur = self.parent.get(agent)?;
        loop {
            if self.opaque.contains(cur.borrow()) {
                return Some(cur);
            }
            cur = self.parent.get(cur.borrow())?;
        }
    }

    /// Precomputes the nearest strict opaque ancestor for every registered agent in $O(|A|)$
    /// via memoized parent walks over dense integer indices.
    pub(in crate::backend) fn chamber_map(&self) -> BTreeMap<A, Option<A>> {
        const OPAQUE_BIT: u32 = 1u32 << 31;
        const PARENT_MASK: u32 = OPAQUE_BIT ^ u32::MAX;
        const NO_CHAMBER: u32 = PARENT_MASK;
        const UNVISITED: u32 = PARENT_MASK ^ 1;

        if self.opaque.is_empty() || self.parent.is_empty() {
            return self.agents.iter().map(|a| (a.clone(), None)).collect();
        }
        if self.agents.len() <= 32 {
            return self
                .agents
                .iter()
                .map(|a| (a.clone(), self.chamber_of(a).cloned()))
                .collect();
        }

        let agents: Vec<&A> = self.agents.iter().collect();
        let n = agents.len();
        let mut parent_flags = vec![NO_CHAMBER; n];
        let mut op_lo = 0usize;
        for op in &self.opaque {
            if let Some(id) = gallop_agent(&agents, &mut op_lo, op)
                && let Some(slot) = parent_flags.get_mut(to_usize(id))
            {
                *slot |= OPAQUE_BIT;
            }
        }

        let mut child_lo = 0usize;
        let mut last_parent: Option<(&A, Option<u32>)> = None;
        for (child, par) in &self.parent {
            let p_id = match last_parent {
                Some((prev, cached)) if prev == par => cached,
                _ => {
                    let id = agents.binary_search(&par).ok().map(to_u32);
                    last_parent = Some((par, id));
                    id
                }
            };
            if let (Some(c_id), Some(p_id)) = (gallop_agent(&agents, &mut child_lo, child), p_id)
                && let Some(slot) = parent_flags.get_mut(to_usize(c_id))
            {
                *slot = (*slot & OPAQUE_BIT) | (p_id & PARENT_MASK);
            }
        }

        let mut memo = vec![UNVISITED; n];
        let mut stack: Vec<usize> = Vec::new();
        for start in 0..n {
            if memo.get(start).copied().unwrap_or(NO_CHAMBER) != UNVISITED {
                continue;
            }
            let mut cur = to_u32(start);
            while cur != NO_CHAMBER {
                let c_i = to_usize(cur);
                if memo.get(c_i).copied().unwrap_or(NO_CHAMBER) != UNVISITED {
                    break;
                }
                stack.push(c_i);
                cur = parent_flags.get(c_i).copied().unwrap_or(NO_CHAMBER) & PARENT_MASK;
            }
            let mut ch = if cur == NO_CHAMBER {
                NO_CHAMBER
            } else {
                let c_i = to_usize(cur);
                if (parent_flags.get(c_i).copied().unwrap_or(0) & OPAQUE_BIT) != 0 {
                    cur
                } else {
                    memo.get(c_i).copied().unwrap_or(NO_CHAMBER)
                }
            };
            while let Some(node) = stack.pop() {
                if let Some(slot) = memo.get_mut(node) {
                    *slot = ch;
                }
                if (parent_flags.get(node).copied().unwrap_or(0) & OPAQUE_BIT) != 0 {
                    ch = to_u32(node);
                }
            }
        }

        agents
            .iter()
            .zip(&memo)
            .map(|(&a, &ch)| {
                let val = (ch != NO_CHAMBER)
                    .then(|| agents.get(to_usize(ch)).map(|&o| o.clone()))
                    .flatten();
                (a.clone(), val)
            })
            .collect()
    }

    /// Borrowed zero-clone nearest-opaque-ancestor map for internal graph passes.
    pub(in crate::backend) fn chamber_map_ref(&self) -> BTreeMap<&A, Option<&A>> {
        if self.opaque.is_empty() {
            return BTreeMap::new();
        }
        self.agents
            .iter()
            .map(|a| (a, self.chamber_of(a)))
            .collect()
    }

    /// Borrowed set of agents that strictly contain at least one child.
    pub(in crate::backend) fn superagents_ref(&self) -> BTreeSet<&A> {
        self.parent.values().collect()
    }

    pub(in crate::backend) fn is_strict_ancestor<Q: ?Sized + Ord>(
        &self,
        ancestor: &Q,
        node: &Q,
    ) -> bool
    where
        A: Borrow<Q>,
    {
        let Some(mut cur) = self.parent.get(node) else {
            return false;
        };
        loop {
            if cur.borrow() == ancestor {
                return true;
            }
            let Some(p) = self.parent.get(cur.borrow()) else {
                return false;
            };
            cur = p;
        }
    }

    /// Exact Opaque-Chamber relation (`noOpaqueWall_iff_sameChamberOrBorder`).
    #[inline]
    pub(in crate::backend) fn no_opaque_wall(&self, a: &A, b: &A) -> bool {
        if self.opaque.is_empty() || a == b {
            return true;
        }
        let ca = self.chamber_of(a);
        let cb = self.chamber_of(b);
        ca == cb || ca == Some(b) || cb == Some(a)
    }

    /// $O(1)$ Opaque-Chamber check using a borrowed [`Self::chamber_map_ref`] and a
    /// loop-invariant pre-fetched chamber `ca` for `a`.
    #[inline]
    pub(in crate::backend) fn no_opaque_wall_with_cached(
        chambers: &BTreeMap<&A, Option<&A>>,
        a: &A,
        ca: Option<&A>,
        b: &A,
    ) -> bool {
        if chambers.is_empty() || a == b {
            return true;
        }
        let cb = chambers.get(b).copied().flatten();
        ca == cb || ca == Some(b) || cb == Some(a)
    }
}
