//! Acyclic spatial containment forest & Opaque-Chamber boundaries (`arXiv:1505.01716v1` §§3.3–3.7).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;
use core::fmt;

use super::index::{gallop_agent, to_u32, to_usize};

/// Error returned when a containment edge violates the acyclic forest invariant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContainmentError<A> {
    /// An agent cannot contain itself.
    SelfContainment(A),
    /// Placing `child` inside `superagent` would create a containment cycle because
    /// `child` already contains `superagent`.
    Cycle {
        /// Intended containing superagent.
        superagent: A,
        /// Intended child that already contains `superagent`.
        child: A,
    },
    /// `child` is already contained inside a different superagent (preventing silent reparenting).
    AlreadyContained {
        /// Agent already belonging to another superagent.
        child: A,
        /// Currently registered containing superagent.
        existing_parent: A,
        /// Attempted conflicting superagent.
        attempted_parent: A,
    },
}

impl<A: fmt::Debug> fmt::Display for ContainmentError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SelfContainment(a) => write!(f, "agent {a:?} cannot contain itself"),
            Self::Cycle { superagent, child } => write!(
                f,
                "containment cycle: placing {child:?} inside {superagent:?} closes a cycle"
            ),
            Self::AlreadyContained {
                child,
                existing_parent,
                attempted_parent,
            } => write!(
                f,
                "agent {child:?} is already contained in {existing_parent:?}, cannot reparent into {attempted_parent:?}"
            ),
        }
    }
}

impl<A: fmt::Debug> core::error::Error for ContainmentError<A> {}

/// Acyclic containment forest with opaque event-horizon boundary flags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Containment<A> {
    pub agents: BTreeSet<A>,
    pub parent: BTreeMap<A, A>,
    pub opaque: BTreeSet<A>,
}

impl<A: Ord + Clone> Containment<A> {
    pub const fn new() -> Self {
        Self {
            agents: BTreeSet::new(),
            parent: BTreeMap::new(),
            opaque: BTreeSet::new(),
        }
    }

    pub fn add_agent(&mut self, agent: A) {
        self.agents.insert(agent);
    }

    pub fn set_opaque(&mut self, agent: A, opaque: bool) {
        self.agents.insert(agent.clone());
        if opaque {
            self.opaque.insert(agent);
        } else {
            self.opaque.remove(&agent);
        }
    }

    pub fn contain(&mut self, superagent: A, child: A) -> Result<(), ContainmentError<A>> {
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

    pub fn parent_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
    {
        self.parent.get(agent)
    }

    pub fn is_opaque<Q: ?Sized + Ord>(&self, agent: &Q) -> bool
    where
        A: Borrow<Q>,
    {
        self.opaque.contains(agent)
    }

    /// Nearest strict opaque ancestor ("chamber") of `agent`, or `None` at top level.
    pub fn chamber_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&A>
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
    pub fn chamber_map(&self) -> BTreeMap<A, Option<A>> {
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
    ///
    /// Returns an empty map when no agent is marked opaque, letting hot checks
    /// short-circuit in $O(1)$ without touching any `BTreeMap`.
    pub fn chamber_map_ref(&self) -> BTreeMap<&A, Option<&A>> {
        if self.opaque.is_empty() {
            return BTreeMap::new();
        }
        self.agents
            .iter()
            .map(|a| (a, self.chamber_of(a)))
            .collect()
    }

    /// Borrowed set of agents that strictly contain at least one child.
    ///
    /// Used by dependency discovery to skip `is_strict_ancestor(a, b)` for leaf agents.
    pub fn superagents_ref(&self) -> BTreeSet<&A> {
        self.parent.values().collect()
    }

    pub fn is_strict_ancestor<Q: ?Sized + Ord>(&self, ancestor: &Q, node: &Q) -> bool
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

    /// Exact Opaque-Chamber relation (`noOpaqueWall_iff_sameChamberOrBorder`):
    /// two agents have no opaque wall between them iff they share a chamber or
    /// one is the enclosing opaque surface of the other's chamber.
    #[inline]
    pub fn no_opaque_wall(&self, a: &A, b: &A) -> bool {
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
    pub fn no_opaque_wall_with_cached(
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
