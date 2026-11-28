//! Acyclic spatial containment forest & Opaque-Chamber boundaries (`arXiv:1505.01716v1` §§3.3–3.7).

use alloc::collections::{BTreeMap, BTreeSet};
use core::borrow::Borrow;
use core::fmt;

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
        let mut cur = self.parent.get(agent)?;
        loop {
            if self.opaque.contains(cur.borrow()) {
                return Some(cur);
            }
            cur = self.parent.get(cur.borrow())?;
        }
    }

    /// Precomputes the nearest strict opaque ancestor for every registered agent.
    pub fn chamber_map(&self) -> BTreeMap<A, Option<A>> {
        self.agents
            .iter()
            .map(|a| (a.clone(), self.chamber_of(a).cloned()))
            .collect()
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
    pub fn no_opaque_wall(&self, a: &A, b: &A) -> bool {
        let ca = self.chamber_of(a);
        let cb = self.chamber_of(b);
        ca == cb || ca == Some(b) || cb == Some(a)
    }

    /// $O(1)$ Opaque-Chamber check using a precomputed [`Self::chamber_map`].
    pub fn no_opaque_wall_with_chambers(chambers: &BTreeMap<A, Option<A>>, a: &A, b: &A) -> bool {
        let ca = chambers.get(a).and_then(Option::as_ref);
        let cb = chambers.get(b).and_then(Option::as_ref);
        ca == cb || ca == Some(b) || cb == Some(a)
    }
}
