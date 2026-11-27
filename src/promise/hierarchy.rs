//! Strictly acyclic dressed superagent containment forest & O(1) Opaque-Chamber
//! encapsulation (`arXiv:1505.01716v1` §§3.3–3.7; Lean 4 `noOpaqueWall_iff_sameChamberOrBorder`).

use alloc::collections::{BTreeMap, BTreeSet};
use core::borrow::Borrow;
use core::fmt;

/// Error returned when a superagent containment operation violates the strict tree/forest invariant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HierarchyError<A> {
    /// An agent cannot contain itself.
    SelfContainment(A),
    /// Placing `child` inside `superagent` would create a containment cycle because
    /// `child` is already an ancestor of `superagent`.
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

impl<A: fmt::Debug> fmt::Display for HierarchyError<A> {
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

impl<A: fmt::Debug> core::error::Error for HierarchyError<A> {}

/// Acyclic superagent containment forest with explicit opaque/transparent boundaries.
#[derive(Clone, Debug)]
pub struct Hierarchy<A> {
    pub agents: BTreeSet<A>,
    pub parent: BTreeMap<A, A>,
    pub opaque_superagents: BTreeSet<A>,
}

impl<A: Ord + Clone> Hierarchy<A> {
    pub const fn new() -> Self {
        Self {
            agents: BTreeSet::new(),
            parent: BTreeMap::new(),
            opaque_superagents: BTreeSet::new(),
        }
    }

    pub fn add_agent(&mut self, agent: A) {
        self.agents.insert(agent);
    }

    pub fn add_superagent(&mut self, superagent: A, opaque: bool) {
        self.agents.insert(superagent.clone());
        if opaque {
            self.opaque_superagents.insert(superagent);
        } else {
            self.opaque_superagents.remove(&superagent);
        }
    }

    pub fn contain(&mut self, superagent: A, child: A) -> Result<(), HierarchyError<A>> {
        if superagent == child {
            return Err(HierarchyError::SelfContainment(child));
        }
        if self.is_strict_ancestor(&child, &superagent) {
            return Err(HierarchyError::Cycle { superagent, child });
        }
        if let Some(existing) = self.parent.get(&child) {
            if existing == &superagent {
                return Ok(());
            }
            return Err(HierarchyError::AlreadyContained {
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

    /// Nearest strict opaque ancestor ("chamber") of `agent`, or `None` at the top level.
    pub fn chamber_of<Q: ?Sized + Ord>(&self, agent: &Q) -> Option<&A>
    where
        A: Borrow<Q>,
    {
        let mut cur = self.parent.get(agent)?;
        loop {
            if self.opaque_superagents.contains(cur.borrow()) {
                return Some(cur);
            }
            cur = self.parent.get(cur.borrow())?;
        }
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

    pub fn members_of<Q: ?Sized + Ord>(&self, superagent: &Q) -> BTreeSet<A>
    where
        A: Borrow<Q>,
    {
        let mut out = BTreeSet::new();
        if let Some(a) = self.agents.get(superagent) {
            out.insert(a.clone());
        }
        for a in &self.agents {
            if self.is_strict_ancestor(superagent, a.borrow()) {
                out.insert(a.clone());
            }
        }
        out
    }

    /// Non-piercing chamber check (`noOpaqueWall_iff_sameChamberOrBorder`):
    /// two agents share visibility iff they inhabit the same opaque chamber or one is
    /// the enclosing opaque boundary of the other's chamber.
    pub fn no_opaque_wall(&self, a: &A, b: &A) -> bool {
        let ca = self.chamber_of(a);
        let cb = self.chamber_of(b);
        ca == cb || ca == Some(b) || cb == Some(a)
    }

    /// Precomputes the chamber map for all registered agents for O(1) repeated wall queries.
    pub fn chamber_map(&self) -> BTreeMap<&A, Option<&A>> {
        self.agents
            .iter()
            .map(|a| (a, self.chamber_of(a)))
            .collect()
    }

    /// Direct visible interior relation: `me` strictly contains `sub` with NO intermediate
    /// opaque superagent wall separating them (enforces recursive Russian-doll Law II).
    pub fn visible_interior(&self, me: &A, sub: &A) -> bool {
        self.is_strict_ancestor(me, sub) && self.no_opaque_wall(me, sub)
    }

    /// Unified autonomy boundary membership: `me` itself or a directly visible strict sub-agent.
    pub fn in_boundary(&self, me: &A, sub: &A) -> bool {
        sub == me || self.visible_interior(me, sub)
    }
}
