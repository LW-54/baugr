// Baugr — A Formally Verified Algebra of Voluntary Coordination in Semantic Spacetime
// Build offline with: `typst compile paper/baugr.typ paper/baugr.pdf` or `nix build .#paper`

#set document(
  title: "Baugr: A Formally Verified Algebra of Voluntary Coordination in Semantic Spacetime",
  author: "LW-54",
)

#set page(
  paper: "a4",
  margin: (x: 2.0cm, y: 1.95cm),
  numbering: "1",
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.4pt, fill: luma(105))
      _Baugr — A Formally Verified Algebra of Voluntary Coordination in Semantic Spacetime_
      #h(1fr)
      #counter(page).display()
    ]
  },
  footer: [],
)

#set text(font: "Libertinus Serif", size: 9.8pt, lang: "en")
#set par(justify: true, leading: 0.57em)
#set heading(numbering: "1.1")
#show heading: set block(sticky: true)
#show heading.where(level: 1): it => {
  v(0.75em, weak: true)
  set text(size: 12.2pt, weight: "bold", fill: rgb("#163858"))
  it
  v(0.32em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.55em, weak: true)
  set text(size: 10.4pt, weight: "bold", fill: rgb("#1f4e79"))
  it
  v(0.22em, weak: true)
}
#show raw.where(block: true): it => block(
  width: 100%,
  fill: luma(248),
  stroke: (left: 2pt + rgb("#1f4e79"), rest: 0.4pt + luma(220)),
  inset: (x: 8pt, y: 5pt),
  radius: 2pt,
  breakable: true,
  {
    set par(leading: 0.45em)
    text(size: 7.3pt, it)
  },
)
#show raw.where(block: false): text.with(size: 8.6pt)

// Clean left-aligned cells inside all tables (prevents stretched spaces or overflows)
#show table.cell: it => {
  set par(justify: false, leading: 0.50em)
  it
}

#let accent = rgb("#1f4e79")
#let deep = rgb("#163858")
#let softbg = rgb("#f4f7fa")
#let warmbg = rgb("#fdf8f0")
#let warmedge = rgb("#a86414")
#let greenbg = rgb("#f2f8f3")
#let greenedge = rgb("#2b6e3f")
#let rosebg = rgb("#fdf2f2")
#let roseedge = rgb("#9e2a2b")
#let splus = $attach(prec, tr: +)$

#let defbox(kind, label, body) = block(
  width: 100%,
  fill: softbg,
  stroke: (left: 2.5pt + accent, rest: 0.4pt + luma(210)),
  inset: (x: 9pt, y: 7pt),
  radius: 2pt,
  breakable: false,
  [
    #set par(leading: 0.72em)
    #text(weight: "bold", fill: accent)[#kind (#label).] #body
  ],
)

#let lawbox(num, name, body) = block(
  width: 100%,
  fill: greenbg,
  stroke: (left: 2.5pt + greenedge, rest: 0.4pt + rgb("#c6dec9")),
  inset: (x: 9pt, y: 7pt),
  radius: 2pt,
  breakable: false,
  [
    #par(justify: false)[#text(weight: "bold", fill: greenedge)[Law #num — #name.]]
    #v(-0.25em)
    #body
  ],
)

// ============================================================================
// Title & Abstract
// ============================================================================

#align(center)[
  #text(size: 16.5pt, weight: "bold", fill: deep)[
    Baugr: A Formally Verified Algebra of \
    Voluntary Coordination in Semantic Spacetime
  ]
  #v(0.45em)
  #text(size: 9.8pt, fill: luma(75))[
    Promise Theory, Strict $gamma(3,4)$ Causal Geometry, and Four Universal Laws \
    `baugr` v0.8 — `https://github.com/LW-54/baugr`
  ]
]

#v(0.65em)

#block(
  width: 100%,
  fill: luma(248),
  stroke: 0.5pt + luma(200),
  inset: 10.5pt,
  radius: 3pt,
)[
  #align(center)[#text(weight: "bold", size: 9.5pt, fill: deep)[Abstract]]
  #v(0.3em)
  #set text(size: 9.2pt)
  Decentralized systems—from electrical microgrids and fault-tolerant consensus clusters to multi-tenant cloud fabrics—are composed of autonomous actors that cannot coerce one another and rarely agree on a single global view of the world. Yet most formal modeling tools inherit two centralizing fictions: top-down *obligation* (where an environment or authority compels behavior) and *global objective truth* (where every component shares one view of what is working). Conversely, unrestricted rule languages such as raw Datalog can encode decentralized systems, but offer no structural guarantee that a model respects autonomy, abstraction boundaries, or blast-radius locality.

  *Baugr* is a minimal, domain-agnostic mathematical model—and machine-checked formal library—of *voluntary coordination in causal spacetime*, derived directly from the Promise Theory and Semantic Spacetime $gamma(3,4)$ foundations of Jan Bergstra and Mark Burgess. Centering the entire algebra directly on a concrete open-body promise type (`Promise<A, B, V>`)—so each promise is constructed independently with its own payload type $B$, autonomous promiser, algebraic polarity (`Plus` `+` or `Minus` `-`), plain agent-set `target` (who can bind/act) and `scope` (who can observe/assess), voluntary observation filter `observes`, and pure evaluation function `eval` over arbitrary subjective observer assessment $alpha : A times P -> V$ (booleans, continuous trust scores, or multi-valued lattices)—Baugr eliminates central body algebras, monolithic `PromiseKind` / domain `Body` enums, and embedded condition DSLs alike while mechanically enforcing the *Bilateral Promise Law* (opposite-polarity mutual targeting on cross-agent bindings plus the Conditional Promise Law `+b | -c`), *uniform epistemic visibility* (`canObserve = inScope && noOpaqueWall`), compile-time typed handles (`PromiseHandle<B>`), and *pure acyclic causal stratification* (zero closed timelike curves in $gamma(3,4)$). Canonically projecting every `PromiseGraph<A, V>` into strict Semantic Spacetime turns four foundational guarantees of decentralized engineering into *universal theorems* holding automatically for every expressible system, open payload universe $B$, and assessment space $V$: *Non-Coercion & Target Enforcement* (external same-polarity impositions, out-of-scope announcements, and untargeted promises are unconditionally inert—even if `observes` returns `true`), *Boundary Integrity* (opaque superagents partition containment into $O(1)$-checkable chambers forming topological event-horizon vertex cuts), *Causal Locality* (assessment perturbations outside a promise's reverse causal light cone cannot alter its resolved body), and *Order Independence* (every valid causal stratification evaluates in a single pass to the exact same canonical fixed point). We machine-check all 27 theorems in pure Lean 4 (`0 sorryAx`, zero `Mathlib`), position Baugr against adjacent formalisms, and realize the calculus as a zero-dependency `#![no_std]` Rust library mechanically locked to its Lean 4 specification via 500-case non-boolean differential testing.
]

#v(0.45em)

// ============================================================================
// Section 1
// ============================================================================

= Introduction: The Problem of Voluntary Coordination

Modern distributed systems are rarely governed by a single omniscient controller. Power inverters decide locally whether to supply backup current; consensus replicas vote based on the messages they individually received; sovereign tenants accept or reject service offerings according to local trust; software subsystems expose public surfaces while refactoring internals behind firm encapsulation boundaries.

When we try to reason formally about such systems, conventional tools pull us toward two quiet centralizing fictions:

+ *The Fiction of Coercion and Obligation.* Imperative orchestration, access-control scripts, and classic Assume–Guarantee contracts @benveniste2018contracts treat coordination as obligation: if an assumption holds, a component is *required* to satisfy its guarantee. In genuinely autonomous systems, however, no agent can force another agent's behavior @bergstra2008static @bergstra2014impositions. An unsolicited command—what Promise Theory calls an *imposition*—has zero effect unless the recipient voluntarily chooses to observe and accept it.
+ *The Fiction of Single Global Truth.* Classical logic models assume a single world state in which a service is either up or down. In reality, assessments are *observer-local* and frequently *non-boolean* @burgess2026quantitative: during a partial outage, a battery controller may assess mains as dead while a separate feeder sees mains as live; in zero-trust cloud tenancy, one host may assign a tenant a continuous trust score of $0.35$ while another assigns $0.95$.

One might try to encode autonomy, local observers, and boundaries inside an unrestricted rule language such as raw Datalog. That approach works for one model at a time, but surrenders the deepest benefit of a formal calculus: *structural guarantees*. In an unrestricted rule language, nothing stops a rule from peeking across an encapsulation wall, reacting to an out-of-scope imposition, or creating an invisible global dependency—so every new system must be re-audited from scratch.

== Baugr's Thesis: Promise-Centric Autonomy in Acyclic Spacetime

Baugr takes the opposite approach. Instead of inventing a heavy embedded condition DSL or centralizing domain matching inside a global algebra, Baugr reduces voluntary coordination to its bare mathematical essence: *promises themselves* coupled by a canonical functor $Phi$ to *strict Semantic Spacetime* $gamma(3,4)$ @burgess2025sst—where $gamma(3,4)$ names Burgess's typed graph family with *3* ontological node kinds (_Events_, _Things_, _Concepts_) and *4* signed link axes (_Near_, _LeadsTo_, _Contains_, _Expresses_). Every primitive is grounded directly in seven primary papers of Bergstra and Burgess @bergstra2008static @bergstra2014impositions @burgess2014spacetimes1 @burgess2015spacetimes2 @burgess2016spacetimes3 @burgess2025sst @burgess2026quantitative. Because observation is governed by a *single uniform visibility law* and causal dependencies form a strict DAG in spacetime (zero closed timelike curves), *four universal laws* emerge automatically for *every* `PromiseGraph`, *every* payload type $B$, and *every* subjective assessment space $V$—without per-model proof effort:

#block(
  width: 100%,
  fill: softbg,
  stroke: 0.6pt + accent,
  inset: 9pt,
  radius: 3pt,
  breakable: false,
)[
  #set par(justify: false)
  #text(weight: "bold", fill: deep)[The Four Universal Laws of Baugr]
  #v(0.25em)
  + *Non-Coercion & Target Enforcement (Autonomy):* External same-polarity impositions (`+` vs. `+`), out-of-scope announcements, and promises lacking mutual targeting (`scope \ target` hijacks or unsolicited impositions) are unconditionally inert—even if `observes` returns `true`—for any $B$ and $V$.
  + *Boundary Integrity (Event-Horizon Vertex Cut):* An opaque superagent forms a hermetic event horizon: no observation or `+LeadsTo` causal edge can cross its wall (outward or inward, even from an enclosing parent), and every causal path across it must pass through an explicit surface promise.
  + *Causal Locality (Light-Cone Containment):* No observer-local assessment perturbation outside a promise's reverse causal light cone $J^-_Phi (pi)$ can change $pi$'s resolved body—for arbitrary evaluation logic and arbitrary assessment type $V$.
  + *Order Independence & Acyclicity (Canonicality):* Every valid causal stratification evaluates in a single topological pass to the exact same canonical fixed point, and admits zero closed timelike curves in $Phi(cal(G))$.
]

== Discipline of Scope

Baugr separates the *base mathematical model* from downstream specialization. Its core models *autonomous promises (`+`/`-`), plain-set targets and scopes, opaque spatial containment, arbitrary observer-local assessments $alpha : A times P -> V$, single-pass acyclic resolution, and strict $gamma(3,4)$ causal geometry*. It deliberately omits central body algebras, embedded monotonicity DSLs, forced identifier schemes, wire protocols, multi-step temporal interleavings (where TLA+ and Quint excel @lamport2002tla), authorization policy languages, and premature memory-layout optimizations (such as arena interning, reserved cleanly for a later local optimization phase).

// ============================================================================
// Section 2
// ============================================================================

= Intuition First: Two Running Examples

Before writing formal definitions, we ground every construct in Baugr using two contrasting decentralized systems: a *voltage-aware multi-bank microgrid* and an *opaque consensus cluster*.

== Example 1: The Autonomous Multi-Bank Hospital Microgrid

Consider an electrical site composed of independent agents: municipal `mains` (`230 V, 5000 W`), secondary `aux` (`230 V, 500 W`), two independent opaque backup battery banks (`bank_east` with three `48 V` DC cells and `bank_west` with one `48 V` cell), competing loads (`hospital` `230 V / 1000 W` priority 1, `clinic` `230 V / 800 W` priority 2, `lab` `230 V / 500 W` priority 3, and a `12 V` `dc_sensor` priority 0), plus a passive `site_auditor`.

- *Voluntary bilateral polarity (`+` and `-`):* Every promise carries explicit polarity: providers emit `+` (`Plus`) offers (`+Power`, `+CellPower`, `+LocalDiesel`), loads emit `+Request` proposals and `-DrawPower` / `-ResidualDraw` acceptances (`Minus`). An unsolicited offer activates nothing unless a recipient voluntarily observes and accepts it with compatible voltage and wattage.
- *Agent-centric composition & voltage-aware $N$-priority allocation:* Each `BatteryBank` is built independently as its own subgraph (with its own opaque boundary and `48 V` interior cells) and composed into the site via `PromiseGraph::merge`. During a `mains` outage, `bank_east` inspects its visible `48 V` cells and *any number* $N$ of `230 V` requests (silently ignoring the `12 V` sensor despite priority 0!), allocates remaining supply in priority order via `wanted.min(remaining)`, and emits concrete `230 V` `+Power` offers:
  - With `2/3` healthy `800 W` cells (`1600 W` total): `hospital` gets `1000 W`, `clinic` gets the `600 W` remainder, `lab` gets `None` from `bank_east` (but `500 W` independently from `bank_west`), and a partial `clinic` dynamically computes its exact `200 W` residual `-ResidualDraw` from `aux`.
  - Under severe degradation (`2 × 400 W = 800 W` total): *even Priority 1* (`hospital`, wanting `1000 W`) is never promised more than exists—it receives a partial `800 W` offer, while a strict `clinic` (`min 800 W`) refuses under-wattage power and fires its autonomous `230 V` `+LocalDiesel` failover.
- *Silent-listener auditing (`scope` vs. `target`):* Each bank grant puts the recipient in `target` (who can draw power) and `{recipient, site_auditor}` in `scope` (who can observe the grant), letting `site_auditor` witness every lease without ever being addressed as a power recipient.
- *Observer-local subjectivity:* Suppose `bank_east` assesses `mains` and `cell1_east` as broken ($alpha = bot$) while `bank_west` sees healthy local cells. Each promise evaluates strictly under its own promiser's subjective assessment $alpha_("promiser")(d)$, and nothing outside `clinic_aux`'s reverse light cone $J^-$ can perturb it.

== Example 2: The Opaque Consensus Cluster

Now consider a distributed storage service `cluster` encapsulating three independent replica nodes $\{n_1, n_2, n_3\}$ serving an external `app` alongside an unrelated `metrics` observer.

- *Opaque boundary (recursive Russian-doll encapsulation):* `cluster` is marked *opaque* containing $\{n_1, n_2, n_3\}$ @burgess2015spacetimes2. Inside the chamber, replicas freely observe one another and their enclosing surface `cluster`. Outside the chamber, `app` cannot observe or bind directly to $n_1$—and even if `cluster` sits inside an enclosing `datacenter` superagent, `datacenter` can observe `cluster`'s surface promises but cannot pierce `cluster`'s opaque wall to inspect $n_1$.
- *Irreducible emergence directly in `eval`:* No single replica promises fault-tolerant durability on its own. Instead, `cluster` emits a surface `+durable` promise whose `observes` selects the interior replica promises (visible to `cluster` via the uniform visibility rule) and whose `eval` counts healthy replicas ($>= 2$ of $3$) in plain host code—zero custom condition AST required.
- *Absorbing internal churn:* When $n_1$ fails ($alpha = bot$), `cluster` still observes $n_2$ and $n_3$ kept ($2 >= 2$), so `+durable` stays active and `app` experiences zero disruption.

#figure(
  kind: image,
  supplement: [Figure],
  block(
    width: 100%,
    inset: 9pt,
    stroke: 0.5pt + luma(195),
    radius: 3pt,
    fill: white,
  )[
    #set par(justify: false)
    #set text(size: 8.4pt)
    #grid(
      columns: (1.55fr, auto, 1.0fr),
      align: center + horizon,
      gutter: 8pt,
      // Left: Opaque Superagent box
      block(
        width: 100%,
        fill: softbg,
        stroke: (paint: accent, thickness: 1.5pt, dash: "dashed"),
        inset: 8pt,
        radius: 4pt,
      )[
        #align(left)[#text(weight: "bold", fill: accent)[Opaque Superagent `cluster` (Event Horizon)]]
        #v(4pt)
        #grid(
          columns: (1fr, 1fr, 1fr),
          gutter: 5pt,
          block(width: 100%, fill: rosebg, stroke: 0.7pt + roseedge, inset: 5pt, radius: 2pt)[
            *`n1`* (failed)\
            $alpha = bot$
          ],
          block(width: 100%, fill: greenbg, stroke: 0.7pt + greenedge, inset: 5pt, radius: 2pt)[
            *`n2`* (kept)\
            $alpha = top$
          ],
          block(width: 100%, fill: greenbg, stroke: 0.7pt + greenedge, inset: 5pt, radius: 2pt)[
            *`n3`* (kept)\
            $alpha = top$
          ],
        )
        #v(5pt)
        #block(width: 100%, fill: white, stroke: 0.8pt + greenedge, inset: 5pt, radius: 2pt)[
          *Emergent Surface Offer* `+durable` (`Polarity::Plus`)\
          `eval(obs)`: count kept replicas #text(fill: greenedge, weight: "bold")[$arrow.r$ `Some(Durable)` ($2 >= 2$)]
        ]
      ],
      // Middle arrows
      stack(
        spacing: 9pt,
        align(center)[
          #text(size: 8pt, fill: roseedge, weight: "bold")[observing `n1`]\
          #text(size: 10pt, fill: roseedge, weight: "bold")[$arrow.r.not$ BLOCKED]
        ],
        align(center)[
          #text(size: 8pt, fill: greenedge, weight: "bold")[surface `+durable`]\
          #text(size: 10pt, fill: greenedge, weight: "bold")[$arrow.l.r$ VISIBLE]
        ],
      ),
      // Right: Exterior agents
      stack(
        spacing: 8pt,
        block(width: 100%, fill: luma(248), stroke: 0.7pt + luma(140), inset: 6pt, radius: 2pt)[
          *External `app`*\
          `-use_durable` (accepts surface)\
          `-pierce_n1` (wall blocks `canObserve`)
        ],
        block(width: 100%, fill: warmbg, stroke: 0.6pt + warmedge, inset: 6pt, radius: 2pt)[
          *Unrelated `metrics`*\
          Outside $J^-_Phi ("app:ready")$\
          (provably isolated)
        ],
      ),
    )
  ],
  caption: [Conceptual illustration of an opaque superagent. Internal replicas `{n1, n2, n3}` coordinate behind a non-piercing event horizon; the emergent surface `+durable` promise computes its 2-of-3 quorum directly in `eval` while `canObserve` structurally blocks external piercing of `n1`.],
) <fig-opaque>

Every mathematical definition below exists solely to make scenarios like these exact, composable, and universally guaranteed across *any* domain.

// ============================================================================
// Section 3
// ============================================================================

= The Promise Algebra

Let $A$ be a finite set of autonomous *agents*, $P$ a finite set of *promises*, $B$ a domain *payload* type, and $V$ an arbitrary *subjective assessment* type. A *Promise Graph* $cal(G)$ @bergstra2008static equips a set of promises $P$ with spatial containment and opaque boundaries over $A$.

== Polarity, Plain-Set `target` & `scope`, and Eliminating Central Algebras

Every promise $pi in P$ carries:
+ Its autonomous *promiser* $"promiser"(pi) in A$.
+ Its *algebraic polarity* $"polarity"(pi) in \{+, -\}$ (`Polarity::Plus` / `Polarity::Minus`) @bergstra2014impositions: `+` offers or emits a behavior or proposal, while `-` voluntarily accepts or relies on one. Restricting polarity to `{+, -}` keeps coercion structurally inexpressible—an unsolicited `+` proposal has zero causal effect unless a recipient voluntarily chooses to observe and act upon it (*Law I*).
+ Its *target set* $"target"(pi) subset.eq A$—the plain set of agents addressed by $pi$ (who may act on it).
+ Its *visibility scope* $"scope"(pi) subset.eq A$—the plain set of agents allowed to observe $pi$.

Following @bergstra2008static @bergstra2014impositions, separating `target` from `scope` supports silent listeners and third-party auditors ($x in "scope"(pi) without "target"(pi)$) cleanly, while representing both directly as plain finite sets (`BTreeSet<A>`) eliminates sentinel enums (`All`, `Default`, `Include`/`Exclude`) and lets users form arbitrary scopes via standard set union, intersection, and difference. Every promiser automatically observes its own promises @bergstra2014impositions:
$ "inScope"(pi, x) quad <=> quad (x = "promiser"(pi)) or (x in "scope"(pi)). $

*Why no central `BodyAlgebra`?* Earlier formulations centralized bilateral matching in a global `overlap(o, u) -> Option<M>` trait. In practice, however, compatibility is *local to each autonomous promise*: a `230 V` inverter filters `48 V` cells and `230 V` requests, a cloud tenant checks a continuous trust threshold $alpha >= 0.80$ alongside protocol versions, and an auditor inspects active leases without matching any complementary acceptance. Placing `observes` and `eval` directly on each promise lets domains share helper types as ordinary syntactic sugar while keeping the mathematical kernel completely free of hardcoded matching algebras or forced identifier fields.

== Spatial Containment and Opaque Event Horizons

Autonomous agents group spatially into recursive *superagents* @burgess2015spacetimes2 (§3.3–3.7). A *containment forest* $cal(C) = ("parent", "isOpaque")$ assigns each agent at most one containing superagent (enforcing an acyclic forest and rejecting self-containment, cycles, or conflicting reparenting by construction) and marks each superagent either *transparent* (a logical grouping whose interior remains directly visible) or *opaque* (an encapsulated chamber with a hard boundary). Notice we deliberately call this relation *containment* rather than "hierarchy": in Promise Theory, spatial inclusion confers no top-down command authority.

Write $s #splus a$ if $s$ is a strict containing ancestor of $a$ in $cal(C)$, and $s prec.eq a$ if $a = s$ or $s #splus a$.

#defbox("Definition 1", [Non-Piercing Opaque Wall and Opaque Chambers])[
  Two agents $a, b in A$ respect every opaque boundary in $cal(C)$, written $"noOpaqueWall"(cal(C), a, b)$, if and only if for every $s in A$ with $"isOpaque"(s) = top$:
  $ (s #splus a => s prec.eq b) quad and quad (s #splus b => s prec.eq a). $
  Define $"chamber"(x) in "Option"(A)$ as the nearest strict opaque ancestor of $x$ (or `none` if no strict ancestor of $x$ is opaque). On any valid acyclic containment forest, we prove in Lean 4 (`noOpaqueWall_iff_sameChamberOrBorder`) the exact equivalence:
  $ "noOpaqueWall"(cal(C), a, b) quad <=> quad "chamber"(a) = "chamber"(b) or "chamber"(a) = "some"(b) or "chamber"(b) = "some"(a). $
]

This reflexive, symmetric relation captures exact Russian-doll encapsulation: opaque superagents partition the forest into nested *chambers* separated by their surface boundaries, allowing agents inside a chamber to coordinate freely with one another and with their enclosing chamber's surface while blocking any direct observation across the wall—even from an enclosing grandparent superagent above it. The chamber equivalence reduces wall checks from an $O(|A| dot "depth")$ universal quantifier to an exact $O(1)$ three-comparison test.

== Epistemic Visibility, Bilateral Promise Law, and Generic Assessments $alpha : A times P -> V$

Following Bergstra and Burgess @bergstra2008static @bergstra2014impositions @burgess2014spacetimes1 @burgess2015spacetimes2, Baugr separates *epistemic observation* (`scope`) from *operational causal binding* (`target` + `Polarity`) via two crisp laws:
+ *Uniform epistemic visibility (`canObserve`):* An agent $"obs"$ can observe and subjectively assess promise $d$ ($alpha("obs", d) in V$) if and only if $"obs"$ is in $d$'s visibility `scope` and no opaque wall separates them:
  $ "canObserve"(cal(G), "obs", d) quad <=> quad "inScope"(d, "obs") and "noOpaqueWall"(cal(C), "obs", "promiser"(d)). $
+ *Bilateral Promise Law (`canDepend`):* Letting $a = "promiser"(p)$ and $b = "promiser"(d)$, promise $p$ may causally depend on another promise $d != p$ if and only if $d$ is visible to $a$ (`canObserve`) *and* either:
  - *Containment boundary (`inBoundary`)*: $a = b$ (self-reliance or assisted reliance via $a$'s own `-` promise—realizing Burgess's *Conditional Promise Law* `+b | -c` @burgess2014spacetimes1 @burgess2026quantitative) or $a #splus b$ (superagent irreducible emergence @burgess2015spacetimes2, Lemma L1975); or
  - *Bilateral opposite-polarity binding (`bilateralBinding`)*: $"polarity"(p) != "polarity"(d) and a in "target"(d) and b in "target"(p)$ (a voluntary `-` acceptance binding to a `+` offer mutually addressing one another, or symmetric provider tenancy `+f(R) | -R`).
  $ "canDepend"(cal(G), p, d) quad <=> quad d != p and "canObserve"(cal(G), a, d) and ("inBoundary"(cal(G), a, b) or "bilateralBinding"(cal(G), p, d)). $

Consequently, a `+` offer can *never* silently depend directly on another external agent's `+` offer—forcing an agent to declare an explicit `-` acceptance promise on its boundary first—and a silent observer in $"scope" without "target"$ can witness and assess promises passively (`canObserve`) without ever hijacking a binding addressed to someone else!

Every promise $p in P$ then supplies two pure local functions:
+ *Voluntary observation filter* $"observes"(p, d) in \{bot, top\}$: narrows which admissible promises $d$ promise $p$ chooses to read (typically just payload type `body_is::<AcPower>()` or exact handle `is(&h)`—with polarity and mutual targeting already enforced by the kernel!):
  $ "deps"(cal(G), p) = [thin d in P mid(|) "canDepend"(cal(G), p, d) and "observes"(p, d) thin]. $
+ *Pure local evaluation* $"eval"(p, "obs") -> "Option"(B)$: given the list of triples $(d, S(d), alpha("promiser"(p), d))$ for every $d in "deps"(cal(G), p)$—pairing each observed promise $d$ with its already-resolved body $S(d) in "Option"(B)$ and $p$'s promiser's *subjective assessment* $alpha("promiser"(p), d) in V$—`eval` returns `some(b)` if $p$ activates with resolved body $b in B$, or `none` if $p$ remains inactive.

*Why generic $V$ instead of booleans?* Burgess's Quantitative Promise Theory @burgess2026quantitative explicitly models assessments as continuous probabilities, trust intervals, or multi-valued confidence scores—not merely binary bits. Because Baugr's kernel never hardcodes boolean evaluation logic into `eval`, every single Lean 4 theorem holds *universally over any type $V$*: boolean kept/broken (`bool`), continuous trust (`f32` $in [0, 1]$, as in `examples/tenancy.rs`), integer quality tiers (`usize`, exercised in our 500-case Lean 4 DRT), or Kleene three-valued logic.

== Pure Acyclic Causal Stratification (F1) and Structural Diagnostics

A key design question is whether promise-level observation graphs should permit cyclic dependencies. Supporting arbitrary cyclic evaluation over user-defined `eval` functions requires proving monotonicity for every user function—effectively forcing an embedded monotone DSL of opaque lattice tokens (similar to Datafun/LVars) onto every practitioner. Yet in Semantic Spacetime $gamma(3,4)$, `+LeadsTo` links are *timelike causal precedence between Events*: a promise causally depending on itself is a *closed timelike curve*. Meanwhile, realistic bidirectional agent protocols—such as host $A$ providing networking to $B$, $B$ providing DNS to $A$, and $A$ establishing TLS using $B$'s DNS—are *already completely acyclic at the promise level* (`A:net` $arrow.r$ `B:dns` $arrow.r$ `A:tls`).

Baugr therefore adopts *pure acyclic causal stratification (F1)*: a rank assignment $"rank" : P -> NN$ is a *valid stratification* of $cal(G)$ if and only if every causal dependency sits strictly in a lower stratum:
$ "ValidStratification"(cal(G), "rank") quad <=> quad forall p in P, thin forall d in "deps"(cal(G), p), quad "rank"(d) < "rank"(p). $
Any acyclic promise graph admits a valid stratification (computed deterministically by Kahn's topological sort); any promise-level cycle is rejected explicitly as `CycleError`. Evaluation then executes in a *single topological pass* across strata $0, 1, dots, M$ (`evalGraph`):
- Stratum $0$ evaluates root promises (`deps = []`) against empty state.
- Stratum $s + 1$ evaluates promises of rank $s + 1$ against the frozen resolved state of strata $<= s$.

Zero fixed-point iteration, zero lattice/monotonicity restrictions on $B$ or $V$, and guaranteed termination in $O(|P| + |E|)$ pass order!

Finally, static diagnostics (`PromiseGraph::lint()`) inspect the graph before resolution and report four structural hazards without restricting expressive freedom: `TargetOutsideScope` (addressing an agent that cannot observe the promise), `TargetBehindOpaqueWall` (addressing across an opaque wall), `UnknownAgent` (referencing an unregistered agent in `target` or `scope`), and `IncompleteInformation` @burgess2015spacetimes2 (a promise depending on a same-promiser surface promise that one of its targets cannot observe).

// ============================================================================
// Section 4
// ============================================================================

= The Geometry of Semantic Spacetime $gamma(3,4)$

So far we have defined an *operational* semantics: given a `PromiseGraph` and observer-local assessment $alpha : A times P -> V$, which promises activate and with what bodies? Now we turn to the second pillar of Baugr: *causal geometry*.

== Three Node Kinds and Four Signed Axes

Semantic Spacetime @burgess2016spacetimes3 @burgess2025sst observes that structured knowledge and distributed processes do not live in an untyped graph. Every entity falls into one of *three disjoint ontological kinds*:

- *Event* ($e$): an ephemeral, timelike happening or promise realization (a power grant, a failover decision, a lease acceptance).
- *Thing* ($t$): an enduring, spacelike carrier of agency (a battery cell, a bank superagent, a server, a tenant).
- *Concept* ($c$): a persistent, unrealized attribute, type, or intent (a voltage contract, a durability SLA, a port lease intent).

Nodes are connected by *four irreducible signed link axes* @burgess2016spacetimes3 @burgess2025sst:
+ *Near* ($0$, symmetric): proximity, equivalence, or similarity ($N$).
+ *LeadsTo / Follows* ($plus.minus 1$): temporal or causal precedence ($+L$ forward, $-L$ backward).
+ *Contains / ContainedBy* ($plus.minus 2$): spatial or logical containment / membership ($+C$, $-C$).
+ *Expresses / ExpressedBy* ($plus.minus 3$): attribution of a property or intent ($+E$, $-E$).

Not every combination of node kinds and link axes makes physical sense—a timeless Concept cannot causally precede a physical Thing, nor can a Thing "lead to" another Thing without an Event mediating the change. Baugr adopts Burgess's *strict* $gamma(3,4)$ admissibility matrix (@tab-gamma34), where negative links are the exact antisymmetric converses of positive links: $"allowed"(u, r, v) = "allowed"(v, r^(-1), u)$.

#figure(
  {
    set text(size: 8.8pt)
    table(
      columns: (auto, auto, auto, auto, auto),
      inset: 5pt,
      align: center,
      stroke: (x: none, y: 0.4pt + luma(200)),
      fill: (_, row) => if row == 0 { softbg } else { none },
      [*Transition*], [*Near* ($0$)], [*+LeadsTo* ($+1$)], [*+Contains* ($+2$)], [*+Expresses* ($+3$)],
      [$e -> e$], [Yes], [Yes], [Yes], [No],
      [$e -> t$], [No], [No], [Yes], [No],
      [$e -> c$], [No], [No], [No], [Yes],
      [$t -> e$], [No], [No], [No], [No],
      [$t -> t$], [Yes], [No], [Yes], [No],
      [$t -> c$], [No], [No], [No], [Yes],
      [$c -> e$], [No], [No], [No], [No],
      [$c -> t$], [No], [No], [No], [No],
      [$c -> c$], [Yes], [No], [No], [Yes],
    )
  },
  caption: [Strict $gamma(3,4)$ admissibility matrix for positive links @burgess2025sst. Inverse links (`-LeadsTo`, `-Contains`, `-Expresses`) obey exact antisymmetry. Notice that `+LeadsTo` is permitted *only* between Events ($e -> e$).],
) <tab-gamma34>

This strict discipline yields three clean algebraic properties (all formally verified in §5):
- *Dual-link symmetry:* Storing a forward link $u arrow.r^(+r) v$ or its inverse $v arrow.r^(-r) u$ represents the *same* underlying relationship; causal reachability and light cones normalize both directions seamlessly.
- *Transitivity and inference closure:* Every positive axis is transitively closed, and Couch/Burgess semantic inference holds identically: `Contains ; Expresses` $subset.eq$ `Expresses` and `Near ; Expresses` $subset.eq$ `Expresses`.
- *Causal queries & quotient coarse-graining $bold(G)$:* Directed `sources(axis)` and `sinks(axis)` filter strictly to node meta-types admissible on `axis` (so causal `LeadsTo` sources/sinks return *only* Events, never Things or Concepts). Any kind-homogeneous partition collapses a $gamma(3,4)$ graph into a coarser well-formed $gamma(3,4)$ graph (dropping interior self-loops), letting architects zoom out from fine components to subsystems without violating spacetime invariants.

== The Canonical Functor $Phi$ and Causal Light Cones

Now comes the unifying bridge between Promise Theory and Semantic Spacetime. In @tab-gamma34, *only Events can lead to Events* @burgess2025sst (Appendix A). Mapping each *agent* to an enduring *Thing*, each *promise* to a causal *Event*, and each promise's *intent* to an expressed *Concept* turns bidirectional agent interactions (`A:net` $arrow.r^(+L)$ `B:dns` $arrow.r^(+L)$ `A:tls`) into a strict acyclic causal event DAG:

#defbox("Definition 2", [Canonical Projection Functor $Phi : "PromiseGraph" -> gamma(3,4)$])[
  Given a `PromiseGraph` $cal(G)$, the canonical graph $Phi(cal(G))$ has nodes $"Agent"(a) : t$, $"Promise"(p) : e$, and $"Intent"(p) : c$, with four families of well-formed links:
  + *Superagent containment* ($t arrow.r^(+C) t$): $"Agent"(s) arrow.r^(+C) "Agent"(c)$ whenever $s = "parent"(c)$.
  + *Promise participation* ($e arrow.r^(+C) t$): $"Promise"(p) arrow.r^(+C) "Agent"("promiser"(p))$ linking each promise event to its promiser.
  + *Intent expression* ($t arrow.r^(+E) c$ and $e arrow.r^(+E) c$): both $"Agent"("promiser"(p))$ and $"Promise"(p)$ express $"Intent"(p)$.
  + *Causal precedence* ($e arrow.r^(+L) e$): $"Promise"(d) arrow.r^(+L) "Promise"(p)$ for every observed visible dependency $d in "deps"(cal(G), p)$.
]

Once a `PromiseGraph` lives in $gamma(3,4)$, every promise $pi$ acquires two canonical geometric light cones:
- Its *forward causal light cone* $J^+_Phi (pi)$: all promise events reachable from $pi$ along $+L$ (its exact *blast radius*).
- Its *reverse causal light cone* $J^-_Phi (pi)$: all promise events from which $pi$ is reachable along $+L$ (its exact *causal ancestry*).

@fig-microgrid illustrates this projection on the Multi-Bank Microgrid from §2.1: the left side shows the voluntary promise graph (`bank_east`, `bank_west`, `mains`, `aux`, loads, auditor); the right side shows its canonical $gamma(3,4)$ image $Phi(cal(G))$, showing cleanly why `bank_west` and `site_auditor` lie strictly outside $J^-_Phi ("clinic:aux")$.

#figure(
  kind: image,
  supplement: [Figure],
  block(
    width: 100%,
    inset: 9pt,
    stroke: 0.5pt + luma(195),
    radius: 3pt,
    fill: white,
  )[
    #set par(justify: false)
    #set text(size: 8.1pt)
    #grid(
      columns: (0.90fr, auto, 1.52fr),
      align: center + horizon,
      gutter: 6pt,
      // Left: PromiseGraph
      block(
        width: 100%,
        fill: luma(249),
        stroke: 0.6pt + luma(170),
        inset: 7pt,
        radius: 3pt,
      )[
        #align(left)[#text(weight: "bold", fill: deep)[Promise Graph $cal(G)$]]
        #v(5pt)
        #block(width: 100%, fill: white, stroke: 0.6pt + accent, inset: 4.5pt, radius: 2pt)[
          *`mains`* (`+Power 230V, 5kW`) & *`aux`* (`+Power 230V, 500W`)
        ]
        #v(4pt)
        #text(size: 7.5pt, fill: luma(80))[uniform `canObserve` + `observes`/`eval`]
        #v(4pt)
        #block(width: 100%, fill: white, stroke: 0.6pt + accent, inset: 4.5pt, radius: 2pt)[
          *`bank_east`* (opaque, `48V` cells)\
          `+PriorityGrant` ($N$-priority `230V`)
        ]
        #v(4pt)
        #grid(
          columns: (1fr, 1fr),
          gutter: 5pt,
          block(width: 100%, fill: greenbg, stroke: 0.6pt + greenedge, inset: 4.5pt, radius: 2pt)[
            *`clinic`*\
            #text(size: 7.2pt)[`+Request`\ `-DrawPower`\ `-ResidualDraw`]
          ],
          block(width: 100%, fill: warmbg, stroke: 0.6pt + warmedge, inset: 4.5pt, radius: 2pt)[
            *`bank_west` & `auditor`*\
            independent bank;\
            silent scope listener
          ],
        )
      ],
      // Arrow Phi
      align(center)[
        #text(size: 10pt, weight: "bold", fill: accent)[$Phi$]\
        #text(size: 13pt, weight: "bold", fill: accent)[$arrow.r$]
      ],
      // Right: gamma(3,4) projection
      block(
        width: 100%,
        fill: white,
        stroke: 0.6pt + accent,
        inset: 7pt,
        radius: 3pt,
      )[
        #align(left)[#text(weight: "bold", fill: deep)[Semantic Spacetime $Phi(cal(G)) in gamma(3,4)$]]
        #v(4pt)
        // Things layer
        #block(width: 100%, fill: softbg, stroke: 0.5pt + luma(185), inset: 4.5pt, radius: 2pt)[
          #align(left)[*Things ($t$)*: `mains`, `aux`, `bank_east` ($arrow.r^(+C)$ `cells`), `clinic`, `bank_west`, `auditor`]
        ]
        #v(4pt)
        // Events layer with shaded reverse light cone
        #grid(
          columns: (1.88fr, 0.68fr),
          gutter: 5pt,
          block(
            width: 100%,
            fill: greenbg,
            stroke: (paint: greenedge, thickness: 1.0pt, dash: "dashed"),
            inset: 4.5pt,
            radius: 3pt,
          )[
            #align(left)[#text(size: 7.3pt, weight: "bold", fill: greenedge)[Events ($e$) inside $J^-_Phi ("clinic:aux")$]]
            #v(3pt)
            #text(size: 6.7pt)[`mains`, `cells`, `reqs` $arrow.r^(+L)$ `east:grant`]\
            #text(size: 6.7pt)[`east:grant` $arrow.r^(+L)$ `clinic:draw`]\
            #text(size: 6.7pt)[`clinic:draw`, `aux:power` $arrow.r^(+L)$ *`clinic:aux`*]
          ],
          block(
            width: 100%,
            fill: warmbg,
            stroke: 0.6pt + warmedge,
            inset: 4.5pt,
            radius: 3pt,
          )[
            #align(left)[#text(size: 7.3pt, weight: "bold", fill: warmedge)[Outside $J^-$]]
            #v(3pt)
            #text(size: 6.9pt)[`bank_west:*`]\
            #text(size: 6.9pt)[`auditor:*`]\
            #text(size: 6.8pt, fill: luma(80))[no $+L$ path]
          ],
        )
        #v(4pt)
        // Concepts layer
        #block(width: 100%, fill: luma(247), stroke: 0.5pt + luma(185), inset: 4.5pt, radius: 2pt)[
          #align(left)[*Concepts ($c$)*: Intent of each promise #h(1fr) _($t, e arrow.r^(+E) c$)_]
        ]
      ],
    )
  ],
  caption: [Canonical projection $Phi$ of the Multi-Bank Microgrid into strict Semantic Spacetime $gamma(3,4)$. Even across multi-stage priority allocation and residual shortfall computation, Law III guarantees that any perturbation to `bank_west` or `site_auditor` (outside the dashed reverse light cone $J^-$) leaves `clinic:aux` strictly invariant.],
) <fig-microgrid>

Complementing $Phi$, every superagent $S$ also induces a *coarse-graining directory* $pi_"directory" (S)$ @burgess2015spacetimes2 (Def. L1736), partitioning $S$'s interior sub-agents and interior promises from the explicit surface promises visible to external observers.

// ============================================================================
// Section 5
// ============================================================================

= The Four Universal Laws (Machine-Checked in Lean 4)

We now state the four universal laws guaranteed for *every* `PromiseGraph` expressible in Baugr—over *any* payload type $B$ and *any* assessment type $V$—and catalog all *27 machine-checked theorems* proved in pure Lean 4 (zero `Mathlib`, zero `sorryAx`).

== Law I — Non-Coercion, Polarity, and Bilateral Target Enforcement

#lawbox("I", [Non-Coercion & Target Enforcement (`autonomy_unobserved_promise_inert`, `autonomy_out_of_scope_inert`, `autonomy_unaccepted_offer_inert`, `autonomy_untargeted_imposition_inert`)])[
  Let $cal(G)$ be any `PromiseGraph`, $alpha : A times P -> V$ any assessment, and $S : P -> "Option"(B)$ any state. Extend $cal(G)$ with any new promise $pi_"new"$ (`extendPromise g p_new`). Even if $"observes"(pi, -)$ were identically `true`:
  + *Scope autonomy:* If $"promiser"(pi) != "promiser"(pi_"new")$ and $"promiser"(pi) in.not "scope"(pi_"new")$, then $pi_"new"$ is inert on $pi$ (`autonomy_out_of_scope_inert`).
  + *True non-coercion & Conditional Promise Law:* If $pi_"new"$ comes from outside $"promiser"(pi)$'s containment boundary (`inBoundary = false`) and has the *same polarity* as $pi$ (e.g., an external `+` imposition vs. any `+` promise of $"promiser"(pi)$), then $pi_"new"$ is *unconditionally inert* on $pi$—even in full `scope` and even targeting $"promiser"(pi)$ (`autonomy_unaccepted_offer_inert`).
  + *Bilateral target enforcement:* If $pi_"new"$ comes from outside $"promiser"(pi)$'s containment boundary and either $"promiser"(pi) in.not "target"(pi_"new")$ (preventing a `scope \ target` witness from hijacking a promise addressed to someone else) or $"promiser"(pi_"new") in.not "target"(pi)$ (preventing unsolicited impositions from an untargeted agent), then $pi_"new"$ is *unconditionally inert* on $pi$ (`autonomy_untargeted_imposition_inert`).
]

*Why it holds:* Every causal dependency passes through `canDepend(g, p, d)`, which mechanically enforces `canObserve` *and* `(inBoundary || bilateralBinding)` before `observes` is consulted. Thus unsolicited impositions, same-polarity external offers, out-of-scope announcements, and untargeted promises can never enter `deps(g, p)`, leaving `evalPromise` bit-for-bit identical for arbitrary $B$ and $V$.

== Law II — Boundary Integrity (Opaque Chambers & Event-Horizon Cut)

#lawbox("II", [Boundary Integrity (`noOpaqueWall_iff_sameChamberOrBorder`, `opaque_non_piercing`, `opaque_no_direct_causal_crossing`, `opaque_event_horizon_cut`)])[
  Let $cal(C)$ be a valid acyclic containment forest, $s$ an opaque superagent in $cal(C)$, $a$ a strict interior member ($s #splus a$), and $b$ an exterior agent ($not (s prec.eq b)$—including an enclosing parent superagent above $s$). Then:
  + *Opaque-chamber equivalence:* For all agents $x, y$, $"noOpaqueWall"(x, y) <=> "chamber"(x) = "chamber"(y) or "chamber"(x) = "some"(y) or "chamber"(y) = "some"(x)$ (`noOpaqueWall_iff_sameChamberOrBorder`).
  + *Non-piercing (outward and inward):* Neither can an exterior agent observe an interior promise (`opaque_non_piercing`) nor can an interior agent observe an exterior promise (`opaque_non_piercing_inward`)—even if `scope` includes every agent.
  + *No direct causal crossing:* Every `+LeadsTo` edge in $Phi(cal(G))$ satisfies `noOpaqueWall` between source and target promisers (`opaque_no_direct_causal_crossing`).
  + *Event-horizon vertex cut & interior isolation:* Every causal path in $Phi(cal(G))$ from any strict interior promise of $s$ to any exterior promise *must* pass through an intermediate *surface promise* owned by $s$ (`opaque_event_horizon_cut`), and any interior assessment perturbation outside $J^-_Phi (pi_"ext")$ leaves $pi_"ext"$ strictly invariant (`opaque_interior_perturbation_contained`).
]

*Why it holds:* Because `canObserve` uniformly enforces `noOpaqueWall` across every observation with zero special cases, opaque superagents partition the containment forest into hermetic chambers whose surface promises form a genuine graph-theoretic *vertex cut* in Semantic Spacetime separating $s$'s interior from the entire exterior universe.

== Law III — Causal Locality (Reverse Light-Cone Containment)

#lawbox("III", [Causal Locality (`perturbation_in_reverse_cone`)])[
  Let $alpha_1, alpha_2 : A times P -> V$ be any two observer-local assessments over *any* type $V$ that agree on every promise $d$ inside the Semantic Spacetime reverse causal light cone of a target promise $pi$—that is, whenever $"Promise"(d)$ can reach $"Promise"(pi)$ along dual-normalized `+LeadsTo` edges in $Phi(cal(G))$. Then for any stratification $"rank"$ and top stratum $M$, $pi$ resolves to the exact same `Option(B)` under $alpha_1$ and $alpha_2$.
]

*Why it holds:* `evalPromise_local` proves that `evalPromise` depends solely on $S(d)$ and $alpha("promiser"(p), d)$ for $d in "deps"(cal(G), p)$. Since $Phi$ emits $"Promise"(d) arrow.r^(+L) "Promise"(p)$ for every $d in "deps"(cal(G), p)$ (`dep_gives_leadsTo`), induction on stratum $s$ shows that any perturbation outside $J^-_Phi (pi)$ is causally unreachable—regardless of how non-monotonic `eval` is or what type $V$ assessments inhabit.

== Law IV — Order Independence & Causal Acyclicity (F1)

#lawbox("IV", [Order Independence & Zero Closed Timelike Curves (`evalGraph_fixed_point`, `stratification_independent`, `causal_dag_no_closed_timelike_curve`)])[
  Let $"rank"_1, "rank"_2 : P -> NN$ be *any* two valid stratifications of $cal(G)$ bounded by $M_1, M_2$. Then:
  + *Single-pass fixed-point exactness:* Every $p in P$ satisfies $F(p) = "evalPromise"(cal(G), alpha, F, p)$ where $F = "evalGraph"(cal(G), alpha, "rank"_1, M_1)$ (`evalGraph_fixed_point`).
  + *Order Independence:* Evaluating $cal(G)$ under $"rank"_1$ and under $"rank"_2$ yields the *exact same* resolved body for every $p in P$ (`stratification_independent`):
    $ "evalGraph"(cal(G), alpha, "rank"_1, M_1)(p) = "evalGraph"(cal(G), alpha, "rank"_2, M_2)(p). $
  + *Zero closed timelike curves:* No promise $p$ can causally precede itself via any non-empty `+LeadsTo` path in $Phi(cal(G))$ (`causal_dag_no_closed_timelike_curve`).
]

*Proof insight:* Because every dependency $d in "deps"(cal(G), p)$ satisfies $"rank"(d) < "rank"(p)$, once stratum $s$ passes $"rank"(p)$, `evalGraph_stable` guarantees $p$'s value never changes again—making single-pass evaluation an exact global fixed point (`evalGraph_fixed_point`). Strong induction on $"rank"_1(p)$ via `evalPromise_local` immediately forces equality across any two valid stratifications (`stratification_independent`), while summing the strict inequality along any causal path makes closed timelike curves impossible (`causal_dag_no_closed_timelike_curve`).

== Complete Machine-Checked Theorem Catalog

@tab-theorems lists all *27 audited theorems* verified in pure Lean 4 (zero `Mathlib`, `0` warnings, `0 sorryAx`). Every theorem depends strictly on Lean's standard logical foundations (`propext`, `Quot.sound`, and on 3 theorems `Classical.choice`).

#figure(
  {
    set text(size: 7.9pt)
    show raw: text.with(size: 7.1pt)
    table(
      columns: (auto, 1.62fr, 1.82fr, auto),
      inset: 3.5pt,
      align: left,
      stroke: (x: none, y: 0.4pt + luma(200)),
      fill: (_, row) => if row == 0 { softbg } else { none },
      [*Family*], [*Lean 4 Theorem*], [*Verified Mathematical Property*], [*Axioms*],
      [SST], [`LinkKind.inv_inv`, `hasEdge_inv`], [Link inversion is an exact involution; dual-normalized edges are symmetric.], [_(none)_],
      [SST], [`allowed_antisym`, `hasEdge_wellFormed`], [Exact $gamma(3,4)$ antisymmetry & well-formedness of dual-normalized edges.], [`P`],
      [SST], [`allowed_pos_trans`], [Transitive closure of all four positive $gamma(3,4)$ axes.], [`P`],
      [SST], [`inference_contains_expresses`, \ `inference_near_expresses`], [Couch/Burgess semantic inference closure (`Contains;E`, `Near;E` $subset.eq$ `E`).], [`P`],
      [SST], [`coarseGrain_wellFormed`], [Kind-homogeneous quotient $bold(G)$ preserves $gamma(3,4)$ well-formedness.], [`P, Q`],
      [Law IV], [`checkValidStratification_sound`], [Executable stratification validator implies formal `ValidStratification`.], [`P, Q`],
      [Law IV], [`evalGraph_stable`], [Once stratum passes `rank p`, single-pass `evalGraph` never alters `p`.], [`P, Q`],
      [Law IV], [`evalGraph_fixed_point`], [Single-pass evaluation yields an exact global fixed point $F(p) = "evalPromise"(F, p)$.], [`P, Q`],
      [Law IV], [`stratification_independent`], [*Order Independence*: any two valid stratifications yield identical bodies for all $B, V$.], [`P, C, Q`],
      [Law IV], [`causal_dag_no_closed_` \ `timelike_curve`], [*Causal Acyclicity*: no promise causally precedes itself along $+L$ in $Phi(cal(G))$.], [`P, Q`],
      [Law I], [`autonomy_unobserved_` \ `promise_inert`], [*Non-Coercion*: inadmissible or unobserved added promises are inert for any $B, V$.], [`P`],
      [Law I], [`autonomy_out_of_scope_inert`], [*Scope Autonomy*: external out-of-scope promises are unconditionally inert.], [`P`],
      [Law I], [`autonomy_unaccepted_` \ `offer_inert`], [*Polarity & Conditional Law*: external same-polarity impositions are unconditionally inert.], [`P`],
      [Law I], [`autonomy_untargeted_` \ `imposition_inert`], [*Target Enforcement*: external promises lacking mutual `target` are unconditionally inert.], [`P`],
      [Law III], [`projectSst_wellFormed`], [Canonical functor $Phi : "PromiseGraph" -> gamma(3,4)$ is always well-formed.], [`P, Q`],
      [Law III], [`perturbation_in_reverse_cone`], [*Causal Locality*: perturbations outside $J^-_Phi (pi)$ leave $pi$'s body invariant for any $V$.], [`P, Q`],
      [Law II], [`noOpaqueWall_refl`, `noOpaqueWall_symm`], [Opaque boundary non-piercing predicate is reflexive and symmetric.], [`P, Q`],
      [Law II], [`noOpaqueWall_iff_` \ `sameChamberOrBorder`], [*Opaque-Chamber Equivalence*: exact $O(1)$ 3-comparison chamber characterization.], [`P, Q`],
      [Law II], [`opaque_non_piercing`, \ `opaque_non_piercing_inward`], [*Boundary Integrity*: opaque superagents block outward & inward observation.], [`P, C, Q`],
      [Law II], [`opaque_interior_perturbation_` \ `contained`], [Interior perturbations of an opaque superagent stay contained outside $J^-$.], [`P, Q`],
      [Law II], [`opaque_no_direct_causal_crossing`, \ `opaque_event_horizon_cut`], [*Event-Horizon Vertex Cut*: no $+L$ crosses a wall; every path hits a surface promise.], [`P, Q`],
    )
  },
  caption: [Complete catalog of all 27 audited Lean 4 theorems (`0 sorryAx`, zero `Mathlib`). Axioms: `P` = `propext`, `Q` = `Quot.sound`, `C` = `Classical.choice`.],
) <tab-theorems>

// ============================================================================
// Section 6
// ============================================================================

= Positioning and Comparison to Existing Systems

Does anything like Baugr already exist? To answer accurately, we surveyed five neighboring ecosystems: existing Promise Theory / SST implementations, Assume–Guarantee contract frameworks, Stratified Datalog and Answer Set Programming engines, relational/temporal model checkers, and categorical graph libraries. @tab-compare summarizes the landscape honestly, including where each neighboring tool strictly outperforms Baugr.

#figure(
  {
    set text(size: 7.7pt)
    table(
      columns: (1.05fr, 0.55fr, 0.55fr, 0.55fr, 0.6fr, 0.8fr, 1.35fr),
      inset: 4pt,
      align: (left, center, center, center, center, left, left),
      stroke: (x: none, y: 0.4pt + luma(200)),
      fill: (_, row) => if row == 0 { softbg } else { none },
      [*System / Paradigm*], [*Voluntary `+`/`-` & Autonomy*], [*Observer Subjectivity*], [*Opaque Walls*], [*SST $gamma(3,4)$*], [*Machine Proofs*], [*Where It Beats Baugr*],
      [*Baugr v0.8*], [*Yes* (Law I)], [*Yes* (any $V$)], [*Yes* (Law II)], [*Yes* (strict)], [Lean 4 (27 thms) + DRT], [Concrete `Promise<A, B, V>`, Bilateral Law, open payloads, generic $V$, F1 DAG, strict SST],
      [*SSTorytime / N4L* @burgess2025sstorytime], [No], [No], [Partial (`+C`)], [*Yes* (relaxed)], [No], [Human N4L authoring, PostgreSQL knowledge graphs, fuzzy search],
      [*CFEngine* @burgess1995cfengine], [Yes (OS domain)], [Local host], [Bundles (informal)], [No], [No], [Battle-tested Linux convergence runtime across millions of hosts],
      [*Assume–Guarantee / Pacti* @benveniste2018contracts @incer2025pacti], [No (global $A => G$)], [No], [Composition $times.o$], [No], [Algebraic solvers], [Continuous/hybrid CPS synthesis, polyhedral quotients & refinement],
      [*Stratified Datalog* (`Soufflé`, AFP) @jordan2016souffle @schlichtkrull2024datalog], [No (open rules)], [Manual], [Manual], [No], [AFP Isabelle (raw Datalog)], [Positive recursion / cyclic fixed points, million-tuple C++ joins (`Soufflé`)],
      [*ASP (`Clingo`)* @gebser2019clingo], [No], [Manual], [Manual], [No], [No], [Unstratified negative cycles (multiple stable equilibria) & NP optimization],
      [*Alloy* @jackson2012alloy], [No], [Manual], [Manual], [No], [Bounded SAT], [Automatic finite counterexample discovery for arbitrary relational designs],
      [*TLA+ / Quint* @lamport2002tla], [No], [Explicit msgs], [Action scoping], [No], [Model check / TLAPS], [Multi-step temporal liveness, fairness, asynchronous interleavings],
      [*Catlab.jl (C-Sets)* @patterson2022acsets], [No], [No], [Operads / cospans], [Encodable], [No], [General categorical data migrations, double-pushout rewriting, ODEs],
    )
  },
  caption: [Comparative landscape positioning Baugr against adjacent formalisms and tools across five ecosystems.],
) <tab-compare>

== Promise Theory and Semantic Spacetime Tooling

Mark Burgess's `SSTorytime` @burgess2025sstorytime realizes Semantic Spacetime as a PostgreSQL-backed knowledge-graph engine paired with the N4L narrative language. Its strength is rich knowledge representation and interactive graph exploration; it does not implement promise evaluation, observer-local assessment, opaque wall enforcement, or interactive theorem proving. Similarly, `CFEngine` @burgess1995cfengine pioneered Promise Theory in production Linux administration, embedding promise semantics inside a domain-specific OS convergence runtime rather than exposing a reusable, formally proved mathematical kernel.

== Assume–Guarantee Contracts (Benveniste et al., Pacti)

Assume–Guarantee (A/G) contract theory @benveniste2018contracts and its modern algebraic engine `Pacti` @incer2025pacti share modular composition goals with conditional promises, yet rest on fundamentally different epistemologies. A/G contracts model *obligations* over a single objective environment ($A => G$) and focus on *refinement, quotient, and continuous/polyhedral synthesis* for cyber-physical systems. Promise Theory rejects obligation in favor of *voluntary `+`/`-` alignment* and treats *subjective, potentially non-boolean observer disagreement* ($alpha_a (pi) != alpha_b (pi)$) as first-class. `Pacti` dominates continuous control synthesis and algebraic contract decomposition; Baugr dominates decentralized autonomy, opaque encapsulation, and causal light-cone analysis.

== Stratified Datalog and Answer Set Programming

Baugr's F1 topological evaluation sits cleanly as the acyclic fragment of Apt–Blair–Walker stratified semantics @apt1988stratified—trading cyclic rule recursion (handled by `Soufflé` @jordan2016souffle and formalized for raw Datalog in Isabelle/HOL @schlichtkrull2024datalog) and unstratified negative equilibria (`Clingo` @gebser2019clingo) for *universal structural laws* (Laws I–IV) over arbitrary host-language `eval` functions and arbitrary non-boolean assessment spaces $V$ with zero monotonicity DSL. Whenever a problem genuinely requires cyclic recursive reachability or NP optimization over multiple stable equilibria, `Soufflé` or `Clingo` is strictly the right tool.

== Relational, Temporal, and Categorical Frameworks

`Alloy` @jackson2012alloy excels at bounded counterexample discovery during exploratory modeling, whereas Baugr's Lean 4 proofs establish universal theorems valid for finite systems of *arbitrary* size. `TLA+` @lamport2002tla and `Quint` verify *multi-step temporal traces*, asynchronous interleavings, and liveness under fairness; Baugr models *voluntary intent, subjective snapshots $alpha$, and causal geometry*. The two are naturally complementary—a layered architecture can use Baugr to govern structural intent, autonomy, and opaque boundaries while verifying multi-step runtime protocols with TLA+ or Quint. Finally, `Catlab.jl` @patterson2022acsets offers general attributed C-sets where $gamma(3,4)$ schemas could be encoded, but focuses on scientific computing migrations rather than formally verified Promise Theory semantics.

*Summary of Baugr's niche:* To our knowledge, no prior library or proof-assistant formalization unifies Bergstra–Burgess Promise Theory (with arbitrary subjective assessment space $V$ and zero embedded condition DSL) with strict $gamma(3,4)$ Semantic Spacetime in a minimal, domain-agnostic, machine-checked kernel where Autonomy, Opaque Event Horizons, Reverse Light-Cone Locality, and Order Independence are proved once for all systems.

// ============================================================================
// Section 7
// ============================================================================

= Practical Guide: Using Baugr in Real Systems

Turning an informal decentralized architecture into a formally checked Baugr model follows the same four-step workflow regardless of domain.

== The Four-Step Practitioner Workflow

+ *Construct each promise independently (`Promise::fixed` / `Promise::new`).* Give every promise its own concrete payload struct (`DcPower`, `AcPower`, `PowerRequest`, `MainsSense`, `LocalDiesel`—zero monolithic `PromiseKind` enum, zero monolithic domain `Body` enum, zero central `BodyAlgebra`). Supply `promiser`, `Polarity::{Plus, Minus}`, plain `BTreeSet<A>` `target` (defaulting `scope = target`, overridable via `.with_scope(scope)`), voluntary filter `observes` (typically just `other.body_is::<T>()` or `other.is(&h)`—polarity and mutual targeting are enforced by the kernel!), and pure `eval(&[Observed<A, V>]) -> Option<B>`.
+ *Compose heterogeneous promises into a `PromiseGraph<A, V>`.* Build independent reusable subsystems (such as individual battery banks or consensus clusters) with `set_opaque(superagent, true)`, `contain(superagent, child)`, and `add_promise(p) -> PromiseHandle<B>`, then compose them freely via `PromiseGraph::merge` while preserving every typed handle.
+ *Run static diagnostics (`lint()`).* Before evaluating any scenario, catch targets omitted from visibility `scope` (`TargetOutsideScope`), targets blocked by an opaque wall (`TargetBehindOpaqueWall`), unregistered agent references (`UnknownAgent`), and incomplete surface information (`IncompleteInformation`).
+ *Resolve observer-local scenarios and query causal geometry.* Pass any subjective closure `graph.resolve(|observer, promise| ...)` (returning `V`) to inspect strongly typed bodies via `resolved.get(&handle) -> Option<&B>` (zero caller downcasting), project via `project_sst(&graph)` for `forward_causal_cone()` ($J^+$) and `reverse_causal_cone()` ($J^-$), and inspect superagent boundaries via `directory_of(&graph, &superagent)`.

== Worked Showcase: Modular Voltage-Aware Multi-Bank Microgrid

Below is an excerpt of the verified Rust realization in `examples/microgrid.rs`, enforcing the true Conditional Promise Law (`-sense_mains` and `-recv_reqs` declared once on the bank, feeding independent `+priority_grant` offers and passive `scope \ target` auditing while mechanically blocking untargeted power hijacking):

```rust
use std::collections::BTreeSet;
use baugr::{Polarity, Promise, PromiseGraph, PromiseHandle, SstNode, directory_of, project_sst};

// Independent payload structs (can live in separate crates — zero central GridBody enum!):
#[derive(Clone, Debug, PartialEq, Eq)] struct DcPower { voltage: u16, watts: u32 }
#[derive(Clone, Debug, PartialEq, Eq)] struct AcPower { voltage: u16, watts: u32 }
#[derive(Clone, Debug, PartialEq, Eq)] struct PowerRequest { voltage: u16, watts: u32, priority: u8 }
#[derive(Clone, Debug, PartialEq, Eq)] struct MainsSense;
#[derive(Clone, Debug, PartialEq, Eq)] struct AcceptedRequests(Vec<(u8, &'static str, u32)>);

// 1. Bank's explicit `-` acceptance sensing upstream mains (Conditional Promise Law + Complete Info)
fn sense_mains(bank: &'static str, mains: &'static str, recipients: &[&'static str])
    -> Promise<&'static str, MainsSense, bool>
{
    let mut scope: BTreeSet<&'static str> = recipients.iter().copied().collect();
    scope.insert(mains);
    Promise::new(
        bank, Polarity::Minus, BTreeSet::from([mains]),
        move |other| *other.promiser() == mains && other.body_is::<AcPower>(),
        |obs| obs.iter().any(|o| {
            o.assessment && matches!(o.body::<AcPower>(), Some(p) if p.voltage == 230 && p.watts > 0)
        }).then_some(MainsSense),
    ).with_scope(scope)
}

// 2. Bank's explicit `-` acceptance collecting & sorting voltage-matching requests ONCE
fn recv_requests(bank: &'static str, recipients: &[&'static str])
    -> Promise<&'static str, AcceptedRequests, bool>
{
    Promise::new(
        bank, Polarity::Minus, recipients.iter().copied().collect(),
        |other| other.body_is::<PowerRequest>(), // polarity & mutual target enforced by kernel!
        |obs| {
            let mut reqs: Vec<_> = obs.iter().filter_map(|o| {
                match (o.assessment, o.body::<PowerRequest>()) {
                    (true, Some(r)) if r.voltage == 230 => {
                        Some((r.priority, *o.promise.promiser(), r.watts))
                    }
                    _ => None,
                }
            }).collect();
            reqs.sort_by(|(p1, a1, _), (p2, a2, _)| p1.cmp(p2).then_with(|| a1.cmp(a2)));
            Some(AcceptedRequests(reqs))
        },
    )
}

// 3. Bank's `+` priority grant conditioned strictly on OWN `-sense`, OWN `-recv`, & interior `48V` cells
fn priority_grant(
    bank: &'static str, min_cells: usize, sense: PromiseHandle<MainsSense>,
    recv: PromiseHandle<AcceptedRequests>, recipient: &'static str, auditor: &'static str,
) -> Promise<&'static str, AcPower, bool> {
    Promise::new(
        bank, Polarity::Plus, BTreeSet::from([recipient]),
        move |other| other.is(&sense) || other.is(&recv) || other.body_is::<DcPower>(),
        move |obs| {
            if obs.iter().any(|o| o.assessment && o.body::<MainsSense>().is_some()) { return None; }
            let (cells, cap) = obs.iter().fold((0usize, 0u32), |(c, w), o| {
                match (o.assessment, o.body::<DcPower>()) {
                    (true, Some(dc)) if dc.voltage == 48 => (c + 1, w.saturating_add(dc.watts)),
                    _ => (c, w),
                }
            });
            if cells < min_cells { return None; }
            let reqs = obs.iter().find_map(|o| o.assessment.then(|| o.body::<AcceptedRequests>())?)?;
            let mut rem = cap;
            for &(_, agent, want) in &reqs.0 {
                let g = want.min(rem);
                rem = rem.saturating_sub(g);
                if agent == recipient {
                    return (g > 0).then_some(AcPower { voltage: 230, watts: g });
                }
            }
            None
        },
    ).with_scope(BTreeSet::from([recipient, auditor])) // auditor witnesses `scope` but cannot bind!
}

// Compose two opaque banks via `merge`; verify partial grants, passive audit & blocked hijack:
let mut graph: PromiseGraph<&'static str, bool> = PromiseGraph::new();
graph.merge(east_bank_subgraph)?; // 3 x 48V cells -> `-sense`, `-recv`, `+priority_grant`
graph.merge(west_bank_subgraph)?; // 1 x 48V cell  -> independent 230V grant for `lab`
let r = graph.resolve(|obs, p| {
    !(*p.promiser() == "mains" || (*obs == "bank_east" && *p.promiser() == "east_cell1"))
})?;
assert_eq!(r.get(&grant_hosp),   Some(&AcPower { voltage: 230, watts: 1000 }));
assert_eq!(r.get(&grant_clinic), Some(&AcPower { voltage: 230, watts: 600 }));
assert_eq!(r.get(&clinic_aux),   Some(&ResidualPower { voltage: 230, watts: 200 }));
assert!(!r.is_active(pierce_cell1) && !r.is_active(auditor_hijack)); // wall & target enforced!
assert!(graph.can_observe(&"site_auditor", grant_hosp));             // passive witness works!
```

== Three Practical Deployment Patterns

Because Baugr imposes no runtime framework or domain schema, teams embed it in one of three roles:
+ *Pre-flight topology and architecture gate (CI / GitOps):* Deserialize infrastructure manifests or service contracts in an outer layer, assemble a `PromiseGraph`, and fail builds whenever an opaque boundary is pierced, a promise cycle appears, `lint()` reports incomplete surface information, or an unintended dependency enters a critical service's reverse light cone $J^-$.
+ *Interactive fault-impact and trust simulator:* Sweep subjective assessments $alpha$—binary outages, asymmetric partitions, or continuous trust degradation (`f32`)—to verify *before* deployment that critical promises either fail over cleanly or remain isolated outside the blast radius $J^+$.
+ *Embedded coordination kernel:* Because the library requires no operating-system I/O and no standard library (`#![no_std]` + `alloc`), it embeds directly inside edge controllers, custom schedulers, or policy engines as a deterministic, formally verified decision core.

// ============================================================================
// Section 8
// ============================================================================

= Verified Realization and Empirical Validation

To keep the executable library practical without sacrificing formal certainty, Baugr follows the *Verification-Guided Development* (VGD) methodology popularized by AWS Cedar @cutler2024cedar: rather than relying on fragile automated code extraction, we maintain two clean, mirroring artifacts mechanically locked together by differential testing.

- *Formal Kernel (Lean 4):* Three small specification modules mirroring §§3–4 (`Spacetime`, `Promise`, `Projection`) and five proof modules verifying all 27 theorems of @tab-theorems with zero `Mathlib` and zero `sorryAx`, compiled offline into an executable reference oracle whose tabulated evaluator `evalGraphTbl` carries its own machine-checked extensional equivalence proof (`lookupTbl_evalGraphTbl_eq`) against `evalGraph`.
- *Executable Library (Rust):* A zero-runtime-dependency, `#![no_std]` (`alloc`), `#![forbid(unsafe_code)]` Rust crate exposing the concrete type `Promise<A, B, V>`, `Polarity::{Plus, Minus}`, typed `PromiseHandle<B>`, `PromiseRef<'_, A>`, `Observed<'_, A, V>`, open-body `PromiseGraph<A, V>`, `ContainmentError<A>`, `SstGraph`, `project_sst`, and `directory_of`. Opaque boundary checks use the proved $O(1)$ chamber cache (`chamber_map`), containment invariants are enforced at mutation time, `PromiseGraph::merge` preserves all handles losslessly, and `lint()` reports `TargetOutsideScope`, `TargetBehindOpaqueWall`, `UnknownAgent`, and `IncompleteInformation`.
- *Closing the Verification Loop via 500-Case Non-Boolean DRT:* In execution, Rust computes minimal strata via Kahn's topological sort. Rather than trusting that implementation blindly, our differential test suite generates *500 randomized Promise Graphs*—mixing `Plus` and `Minus` polarities, randomized plain-set `target` and `scope` sets, random nested opaque/transparent containment forests, voluntary `observes` filters, non-monotonic XOR/OR `eval` rules, *non-boolean assessments $V = "usize" in \{0, 1, 2, 3\}$*, and intentional promise-level cycles—and sends every acyclic graph together with Rust's computed stratification to the compiled Lean 4 oracle. On every case, Lean mechanically executes our proved-sound `checkValidStratification` validator before checking bit-for-bit agreement across all resolved bodies, projected $gamma(3,4)$ edges, $O(1)$ Opaque-Chamber equivalence, and zero direct `+LeadsTo` crossings across any opaque wall (`0` divergences across 500/500 cases in `< 1 s`). Notably, during v0.6 development this exact oracle gate immediately caught a subtle cycle-accounting bug in Rust's Kahn implementation on case 0—demonstrating the concrete engineering value of VGD.
- *Cross-Domain Validation:* Three self-contained runnable examples exercise the library across unrelated domains—the *Modular Voltage-Aware Multi-Bank Microgrid* (`examples/microgrid.rs`, realizing the Conditional Promise Law `-sense_mains`/`-recv_reqs` $arrow.r$ `+priority_grant`, passive `can_observe` auditing, and blocked untargeted hijacking), the *Opaque Raft Cluster* (`examples/raft.rs`), and *Multi-Tenant Cloud Tenancy* (`examples/tenancy.rs`, featuring continuous `V = f32` trust scores, bilateral binding, and blocked untargeted lease hijacking)—alongside an automated purity check confirming zero domain-specific terms or OS I/O inside the core library.

@tab-lineage records the exact traceability from the seven foundational papers to Baugr's formal definitions.

#figure(
  {
    set text(size: 8.2pt)
    table(
      columns: (auto, 1.55fr, 1.25fr),
      inset: 4.5pt,
      align: left,
      stroke: (x: none, y: 0.4pt + luma(200)),
      fill: (_, row) => if row == 0 { softbg } else { none },
      [*Primary Source*], [*Mathematical Concept Adopted*], [*Realization in Baugr*],
      [@bergstra2008static], [Promise graphs; distinct target $T$ vs. scope $sigma$; subjective assessment], [`PromiseGraph`; `target`/`scope` `BTreeSet`; $alpha : A times P -> V$],
      [@bergstra2014impositions], [Two polarities (`+`, `-`); impositions vs. voluntary acceptance; $a in sigma$], [`Polarity::{Plus, Minus}`; `inScope`; Law I (Autonomy)],
      [@burgess2014spacetimes1], [Voluntary bilateral coordination; assisted reliance], [`observes` & `eval` over visible complementary promises],
      [@burgess2015spacetimes2], [Opaque/transparent superagents; directories $pi_"directory"$; emergence; incomplete info], [`Containment`, Opaque Chambers & Law II; `directory_of`; `IncompleteInformation`],
      [@burgess2016spacetimes3], [Four irreducible spacetime axes; multi-promise aggregation], [`LinkKind` ($0, plus.minus 1, plus.minus 2, plus.minus 3$); arbitrary `eval`],
      [@burgess2025sst], [Strict $gamma(3,4)$ rules 1–2; antisymmetry; Couch/Burgess inference; quotient $bold(G)$], [Strict `SstGraph`; dual cones; `coarse_grain`; $Phi$],
      [@burgess2026quantitative], [Observer-local quantitative assessment $alpha_a (pi)$], [Generic `Assessment` type $V$ (`bool`, `f32`, `Nat`, ...)],
    )
  },
  caption: [Direct mathematical lineage from the seven primary Bergstra and Burgess papers to Baugr.],
) <tab-lineage>

// ============================================================================
// Section 9
// ============================================================================

= Scope Boundaries and Future Directions

Keeping a mathematical kernel deep means knowing precisely where it stops. Baugr v0.8 deliberately leaves four adjacent concerns to composable layers or a dedicated second phase:

+ *Multi-step temporal dynamics:* Baugr analyzes voluntary activation and causal geometry at any observer-local snapshot $alpha : A times P -> V$. Time-evolving protocols, asynchronous message queues, and liveness under fairness belong in a temporal specification layer (such as TLA+ or Quint) whose state invariants may invoke Baugr.
+ *Cyclic promise-level fixed points:* Baugr enforces pure acyclic causal stratification (F1) so users write ordinary host functions in `eval` without an embedded monotonicity DSL and with zero closed timelike curves in $gamma(3,4)$. Domains requiring genuine cyclic positive recursion (Tarski least fixed points @tarski1955fixedpoint) or unstratified negative equilibria (multiple stable models) can either unroll cycles into distinct event promises or delegate cyclic subgraphs to Datalog (`Soufflé`) or ASP (`Clingo`).
+ *Representation-level performance optimization (Phase 2):* Baugr v0.8 keeps the mathematical core maximally modular (concrete `Promise<A, B, V>` with open payloads and opaque `PromiseId` handles) while preserving a clean local optimization path: pre-compiled dense arena plans (`CompiledGraph` eliminating per-sweep `observes`, `BTreeSet`, and `BTreeMap` lookups), `TypeId`-bucketed edge discovery, and compile-time monomorphized zero-heap (`no_alloc`) code generation for static topologies—escaping to general `PromiseGraph<A, V>` only when dynamic runtime graphs are needed.
+ *Domain syntax and authorization policy:* Schema desugaring, declarative configuration languages, and capability/policy engines compose naturally *above* Baugr without leaking domain ontology into the domain-agnostic mathematical core.

By centering directly on concrete independent `Promise<A, B, V>` values, uniform visibility, arbitrary subjective assessments $V$, and acyclic causal spacetime, Baugr provides a minimal, auditable algebraic bedrock where autonomy, encapsulation, order independence, and causal locality are not aspirations—they are proved theorems.

#v(0.35em)
#show bibliography: set text(size: 8.6pt)
#show bibliography: set par(leading: 0.48em)
#bibliography("refs.bib", style: "ieee")
