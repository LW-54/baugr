// Baugr — A Formally Verified Algebra of Voluntary Coordination in Semantic Spacetime
// Dual-target single source of truth:
// - Print PDF:       `typst compile paper/baugr.typ paper/baugr.pdf` (or `nix build .#paper`)
// - Interactive Web: `typst compile --features html --format html paper/baugr.typ paper/paper.html` (or `nix build .#paper-html`)

#let base-url = "https://lw-54.github.io/baugr/"

#set document(
  title: "Baugr: A Formally Verified Algebra of Voluntary Coordination in Semantic Spacetime",
  author: "LW-54",
)

#set heading(numbering: "1.1")

// ============================================================================
// Dual-Target Styling (Zero-Warning Print PDF + Clean Semantic HTML)
// ============================================================================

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

// Zed One Dark palette for HTML inline SVG diagrams (harmonizes with live GPUI canvas)
#let zed-bg = rgb("#282c33")
#let zed-surface = rgb("#2e333c")
#let zed-chrome = rgb("#21252b")
#let zed-border = rgb("#3a404b")
#let zed-text = rgb("#dce0e5")
#let zed-muted = rgb("#9299a7")
#let zed-blue = rgb("#74ade8")
#let zed-green = rgb("#a1c181")
#let zed-amber = rgb("#dec184")
#let zed-red = rgb("#d07277")

#show: doc => context {
  if target() == "html" {
    doc
  } else {
    set page(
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
    set text(font: "Libertinus Serif", size: 9.8pt, lang: "en")
    set par(justify: true, leading: 0.57em)
    show heading: set block(sticky: true)
    show heading.where(level: 1): set block(above: 1.45em, below: 0.65em)
    show heading.where(level: 1): set text(size: 12.2pt, weight: "bold", fill: deep)
    show heading.where(level: 2): set block(above: 1.10em, below: 0.48em)
    show heading.where(level: 2): set text(size: 10.4pt, weight: "bold", fill: accent)
    show raw.where(block: true): it => block(
      width: 100%,
      fill: luma(248),
      stroke: (left: 2pt + accent, rest: 0.4pt + luma(220)),
      inset: (x: 8pt, y: 5pt),
      radius: 2pt,
      breakable: true,
      {
        set par(leading: 0.45em)
        text(size: 7.3pt, it)
      },
    )
    show raw.where(block: false): text.with(size: 8.6pt)
    show table.cell: it => {
      set par(justify: false, leading: 0.50em)
      it
    }
    doc
  }
}

#let pdf-space(len) = context {
  if target() != "html" {
    v(len)
  }
}

// Crisp Promise Theory labeled arrow: stretchy `\xrightarrow` in PDF, Zed-styled vector arrow in HTML.
#let promise-expr(from, polarity, label, to, inline: false) = context {
  let is-plus = polarity == "+"
  let sign-text = if is-plus { "+" } else { "−" }
  if target() == "html" {
    let cls = if is-plus { "promise-plus" } else { "promise-minus" }
    if inline {
      html.elem("span", attrs: (class: "promise-inline " + cls))[
        #html.elem("span", attrs: (class: "pa-agent"))[#from]
        #html.elem("span", attrs: (class: "pa-inline-arrow"))[#sign-text #label →]
        #html.elem("span", attrs: (class: "pa-agent"))[#to]
      ]
    } else {
      html.elem("div", attrs: (class: "promise-arrow " + cls), {
        html.elem("span", attrs: (class: "pa-agent"))[#from]
        html.elem("span", attrs: (class: "pa-shaft"), {
          html.elem("span", attrs: (class: "pa-label"))[#sign-text #label]
          html.elem("span", attrs: (class: "pa-line"))[]
        })
        html.elem("span", attrs: (class: "pa-agent"))[#to]
      })
    }
  } else {
    let col = if is-plus { greenedge } else { accent }
    let arrow = math.stretch(sym.arrow.r, size: 100% + 1.6em)
    let badge = text(fill: col, size: 8.2pt)[#sign-text #label]
    let from-el = raw(from)
    let to-el = raw(to)
    math.equation(
      block: not inline,
      $ #from-el thin attach(#arrow, t: #badge) thin #to-el $,
    )
  }
}

#let defbox(kind, label, body) = context {
  if target() == "html" {
    html.elem("div", attrs: (class: "callout callout-def"))[
      #html.elem("div", attrs: (class: "callout-title"))[#kind (#label)]
      #body
    ]
  } else {
    block(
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
  }
}

#let lawbox(num, name, body) = context {
  if target() == "html" {
    html.elem("div", attrs: (class: "callout callout-law"))[
      #html.elem("div", attrs: (class: "callout-title"))[Law #num — #name]
      #body
    ]
  } else {
    block(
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
  }
}

#let summary-box(title, body) = context {
  if target() == "html" {
    html.elem("div", attrs: (class: "callout callout-summary"))[
      #html.elem("div", attrs: (class: "callout-title"))[#title]
      #body
    ]
  } else {
    block(
      width: 100%,
      fill: softbg,
      stroke: 0.6pt + accent,
      inset: 9pt,
      radius: 3pt,
      breakable: false,
      [
        #set par(justify: false)
        #text(weight: "bold", fill: deep)[#title]
        #v(0.25em)
        #body
      ],
    )
  }
}

// Interactive step section: emits `<section data-step="NN">` in HTML and clickable PDF deep-link.
#let step-section(step, heading-text, body) = context {
  if target() == "html" {
    html.elem("section", attrs: (class: "paper-step", id: "step-" + step, "data-step": step))[
      #html.elem("div", attrs: (class: "step-eyebrow"))[
        #html.elem("span", attrs: (class: "step-badge"))[Step #step]
        #html.elem("button", attrs: (class: "step-sync-btn", type: "button", "data-step": step, "data-preset": "default"))[Show in Studio ▸]
      ]
      == #heading-text
      #body
    ]
  } else {
    [
      == #heading-text #h(1fr) #link(base-url + "#step-" + step)[#text(size: 7.9pt, weight: "regular", fill: accent)[Interactive Step #step ↗]]
      #body
    ]
  }
}

// Inline counterfactual cue ("Predict -> Test -> Discover"): button in HTML, deep-linked box in PDF.
#let try-box(step, preset, label, prompt) = context {
  if target() == "html" {
    html.elem("div", attrs: (class: "try-callout", "data-step": step, "data-preset": preset))[
      #html.elem("div", attrs: (class: "try-copy"))[
        #html.elem("span", attrs: (class: "try-kicker"))[Try it]
        #html.elem("span", attrs: (class: "try-prompt"))[#prompt]
      ]
      #html.elem("button", attrs: (class: "try-btn", type: "button", "data-step": step, "data-preset": preset))[#label ▸]
    ]
  } else {
    block(
      width: 100%,
      fill: warmbg,
      stroke: (left: 2pt + warmedge, rest: 0.4pt + rgb("#e6d5bc")),
      inset: (x: 8pt, y: 5.5pt),
      radius: 2pt,
      breakable: false,
      [
        #set par(justify: false, leading: 0.52em)
        #text(size: 8.5pt)[
          #text(weight: "bold", fill: warmedge)[Try in Studio (Step #step):] #prompt #h(0.4em) #link(base-url + "#step-" + step)[#text(weight: "bold", fill: accent)[#label ↗]]
        ]
      ],
    )
  }
}

// ============================================================================
// Title & Abstract
// ============================================================================

#context {
  if target() == "html" {
    html.elem("header", attrs: (class: "paper-header"))[
      #html.elem("h1", attrs: (class: "paper-title"))[
        Baugr: A Formally Verified Algebra of Voluntary Coordination in Semantic Spacetime
      ]
      #html.elem("p", attrs: (class: "paper-subtitle"))[
        Promise Theory, Strict $gamma(3,4)$ Causal Geometry, and Four Universal Laws · `baugr` v0.8
      ]
      #html.elem("div", attrs: (class: "paper-abstract"))[
        #html.elem("div", attrs: (class: "callout-title"))[Abstract]
        Decentralized systems—from electrical microgrids and consensus clusters to multi-tenant cloud fabrics—consist of autonomous actors that cannot coerce one another and rarely agree on a single global state. Yet most formal modeling frameworks bake in two centralizing fictions: top-down *obligation* (where an authority compels behavior) and *objective global truth* (where every component observes the same binary world).

        *Baugr* is a minimal, domain-agnostic algebra—and machine-checked formal library—of *voluntary coordination in causal spacetime*, grounded in the Promise Theory and Semantic Spacetime $gamma(3,4)$ work of Jan Bergstra and Mark Burgess. Centering directly on a concrete open-body promise type (`Promise<A, B, V>`) with algebraic polarity (`+`/`-`), separate `target` and `scope` sets, opaque superagent chambers, and arbitrary observer-local assessments $alpha : A times P -> V$, Baugr turns four core properties of decentralized engineering into *universal theorems* proved once in pure Lean 4 (27 theorems, `0 sorryAx`, zero `Mathlib`): *Non-Coercion & Target Enforcement*, *Boundary Integrity*, *Causal Locality*, and *Order Independence*. A zero-dependency `#![no_std]` Rust library mirrors the formal kernel, locked to Lean 4 via 500-case non-boolean differential testing and paired with a live interactive WebAssembly studio whose own UI operates inside the graph as an autonomous agent.
      ]
    ]
  } else {
    align(center)[
      #text(size: 16.2pt, weight: "bold", fill: deep)[
        Baugr: A Formally Verified Algebra of \
        Voluntary Coordination in Semantic Spacetime
      ]
      #v(0.45em)
      #text(size: 9.6pt, fill: luma(75))[
        Promise Theory, Strict $gamma(3,4)$ Causal Geometry, and Four Universal Laws \
        `baugr` v0.8 — #link("https://github.com/LW-54/baugr")[`github.com/LW-54/baugr`] · #link(base-url)[#text(fill: accent, weight: "medium")[Interactive Edition ↗]]
      ]
    ]
    v(0.65em)
    block(
      width: 100%,
      fill: luma(248),
      stroke: 0.5pt + luma(200),
      inset: 10pt,
      radius: 3pt,
    )[
      #align(center)[#text(weight: "bold", size: 9.5pt, fill: deep)[Abstract]]
      #v(0.3em)
      #set text(size: 9.2pt)
      Decentralized systems—from electrical microgrids and consensus clusters to multi-tenant cloud fabrics—consist of autonomous actors that cannot coerce one another and rarely agree on a single global state. Yet most formal modeling frameworks bake in two centralizing fictions: top-down *obligation* (where an authority compels behavior) and *objective global truth* (where every component observes the same binary world).

      *Baugr* is a minimal, domain-agnostic algebra—and machine-checked formal library—of *voluntary coordination in causal spacetime*, grounded in the Promise Theory and Semantic Spacetime $gamma(3,4)$ work of Jan Bergstra and Mark Burgess. Centering directly on a concrete open-body promise type (`Promise<A, B, V>`) with algebraic polarity (`+`/`-`), separate `target` and `scope` sets, opaque superagent chambers, and arbitrary observer-local assessments $alpha : A times P -> V$, Baugr turns four core properties of decentralized engineering into *universal theorems* proved once in pure Lean 4 (27 theorems, `0 sorryAx`, zero `Mathlib`): *Non-Coercion & Target Enforcement*, *Boundary Integrity*, *Causal Locality*, and *Order Independence*. A zero-dependency `#![no_std]` Rust library mirrors the formal kernel, locked to Lean 4 via 500-case non-boolean differential testing and paired with a live interactive studio whose own UI operates inside the graph as an autonomous agent.
    ]
    v(0.45em)
  }
}

// ============================================================================
// Section 1 — Motivation
// ============================================================================

= Introduction: Why Coordination Needs an Algebra of Autonomy

Modern distributed systems are rarely directed by a single omniscient controller. Power inverters decide locally whether to energize backup buses; consensus replicas vote based on the messages they individually received; sovereign tenants accept or reject service offers according to local trust; software subsystems expose clean surfaces while refactoring internals behind firm encapsulation boundaries.

When we model such systems formally, conventional tools quietly pull us toward two centralizing fictions:

+ *The Fiction of Coercion and Obligation.* Imperative orchestration, access-control scripts, and classic Assume–Guarantee contracts @benveniste2018contracts treat coordination as obligation: if an assumption holds, a component is *required* to fulfill its guarantee. In genuinely autonomous systems, however, no agent can force another agent's behavior @bergstra2008static @bergstra2014impositions. An unsolicited command—what Promise Theory calls an *imposition*—has zero causal effect unless the recipient voluntarily chooses to observe and accept it.
+ *The Fiction of Single Global Truth.* Classical logic assumes one objective world state in which every service is simply up or down. In reality, observations are *observer-local* and often *non-boolean* @burgess2026quantitative: during a feeder fault, a hospital backup bank may assess municipal mains as dead while a neighboring factory sees mains as live; in multi-tenant cloud routing, one host may assign a tenant continuous trust $0.35$ while another assigns $0.95$.

One could try to encode autonomy, subjective observers, and encapsulation walls inside an unrestricted rule language such as raw Datalog. That works one model at a time, but forfeits the deepest value of a formal calculus: *structural guarantees*. In an unrestricted rule language, nothing prevents a stray rule from piercing an abstraction boundary, reacting to an out-of-scope imposition, or smuggling in a hidden global dependency—forcing every new system to be re-audited from scratch.

== Baugr's Thesis and the Four Universal Laws

Baugr takes the opposite stance. Rather than inventing a heavy custom DSL or centralizing domain matching inside a global trait, Baugr reduces voluntary coordination to *concrete independent promises* coupled by a canonical functor $Phi$ to *strict Semantic Spacetime* $gamma(3,4)$ @burgess2025sst—Burgess's typed graph family with *3* ontological node kinds (_Events_, _Things_, _Concepts_) and *4* signed link axes (_Near_, _LeadsTo_, _Contains_, _Expresses_). Every primitive traces directly to seven primary papers of Bergstra and Burgess @bergstra2008static @bergstra2014impositions @burgess2014spacetimes1 @burgess2015spacetimes2 @burgess2016spacetimes3 @burgess2025sst @burgess2026quantitative.

Because every observation passes through one uniform visibility rule and causal edges form a strict acyclic DAG in spacetime (zero closed timelike curves), *four universal laws* hold automatically for *every* `PromiseGraph`, *every* open payload type $B$, and *every* assessment space $V$—with zero per-model proof effort:

#summary-box("The Four Universal Laws of Baugr")[
  + *Non-Coercion & Target Enforcement (Autonomy):* External same-polarity impositions (`+` vs. `+`), out-of-scope announcements, and promises lacking mutual targeting (`scope \ target` hijacks or unsolicited impositions) are unconditionally inert—even if `observes` returns `true`—for any $B$ and $V$.
  + *Boundary Integrity (Event-Horizon Vertex Cut):* An opaque superagent forms a hermetic event horizon: no observation or `+LeadsTo` causal edge can cross its wall (outward or inward, even from an enclosing parent), and every causal path across it must pass through an explicit surface promise.
  + *Causal Locality (Light-Cone Containment):* No observer-local assessment perturbation outside a promise's reverse causal light cone $J^-_Phi (pi)$ can change $pi$'s resolved body—for arbitrary evaluation logic and arbitrary assessment type $V$.
  + *Order Independence & Acyclicity (Canonicality):* Every valid causal stratification evaluates in a single topological pass to the exact same canonical fixed point, and admits zero closed timelike curves in $Phi(cal(G))$.
]

*How to read this paper:* Rather than starting with abstract axioms, §2 builds the entire calculus *one atom at a time* (Steps `01`–`08`), moving from a single agent and a single promise up to a complete multi-bank hospital microgrid and an opaque consensus cluster. In the Interactive Edition, each numbered step synchronizes directly with a live WebAssembly studio running the real `baugr` engine—so you can test every failure mode yourself before reading the formal definitions (§3–§4) and machine-checked proofs (§5).

// ============================================================================
// Section 2 — Progressive Atomic-to-Composite Walkthrough (Steps 01–08)
// ============================================================================

= Building Voluntary Coordination From Atoms

Every principle in Baugr solves a concrete failure mode of decentralized systems. Below we introduce the primitives one by one—starting with a single promise and adding exactly one idea per step.

#step-section("01", "One Agent, One Promise")[
  The irreducible atom of Promise Theory is an autonomous agent making a voluntary statement about *its own* behavior @bergstra2008static. Imagine a single generator agent `Alice` that publishes one unconditional offer providing *230~V AC at 500~W* to `Bob`:
  #promise-expr("Alice", "+", "230 V, 500 W AC", "Bob")
  Here `Alice` is the *promiser*, `+` (`Polarity::Plus`) marks an *offer*, `target = {Bob}` names who may act on it, and the payload body is a concrete typed value (`AcPower { voltage: 230, watts: 500 }`). Crucially, `Alice` is *not* commanding `Bob` to draw 500~W; `Alice` is solely declaring what `Alice` herself intends to supply. Even in this tiny graph—literally *one promise*—the canonical Semantic Spacetime projection already separates the enduring agents (*Things*), the promise realization (*Event*), and the declared intent (*Concept*).

  #try-box("01", "default", "Explore Step 01", "Start with a 1-promise graph. Toggle Alice's +230V (500W) offer on and off, and open Inspect to see the minimal γ(3,4) projection.")
]

#step-section("02", "Imposition Fails: Why + Needs −")[
  Now ask a deceptively simple question: if `Alice` emits `+230V, 500W AC` targeting `Bob`, how much power does `Bob` draw?

  In an obligation-based model, the answer would be 500~W. In Promise Theory, the answer is *0~W*. Pushing a `+` offer at another agent without consent is merely an *imposition* @bergstra2014impositions: `Bob` is autonomous, so `Alice`'s 500~W offer has zero causal effect on `Bob` until `Bob` voluntarily declares a matching *acceptance* promise of opposite polarity (`Polarity::Minus`, written `-`) mutually targeting `Alice` to draw up to 500~W at 230~V:
  #promise-expr("Bob", "-", "accept 230 V (≤ 500 W)", "Alice")
  Only when opposite polarities (`+` and `-`) mutually address one another does Baugr's kernel admit a *bilateral binding* (500~W drawn, creating one `+LeadsTo` causal edge in $gamma(3,4)$). Notice the symmetry: neither `Alice` nor `Bob` can unilaterally force the other into a dependency.

  #try-box("02", "unaccepted", "Test Imposition Failure", "Alice pushes +230V (500W) at Bob, yet Bob draws 0W. Toggle Bob's voluntary (−) acceptance to watch the bilateral binding snap to 500W.")
]

#step-section("03", "The Twist: This Interface Is Just Another Agent")[
  Once you internalize bilateral autonomy, an unexpected architectural consequence appears: *even a human operator's control console is not above the laws of the graph*.

  In Baugr's interactive studio, the UI itself runs as an ordinary peer agent—`Agent::UiConsole`—built as its own standalone `PromiseGraph` and composed into the site via `PromiseGraph::merge`. When you ask `Hospital` to shed load from 1000~W down to 600~W, the UI does not mutate Hospital state directly; it merely emits a voluntary offer:
  #promise-expr("UiConsole", "+", "shed_hospital (600 W)", "Hospital")
  Until `Hospital` voluntarily publishes a matching `-accept_ui` promise targeting `UiConsole`, clicking the button in the UI produces *zero effect*—demonstrating Law I-c directly on the interface itself! Once `Hospital` consents, it drops to 600~W, automatically freeing 200~W downstream for `Clinic` (600~W $arrow.r$ 800~W) and dropping `Aux` residual draw to 0~W.

  #try-box("03", "unaccepted", "Try Command vs. Consent", "Click \"Offer +shed(600W)\" on UiConsole and watch Hospital ignore the UI (1000W). Then enable Hospital's voluntary (−) consent.")
]

#step-section("04", "Subjective Reality: Observer-Local Assessments α")[
  Classical specifications assume one shared boolean truth ("mains is up" or "mains is down"). Distributed physics disagrees. Suppose utility `Mains` makes a single unconditional offer `+Mains(230V, 5000W)` targeting `BankEast`, `Hospital`, and a neighboring `Factory`. A transformer fault severs the Hospital's feeder while the Factory's feeder remains energized.

  Baugr models this without splitting `Mains` into artificial global states: every promise evaluation runs strictly under its own promiser's *subjective assessment function* $alpha("observer", "promise") in V$ @burgess2026quantitative. On the severed feeder, `Hospital` and `BankEast` assess `Mains` as broken ($alpha = bot$, drawing 0~W from mains and sensing `OUTAGE`), while `Factory` assesses the *exact same* `Mains` promise as kept ($alpha = top$) and continues drawing 1500~W. Moreover, $V$ is completely generic—it can be booleans (`bool`), continuous trust scores (`f32` $in [0, 1]$, as in `examples/tenancy.rs`), or multi-valued health lattices.

  #try-box("04", "split", "Compare Local Realities", "Mains offers one +5000W promise, yet Hospital's feeder reads OUTAGE (0W) while Factory draws 1500W. Flip either local breaker independently.")
]

#step-section("05", "Conditional Promises (+b | −c) and Complete Information")[
  Now let `BankEast` rescue `Hospital` during that mains outage: how does an autonomous provider condition an outgoing `+` offer (`+grant_hospital`, 1000~W) on something it senses from an external peer (`Mains`)?

  Because Law I forbids a `+` promise from depending directly on another agent's `+` promise, `BankEast` obeys Burgess's *Conditional Promise Law* (`+b | -c`) @burgess2014spacetimes1 @burgess2026quantitative:
  + First, `BankEast` declares an explicit `-sense_mains` acceptance targeting `Mains`.
  + Second, `BankEast` conditions its own `+grant_hospital` offer on its *own* `-sense_mains` promise (allowed by same-agent `inBoundary` self-reliance).

  This immediately raises a subtle reliability question identified by Burgess (@burgess2015spacetimes2, Def. L475): what if `BankEast` keeps `-sense_mains` hidden from `Hospital`? Then `Hospital` relies on `+grant_hospital` without being able to observe the condition governing it—*incomplete information*. Baugr's static analyzer `PromiseGraph::lint()` detects this automatically as `Diagnostic::IncompleteInformation` before any scenario is executed.

  #try-box("05", "bug", "Break Complete Information", "Hide −sense_mains from Hospital's visibility scope and watch graph.lint() flag IncompleteInformation immediately.")
]

#step-section("06", "Superagents, Opaque Event Horizons, and Emergence")[
  Real architectures scale through encapsulation. `BankEast` is not an atomic leaf: it is a *superagent* spatially containing three interior 48~V DC lithium cells (`EastCell1`, `EastCell2`, `EastCell3`, each 800~W) @burgess2015spacetimes2. Marking `BankEast` *opaque* seals its interior behind a hard event horizon:
  - Interior cells freely supply `+48V DC` to their enclosing surface `BankEast`, from which `BankEast`'s surface `+230V AC` grants *emerge* irreducibly when at least 2 healthy cells are present (Burgess Lemma L1975).
  - Neither `UiConsole` nor `Hospital` can observe or bind directly across the sealed wall: `UiConsole` is blind to `EastCell1..3`, and an illicit 48~V tap from `Hospital` straight into `EastCell1` is mechanically blocked (0~W) and flagged by `lint()` as `TargetBehindOpaqueWall`.
  - Only an explicit out-of-band *coarse-graining directory* (`directory_of(&graph, &BankEast)`) can X-ray the interior for debugging without breaking runtime visibility.

  #try-box("06", "sealed", "Probe the Opaque Wall", "With BankEast sealed, both UiConsole and Hospital's 48V tap are blocked. Open the wall lock to watch both visibility and piercing (500W) break through.")

  The exact same opaque-chamber mechanism governs distributed consensus. In `examples/raft.rs` (@fig-opaque), an opaque superagent `cluster` seals three replicas $\{n_1, n_2, n_3\}$: no single replica promises fault-tolerant durability, yet `cluster`'s surface `+durable` counts healthy interior replicas ($>= 2$ of $3$) directly in plain host Rust, absorbing $n_1$'s failure silently while blocking external `app` from piercing the wall to $n_1$.

  #figure(
    kind: image,
    supplement: [Figure],
    context {
      let is-h = target() == "html"
      let bg = if is-h { zed-bg } else { white }
      let frame-stroke = if is-h { 0.8pt + zed-border } else { 0.5pt + luma(195) }
      let box-bg = if is-h { zed-surface } else { softbg }
      let box-stroke = if is-h { zed-blue } else { accent }
      let txt = if is-h { zed-text } else { black }
      let ok-bg = if is-h { rgb("#263529") } else { greenbg }
      let ok-edge = if is-h { zed-green } else { greenedge }
      let err-bg = if is-h { rgb("#39272b") } else { rosebg }
      let err-edge = if is-h { zed-red } else { roseedge }
      let warn-bg = if is-h { rgb("#383126") } else { warmbg }
      let warn-edge = if is-h { zed-amber } else { warmedge }
      let ext-bg = if is-h { zed-chrome } else { luma(248) }
      let ext-edge = if is-h { zed-border } else { luma(140) }

      let diagram = block(
        width: if is-h { 460pt } else { 100% },
        inset: 9pt,
        stroke: frame-stroke,
        radius: 4pt,
        fill: bg,
      )[
        #set par(justify: false)
        #set text(size: 8.3pt, fill: txt)
        #grid(
          columns: (1.55fr, auto, 1.0fr),
          align: center + horizon,
          gutter: 8pt,
          block(
            width: 100%,
            fill: box-bg,
            stroke: (paint: box-stroke, thickness: 1.4pt, dash: "dashed"),
            inset: 8pt,
            radius: 4pt,
          )[
            #align(left)[#text(weight: "bold", fill: box-stroke)[Opaque Superagent `cluster` (Event Horizon)]]
            #v(4pt)
            #grid(
              columns: (1fr, 1fr, 1fr),
              gutter: 5pt,
              block(width: 100%, fill: err-bg, stroke: 0.7pt + err-edge, inset: 5pt, radius: 2pt)[
                *`n1`* (failed)\
                $alpha = bot$
              ],
              block(width: 100%, fill: ok-bg, stroke: 0.7pt + ok-edge, inset: 5pt, radius: 2pt)[
                *`n2`* (kept)\
                $alpha = top$
              ],
              block(width: 100%, fill: ok-bg, stroke: 0.7pt + ok-edge, inset: 5pt, radius: 2pt)[
                *`n3`* (kept)\
                $alpha = top$
              ],
            )
            #v(5pt)
            #block(width: 100%, fill: bg, stroke: 0.8pt + ok-edge, inset: 5pt, radius: 2pt)[
              *Emergent Surface Offer* `+durable` (`Polarity::Plus`)\
              `eval(obs)`: count kept replicas #text(fill: ok-edge, weight: "bold")[$arrow.r$ `Some(Durable)` ($2 >= 2$)]
            ]
          ],
          stack(
            spacing: 9pt,
            align(center)[
              #text(size: 7.8pt, fill: err-edge, weight: "bold")[observing `n1`]\
              #text(size: 9.5pt, fill: err-edge, weight: "bold")[$arrow.r.not$ BLOCKED]
            ],
            align(center)[
              #text(size: 7.8pt, fill: ok-edge, weight: "bold")[surface `+durable`]\
              #text(size: 9.5pt, fill: ok-edge, weight: "bold")[$arrow.l.r$ VISIBLE]
            ],
          ),
          stack(
            spacing: 8pt,
            block(width: 100%, fill: ext-bg, stroke: 0.7pt + ext-edge, inset: 6pt, radius: 2pt)[
              *External `app`*\
              `-use_durable` (binds surface)\
              `-pierce_n1` (wall blocks `canObserve`)
            ],
            block(width: 100%, fill: warn-bg, stroke: 0.6pt + warn-edge, inset: 6pt, radius: 2pt)[
              *Unrelated `metrics`*\
              Outside $J^-_Phi ("app:ready")$\
              (provably isolated)
            ],
          ),
        )
      ]
      if is-h {
        html.elem("div", attrs: (class: "diagram-svg"))[#html.frame(diagram)]
      } else {
        diagram
      }
    },
    caption: [An opaque superagent (`examples/raft.rs`). Interior replicas `{n1, n2, n3}` coordinate behind a sealed event horizon; the emergent surface `+durable` computes its 2-of-3 quorum directly in `eval` while `canObserve` blocks external piercing of `n1`.],
  ) <fig-opaque>
]

#step-section("07", "Target vs. Scope: Witnesses Without Hijacking")[
  Visibility and agency are distinct concepts @bergstra2008static @bergstra2014impositions:
  - *`target`* names *who may bind and act* on a promise.
  - *`scope`* ($sigma$) names *who may passively observe and assess* it.

  Place a passive `SiteAuditor` in `scope \ target` of `BankEast`'s grants (`target = {Hospital}`, `scope = {Hospital, SiteAuditor}`). Now two seemingly contradictory requirements hold simultaneously: `SiteAuditor` passively witnesses every watt allocated (`can_observe == true`), yet if `SiteAuditor` attempts to hijack Hospital's grant by emitting `-draw_power` targeting `BankEast`, Baugr's kernel blocks the dependency mechanically (`0 W`, Law I-d)! Conversely, removing `UiConsole` from `BankEast`'s visibility `scope` blinds the dashboard completely without disturbing a single watt delivered to `Hospital`.

  #try-box("07", "blind-ui", "Separate Observation From Action", "Watch SiteAuditor witness grants while its hijack stays at 0W, then remove UiConsole from BankEast's scope without disrupting Hospital power.")
]

#step-section("08", "Full Composition: The Emergent Hospital Microgrid")[
  Now compose all seven atoms into one complete decentralized site (`examples/microgrid.rs`) using `PromiseGraph::merge`: municipal `Mains` (230~V, 5000~W), secondary `Aux` (230~V, 500~W), two independent opaque battery banks (`BankEast` with three 48~V cells and `BankWest` with one 48~V cell), competing loads (`Hospital` P1 1000~W, `Clinic` P2 800~W, `Lab` P3 500~W, and a 12~V `DcSensor` P0), `Factory`, `SiteAuditor`, and `UiConsole`.

  Without any central orchestrator, rich system-level adaptation emerges purely from local promises:
  - *Voltage-aware $N$-priority allocation:* During a `Mains` outage, `BankEast` collects all compatible 230~V requests via `-recv_reqs` (ignoring the 12~V sensor despite priority 0!) and allocates remaining healthy cell wattage in priority order via `wanted.min(remaining)`.
  - *Healthy 2/3 backup (1600~W):* `Hospital` draws 1000~W, `Clinic` draws the 600~W remainder and pulls its exact 200~W shortfall from `Aux` (`-draw_residual_aux`), while `Lab` receives 0~W from `BankEast` yet independently draws 500~W from `BankWest`.
  - *Degraded 800~W crisis (2 × 400~W cells):* Even Priority 1 (`Hospital`) is never promised more than physically exists—it receives a partial 800~W offer—while a strict `Clinic` (min 800~W, bound to `UiConsole`) refuses under-wattage power and autonomously fires its 800~W local 230~V `+LocalDiesel` generator!

  #try-box("08", "degraded", "Run Degraded 800W Failover", "Watch P1 receive a partial 800W grant, strict Clinic fire 800W local Diesel, Lab hop to Bank West, and the 12V P0 sensor be ignored.")
]

Every mathematical definition in §§3–4 exists solely to make behaviors like Steps `01`–`08` exact, composable, and universally guaranteed across *any* domain.

// ============================================================================
// Section 3 — Formal Promise Algebra
// ============================================================================

= The Formal Promise Algebra

Let $A$ be a finite set of autonomous *agents*, $P$ a finite set of *promises*, $B$ an open payload universe, and $V$ an arbitrary *subjective assessment* type. A *Promise Graph* $cal(G)$ @bergstra2008static equips a set of promises $P$ with spatial containment and opaque boundaries over $A$.

== Concrete Promises, Polarity, and Plain-Set `target` & `scope`

Every promise $pi in P$ carries:
+ Its autonomous *promiser* $"promiser"(pi) in A$.
+ Its *algebraic polarity* $"polarity"(pi) in \{+, -\}$ (`Polarity::Plus` / `Polarity::Minus`) @bergstra2014impositions: `+` offers a behavior or proposal, while `-` voluntarily accepts or relies on one.
+ Its *target set* $"target"(pi) subset.eq A$—the plain set of agents addressed by $pi$ (who may bind/act on it).
+ Its *visibility scope* $"scope"(pi) subset.eq A$—the plain set of agents permitted to observe $pi$.

Representing both `target` and `scope` directly as plain finite sets (`BTreeSet<A>`) eliminates sentinel wrapper enums and lets practitioners compose scopes via ordinary set operations. Every promiser automatically observes its own promises @bergstra2014impositions:
$ "inScope"(pi, x) quad <=> quad (x = "promiser"(pi)) or (x in "scope"(pi)). $

*Why no monolithic `BodyAlgebra` or `PromiseKind` enum?* Earlier formulations centralized matching inside a global `overlap(o, u) -> Option<M>` trait. In practice, compatibility is *local to each autonomous promise*: a `230 V` inverter filters `48 V` cells and `230 V` requests, a cloud tenant checks a continuous trust threshold $alpha >= 0.80$ alongside protocol versions, and a silent auditor observes grants without binding any acceptance. Centering directly on concrete `Promise<A, B, V>` values lets every promise carry its own Rust struct `B` while the kernel enforces autonomy and boundaries uniformly.

== Spatial Containment and Opaque Chambers

Agents group spatially into recursive *superagents* @burgess2015spacetimes2 (§3.3–3.7). A *containment forest* $cal(C) = ("parent", "isOpaque")$ assigns each agent at most one containing superagent—rejecting self-containment, cycles, and conflicting reparenting by construction—and marks each superagent either *transparent* or *opaque*. We deliberately term this relation *containment* rather than "hierarchy": spatial inclusion confers zero command authority.

Write $s #splus a$ if $s$ is a strict containing ancestor of $a$ in $cal(C)$, and $s prec.eq a$ if $a = s$ or $s #splus a$.

#defbox("Definition 1", [Non-Piercing Opaque Wall and Opaque Chambers])[
  Two agents $a, b in A$ respect every opaque boundary in $cal(C)$, written $"noOpaqueWall"(cal(C), a, b)$, iff for every $s in A$ with $"isOpaque"(s) = top$:
  $ (s #splus a => s prec.eq b) quad and quad (s #splus b => s prec.eq a). $
  Define $"chamber"(x) in "Option"(A)$ as the nearest strict opaque ancestor of $x$ (or `none` at top level). On any acyclic containment forest, we prove in Lean 4 (`noOpaqueWall_iff_sameChamberOrBorder`) the exact $O(1)$ equivalence:
  $ "noOpaqueWall"(cal(C), a, b) quad <=> quad "chamber"(a) = "chamber"(b) or "chamber"(a) = "some"(b) or "chamber"(b) = "some"(a). $
]

Opaque superagents thus partition the containment forest into nested Russian-doll *chambers*: interior agents coordinate freely with one another and with their chamber's surface, while no observation can cross the wall—even from an enclosing grandparent superagent above it.

== Epistemic Visibility, Bilateral Promise Law, and Generic Assessments $alpha$

Separating passive observation (`scope`) from causal agency (`target` + `Polarity`) yields two crisp rules:

+ *Uniform epistemic visibility (`canObserve`):* Agent $"obs"$ may observe and subjectively assess promise $d$ ($alpha("obs", d) in V$) iff $"obs"$ is in $d$'s `scope` and no opaque wall separates them:
  $ "canObserve"(cal(G), "obs", d) quad <=> quad "inScope"(d, "obs") and "noOpaqueWall"(cal(C), "obs", "promiser"(d)). $
+ *Bilateral Promise Law (`canDepend`):* Letting $a = "promiser"(p)$ and $b = "promiser"(d)$, promise $p$ may causally depend on $d != p$ iff $d$ is visible to $a$ (`canObserve`) *and* either:
  - *Containment boundary (`inBoundary`)*: $a = b$ (self-reliance or conditional reliance via $a$'s own `-` promise—realizing `+b | -c`) or $a #splus b$ (superagent emergence @burgess2015spacetimes2, Lemma L1975); or
  - *Bilateral opposite-polarity binding (`bilateralBinding`)*: $"polarity"(p) != "polarity"(d) and a in "target"(d) and b in "target"(p)$.
  $ "canDepend"(cal(G), p, d) quad <=> quad d != p and "canObserve"(cal(G), a, d) and ("inBoundary"(cal(G), a, b) or "bilateralBinding"(cal(G), p, d)). $

Each promise $p in P$ then provides two pure local functions:
+ *Voluntary filter* $"observes"(p, d) in \{bot, top\}$ narrowing admissible dependencies (typically just `other.body_is::<T>()` or `other.is(handle)`):
  $ "deps"(cal(G), p) = [thin d in P mid(|) "canDepend"(cal(G), p, d) and "observes"(p, d) thin]. $
+ *Pure local evaluation* $"eval"(p, "obs") -> "Option"(B)$ mapping the triples $(d, S(d), alpha("promiser"(p), d))$ for $d in "deps"(cal(G), p)$ to `some(b)` (active) or `none` (inactive).

Because the kernel never constrains $V$ to booleans, every Lean 4 theorem holds universally over booleans, continuous trust (`f32` $in [0, 1]$), integer tiers (`usize`), or multi-valued logics @burgess2026quantitative.

== Pure Acyclic Causal Stratification (F1) and `lint()`

Supporting arbitrary cyclic promise dependencies over arbitrary host functions would require proving monotonicity for every user function—imposing an embedded monotone DSL. Yet in Semantic Spacetime $gamma(3,4)$, `+LeadsTo` edges represent *timelike causal precedence between Events*: a promise-level cycle is a *closed timelike curve*. Meanwhile, realistic bidirectional agent protocols (`A:+net` $arrow.r$ `B:-use_net` $arrow.r$ `B:+dns` $arrow.r$ `A:-use_dns` $arrow.r$ `A:+tls`) are *already completely acyclic at the promise level*.

Baugr therefore adopts *pure acyclic causal stratification (F1)*: a rank assignment $"rank" : P -> NN$ is valid iff every causal dependency sits strictly in a lower stratum:
$ "ValidStratification"(cal(G), "rank") quad <=> quad forall p in P, thin forall d in "deps"(cal(G), p), quad "rank"(d) < "rank"(p). $
Kahn's topological sort computes minimal strata deterministically (returning `CycleError` on any promise-level cycle), and `evalGraph` resolves strata $0, 1, dots, M$ in a single $O(|P| + |E|)$ pass—zero fixed-point iteration and zero monotonicity restrictions on $B$ or $V$.

Before resolution, `PromiseGraph::lint()` reports four static structural hazards without restricting expressivity: `TargetOutsideScope`, `TargetBehindOpaqueWall`, `UnknownAgent`, and `IncompleteInformation` @burgess2015spacetimes2.

// ============================================================================
// Section 4 — Semantic Spacetime γ(3,4) & Step 09
// ============================================================================

= The Geometry of Semantic Spacetime $gamma(3,4)$

Operational evaluation answers *which* promises activate under a snapshot $alpha$. Now we turn to *causal geometry*—mapping every `PromiseGraph` into Burgess's Semantic Spacetime $gamma(3,4)$ @burgess2016spacetimes3 @burgess2025sst.

== Three Node Kinds and Four Signed Axes

Every entity in $gamma(3,4)$ belongs to one of *three disjoint ontological kinds*:
- *Event* ($e$): ephemeral, timelike promise realization (a power grant, a failover decision, a lease acceptance).
- *Thing* ($t$): enduring, spacelike carrier of agency (a battery cell, a bank superagent, a server, a tenant).
- *Concept* ($c$): persistent, unrealized attribute, type, or intent (a voltage contract, a durability SLA).

Nodes connect along *four irreducible signed link axes*:
+ *Near* ($0$, symmetric): proximity or similarity ($N$).
+ *LeadsTo / Follows* ($plus.minus 1$): temporal or causal precedence ($+L$ forward, $-L$ backward).
+ *Contains / ContainedBy* ($plus.minus 2$): spatial containment or membership ($+C$, $-C$).
+ *Expresses / ExpressedBy* ($plus.minus 3$): attribution of a property or intent ($+E$, $-E$).

Baugr enforces Burgess's *strict* $gamma(3,4)$ admissibility matrix (@tab-gamma34), with negative links defined by exact antisymmetry $"allowed"(u, r, v) = "allowed"(v, r^(-1), u)$.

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
  caption: [Strict $gamma(3,4)$ admissibility matrix for positive links @burgess2025sst. Inverse links obey exact antisymmetry. Notice `+LeadsTo` is permitted *only* between Events ($e -> e$).],
) <tab-gamma34>

This discipline guarantees dual-link symmetry (storing $+r$ or $-r$ induces identical reachability), transitive closure on every positive axis, Couch/Burgess semantic inference (`Contains ; Expresses` $subset.eq$ `Expresses`, `Near ; Expresses` $subset.eq$ `Expresses`), kind-filtered causal `sources`/`sinks`, and kind-homogeneous quotient coarse-graining $bold(G)$ (`coarse_grain`) preserving $gamma(3,4)$ well-formedness.

#step-section("09", "The Canonical Functor Φ and Causal Light Cones (J⁻ / J⁺)")[
  Because *only Events can lead to Events* (@tab-gamma34; @burgess2025sst Appendix A), mapping each *agent* to a *Thing*, each *promise* to an *Event*, and each promise's *intent* to a *Concept* turns any `PromiseGraph` into a strict acyclic $gamma(3,4)$ causal graph:

  #defbox("Definition 2", [Canonical Projection Functor $Phi : "PromiseGraph" -> gamma(3,4)$])[
    Given a `PromiseGraph` $cal(G)$, $Phi(cal(G))$ has nodes $"Agent"(a) : t$, $"Promise"(p) : e$, and $"Intent"(p) : c$, with four well-formed link families:
    + *Superagent containment* (`t +C t`): $"Agent"(s) arrow.r^(+C) "Agent"(c)$ whenever $s = "parent"(c)$.
    + *Promise participation* (`e +C t`): $"Promise"(p) arrow.r^(+C) "Agent"("promiser"(p))$.
    + *Intent expression* (`t, e +E c`): both promiser and promise express $"Intent"(p)$.
    + *Causal precedence* (`e +L e`): $"Promise"(d) arrow.r^(+L) "Promise"(p)$ for every $d in "deps"(cal(G), p)$.
  ]

  Every promise $pi$ then acquires two geometric light cones in $Phi(cal(G))$:
  - Its *reverse causal light cone* $J^-_Phi (pi)$: every promise event that can reach $pi$ along $+L$ (its exact *causal ancestry*).
  - Its *forward causal light cone* $J^+_Phi (pi)$: every promise event reachable from $pi$ along $+L$ (its exact *blast radius*).

  @fig-microgrid shows this functor acting on the Hospital Microgrid from Step `08`: `BankWest`, `Factory`, and `SiteAuditor` sit cleanly *outside* $J^-_Phi ("clinic:aux")$—so by Law III, perturbing them can never alter `clinic:aux`'s `200 W` residual draw.

  #try-box("09", "clinic-aux", "Explore Causal Light Cones", "Select any promise to highlight its causes in J⁻ (amber) and effects in J⁺ (lavender), then flip dimmed WestCell1 or Factory to verify Law III live.")

  #figure(
    kind: image,
    supplement: [Figure],
    context {
      let is-h = target() == "html"
      let bg = if is-h { zed-bg } else { white }
      let frame-stroke = if is-h { 0.8pt + zed-border } else { 0.5pt + luma(195) }
      let box-bg = if is-h { zed-surface } else { softbg }
      let left-bg = if is-h { zed-chrome } else { luma(249) }
      let box-stroke = if is-h { zed-blue } else { accent }
      let head-col = if is-h { zed-text } else { deep }
      let txt = if is-h { zed-text } else { black }
      let muted = if is-h { zed-muted } else { luma(80) }
      let ok-bg = if is-h { rgb("#263529") } else { greenbg }
      let ok-edge = if is-h { zed-green } else { greenedge }
      let warn-bg = if is-h { rgb("#383126") } else { warmbg }
      let warn-edge = if is-h { zed-amber } else { warmedge }

      let diagram = block(
        width: if is-h { 460pt } else { 100% },
        inset: 9pt,
        stroke: frame-stroke,
        radius: 4pt,
        fill: bg,
      )[
        #set par(justify: false)
        #set text(size: 8.0pt, fill: txt)
        #grid(
          columns: (0.92fr, auto, 1.50fr),
          align: center + horizon,
          gutter: 6pt,
          block(
            width: 100%,
            fill: left-bg,
            stroke: 0.6pt + (if is-h { zed-border } else { luma(170) }),
            inset: 7pt,
            radius: 3pt,
          )[
            #align(left)[#text(weight: "bold", fill: head-col)[Promise Graph $cal(G)$]]
            #v(5pt)
            #block(width: 100%, fill: bg, stroke: 0.6pt + box-stroke, inset: 4.5pt, radius: 2pt)[
              *`mains`* (`+230V, 5kW`) & *`aux`* (`+230V, 500W`)
            ]
            #v(4pt)
            #text(size: 7.4pt, fill: muted)[uniform `canObserve` + `canDepend`]
            #v(4pt)
            #block(width: 100%, fill: bg, stroke: 0.6pt + box-stroke, inset: 4.5pt, radius: 2pt)[
              *`bank_east`* (opaque, `48V` cells)\
              `-sense`, `-recv` $arrow.r$ `+PriorityGrant`
            ]
            #v(4pt)
            #grid(
              columns: (1fr, 1fr),
              gutter: 5pt,
              block(width: 100%, fill: ok-bg, stroke: 0.6pt + ok-edge, inset: 4.5pt, radius: 2pt)[
                *`clinic`*\
                #text(size: 7.1pt)[`+Req`, `-Draw`,\ `-ResidualAux`]
              ],
              block(width: 100%, fill: warn-bg, stroke: 0.6pt + warn-edge, inset: 4.5pt, radius: 2pt)[
                *`bank_west` & `auditor`*\
                independent bank;\
                silent witness
              ],
            )
          ],
          align(center)[
            #text(size: 10pt, weight: "bold", fill: box-stroke)[$Phi$]\
            #text(size: 13pt, weight: "bold", fill: box-stroke)[$arrow.r$]
          ],
          block(
            width: 100%,
            fill: bg,
            stroke: 0.6pt + box-stroke,
            inset: 7pt,
            radius: 3pt,
          )[
            #align(left)[#text(weight: "bold", fill: head-col)[Semantic Spacetime $Phi(cal(G)) in gamma(3,4)$]]
            #v(4pt)
            #block(width: 100%, fill: box-bg, stroke: 0.5pt + (if is-h { zed-border } else { luma(185) }), inset: 4.5pt, radius: 2pt)[
              #align(left)[*Things ($t$)*: `mains`, `aux`, `bank_east` ($arrow.r^(+C)$ `cells`), `clinic`, `bank_west`, `auditor`]
            ]
            #v(4pt)
            #grid(
              columns: (1.88fr, 0.72fr),
              gutter: 5pt,
              block(
                width: 100%,
                fill: ok-bg,
                stroke: (paint: ok-edge, thickness: 1.0pt, dash: "dashed"),
                inset: 4.5pt,
                radius: 3pt,
              )[
                #align(left)[#text(size: 7.2pt, weight: "bold", fill: ok-edge)[Events ($e$) inside $J^-_Phi ("clinic:aux")$]]
                #v(3pt)
                #text(size: 7.1pt)[`mains`, `cells`, `reqs` $arrow.r$ `east:grant`]\
                #text(size: 7.1pt)[`east:grant` $arrow.r$ `clinic:draw`]\
                #text(size: 7.1pt)[`clinic:draw`, `aux:power` $arrow.r$ *`clinic:aux`*]
              ],
              block(
                width: 100%,
                fill: warn-bg,
                stroke: 0.6pt + warn-edge,
                inset: 4.5pt,
                radius: 3pt,
              )[
                #align(left)[#text(size: 7.2pt, weight: "bold", fill: warn-edge)[Outside $J^-$]]
                #v(3pt)
                #text(size: 6.9pt)[`bank_west:*`]\
                #text(size: 6.9pt)[`factory:*`]\
                #text(size: 6.8pt, fill: muted)[no $+L$ path]
              ],
            )
            #v(4pt)
            #block(width: 100%, fill: left-bg, stroke: 0.5pt + (if is-h { zed-border } else { luma(185) }), inset: 4.5pt, radius: 2pt)[
              #align(left)[*Concepts ($c$)*: Intent of each promise #h(1fr) _($t, e arrow.r^(+E) c$)_]
            ]
          ],
        )
      ]
      if is-h {
        html.elem("div", attrs: (class: "diagram-svg"))[#html.frame(diagram)]
      } else {
        diagram
      }
    },
    caption: [Canonical projection $Phi$ of the Hospital Microgrid into strict Semantic Spacetime $gamma(3,4)$. Law III guarantees that any perturbation to `bank_west`, `factory`, or `site_auditor` (outside $J^-$) leaves `clinic:aux` strictly invariant.],
  ) <fig-microgrid>
]

// ============================================================================
// Section 5 — The Four Universal Laws (Machine-Checked in Lean 4)
// ============================================================================

= The Four Universal Laws (Machine-Checked in Lean 4)

We now state the four universal laws holding for *every* `PromiseGraph` expressible in Baugr—for *any* payload type $B$ and *any* assessment space $V$—and catalog all *27 audited theorems* proved in pure Lean 4 (zero `Mathlib`, zero `sorryAx`).

== Law I — Non-Coercion, Polarity, and Bilateral Target Enforcement

#lawbox("I", [Non-Coercion & Target Enforcement (`autonomy_unobserved_promise_inert`, `autonomy_out_of_scope_inert`, `autonomy_unaccepted_offer_inert`, `autonomy_untargeted_imposition_inert`)])[
  Let $cal(G)$ be any `PromiseGraph`, $alpha : A times P -> V$ any assessment, and $S : P -> "Option"(B)$ any state. Extend $cal(G)$ with any new promise $pi_"new"$ (`extendPromise g p_new`). Even if $"observes"(pi, -)$ were identically `true`:
  + *Scope autonomy:* If $"promiser"(pi) != "promiser"(pi_"new")$ and $"promiser"(pi) in.not "scope"(pi_"new")$, then $pi_"new"$ is inert on $pi$ (`autonomy_out_of_scope_inert`).
  + *True non-coercion & Conditional Promise Law:* If $pi_"new"$ comes from outside $"promiser"(pi)$'s containment boundary (`inBoundary = false`) and has the *same polarity* as $pi$ (e.g., an external `+` imposition vs. any `+` promise of $"promiser"(pi)$), then $pi_"new"$ is unconditionally inert on $pi$—even in full `scope` and targeting $"promiser"(pi)$ (`autonomy_unaccepted_offer_inert`).
  + *Bilateral target enforcement:* If $pi_"new"$ comes from outside $"promiser"(pi)$'s containment boundary and either $"promiser"(pi) in.not "target"(pi_"new")$ (blocking `scope \ target` hijacks) or $"promiser"(pi_"new") in.not "target"(pi)$ (blocking unsolicited impositions), then $pi_"new"$ is unconditionally inert on $pi$ (`autonomy_untargeted_imposition_inert`).
]

*Proof idea:* Every dependency passes through `canDepend(g, p, d)`, which enforces `canObserve` and `(inBoundary || bilateralBinding)` *before* `observes` is consulted. Inadmissible promises never enter `deps(g, p)`, leaving `evalPromise` bit-for-bit identical for arbitrary $B$ and $V$.

== Law II — Boundary Integrity (Opaque Chambers & Event-Horizon Cut)

#lawbox("II", [Boundary Integrity (`noOpaqueWall_iff_sameChamberOrBorder`, `opaque_non_piercing`, `opaque_no_direct_causal_crossing`, `opaque_event_horizon_cut`)])[
  Let $cal(C)$ be an acyclic containment forest, $s$ an opaque superagent, $a$ a strict interior member ($s #splus a$), and $b$ an exterior agent ($not (s prec.eq b)$—including any enclosing parent above $s$). Then:
  + *Opaque-chamber equivalence:* $"noOpaqueWall"(x, y) <=> "chamber"(x) = "chamber"(y) or "chamber"(x) = "some"(y) or "chamber"(y) = "some"(x)$ (`noOpaqueWall_iff_sameChamberOrBorder`).
  + *Non-piercing (outward and inward):* Neither can $b$ observe $a$'s promises (`opaque_non_piercing`) nor can $a$ observe $b$'s promises (`opaque_non_piercing_inward`)—even under universal `scope`.
  + *No direct causal crossing:* Every `+LeadsTo` edge in $Phi(cal(G))$ satisfies `noOpaqueWall` between source and target promisers (`opaque_no_direct_causal_crossing`).
  + *Event-horizon vertex cut & interior isolation:* Every causal path in $Phi(cal(G))$ from any strict interior promise of $s$ to any exterior promise *must* pass through an explicit *surface promise* owned by $s$ (`opaque_event_horizon_cut`), and any interior perturbation outside $J^-_Phi (pi_"ext")$ leaves $pi_"ext"$ strictly invariant (`opaque_interior_perturbation_contained`).
]

*Proof idea:* Because `canObserve` enforces `noOpaqueWall` uniformly with zero special cases, opaque superagents partition the forest into chambers whose surface promises form a graph-theoretic *vertex cut* separating each interior from the entire exterior universe.

== Law III — Causal Locality (Reverse Light-Cone Containment)

#lawbox("III", [Causal Locality (`perturbation_in_reverse_cone`)])[
  Let $alpha_1, alpha_2 : A times P -> V$ be any two observer-local assessments over *any* type $V$ that agree on every promise $d$ inside the reverse causal light cone $J^-_Phi (pi)$ (reachable backwards along dual-normalized `+LeadsTo` edges in $Phi(cal(G))$). Then for any valid stratification $"rank"$ and bound $M$, $pi$ resolves to the exact same `Option(B)` under $alpha_1$ and $alpha_2$.
]

*Proof idea:* `evalPromise_local` isolates evaluation to $d in "deps"(cal(G), p)$. Since $Phi$ emits $"Promise"(d) arrow.r^(+L) "Promise"(p)$ for every $d in "deps"(cal(G), p)$ (`dep_gives_leadsTo`), induction on stratum $s$ shows perturbations outside $J^-_Phi (pi)$ are causally unreachable regardless of non-monotonicity in `eval` or choice of $V$.

== Law IV — Order Independence & Causal Acyclicity (F1)

#lawbox("IV", [Order Independence & Zero Closed Timelike Curves (`evalGraph_fixed_point`, `stratification_independent`, `causal_dag_no_closed_timelike_curve`)])[
  Let $"rank"_1, "rank"_2 : P -> NN$ be *any* two valid stratifications of $cal(G)$ bounded by $M_1, M_2$. Then:
  + *Single-pass fixed-point exactness:* Every $p in P$ satisfies $F(p) = "evalPromise"(cal(G), alpha, F, p)$ where $F = "evalGraph"(cal(G), alpha, "rank"_1, M_1)$ (`evalGraph_fixed_point`).
  + *Order Independence:* Evaluating $cal(G)$ under $"rank"_1$ and $"rank"_2$ produces identical bodies for every $p in P$ (`stratification_independent`):
    $ "evalGraph"(cal(G), alpha, "rank"_1, M_1)(p) = "evalGraph"(cal(G), alpha, "rank"_2, M_2)(p). $
  + *Zero closed timelike curves:* No promise $p$ can causally precede itself along any non-empty `+LeadsTo` path in $Phi(cal(G))$ (`causal_dag_no_closed_timelike_curve`).
]

*Proof idea:* Because every $d in "deps"(cal(G), p)$ satisfies $"rank"(d) < "rank"(p)$, once evaluation passes $"rank"(p)$, `evalGraph_stable` guarantees $p$ never changes again—making single-pass evaluation a canonical fixed point, forcing stratification independence by strong induction on $"rank"_1(p)$, and making closed timelike curves impossible.

== Complete Machine-Checked Theorem Catalog

@tab-theorems catalogs all *27 audited Lean 4 theorems* (`0 sorryAx`, zero `Mathlib`, zero warnings), depending only on Lean's standard logical foundations (`propext`, `Quot.sound`, and on 3 theorems `Classical.choice`).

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
// Section 6 — Positioning Against Adjacent Formalisms
// ============================================================================

= Positioning and Comparison to Existing Systems

To locate Baugr accurately, we surveyed five neighboring ecosystems: Promise Theory / SST tooling, Assume–Guarantee contract frameworks, Stratified Datalog & ASP engines, relational/temporal model checkers, and categorical graph libraries. @tab-compare states honestly where each tool beats Baugr.

#figure(
  {
    set text(size: 7.7pt)
    table(
      columns: (1.05fr, 0.55fr, 0.55fr, 0.55fr, 0.6fr, 0.8fr, 1.35fr),
      inset: 4pt,
      align: (left, center, center, center, center, left, left),
      stroke: (x: none, y: 0.4pt + luma(200)),
      fill: (_, row) => if row == 0 { softbg } else { none },
      [*System / Paradigm*], [*Voluntary `+`/`-` & Autonomy*], [*Observer Subjectivity*], [*Opaque Walls*], [*SST $gamma(3,4)$*], [*Machine Proofs*], [*Primary Strength / Niche*],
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

- *Promise Theory & SST tooling:* `SSTorytime` @burgess2025sstorytime excels at PostgreSQL knowledge graphs and N4L authoring; `CFEngine` @burgess1995cfengine pioneered Promise Theory in production Linux administration. Neither provides a domain-agnostic, formally proved algebraic kernel.
- *Assume–Guarantee (`Pacti`):* Benveniste et al. @benveniste2018contracts and `Pacti` @incer2025pacti dominate continuous/polyhedral CPS synthesis and algebraic contract decomposition, but model obligations over a single objective environment ($A => G$) rather than voluntary `+`/`-` alignment under subjective non-boolean disagreement.
- *Stratified Datalog (`Soufflé`) & ASP (`Clingo`):* Baugr occupies the acyclic fragment of Apt–Blair–Walker stratification @apt1988stratified—trading cyclic recursion (`Soufflé` @jordan2016souffle, AFP @schlichtkrull2024datalog) and multi-equilibrium NP optimization (`Clingo` @gebser2019clingo) for universal structural laws (Laws I–IV) over arbitrary host-language `eval` functions and arbitrary $V$ with zero monotonicity DSL.
- *Relational, temporal & categorical tools:* `Alloy` @jackson2012alloy finds bounded counterexamples; `TLA+` / `Quint` @lamport2002tla verify multi-step temporal interleavings and fairness (complementing Baugr's snapshot intent & causal geometry); `Catlab.jl` @patterson2022acsets excels at scientific C-set data migrations.

// ============================================================================
// Section 7 — Practitioner Guide & Step 10
// ============================================================================

= Practical Guide: Using Baugr in Real Systems

Turning an informal decentralized design into a formally checked Baugr model follows the same four-step workflow in any domain:

+ *Construct independent promises (`Promise::fixed` / `Promise::new`):* Give every promise its own concrete payload struct (`DcPower`, `AcPower`, `PowerRequest`, `MainsSense`—zero central `GridBody` enum). Pass any iterable of target agents (`["mains"]`, `recipients.iter().copied()`), widen visibility safely via `.also_visible_to(...)` (or replace it with `.with_scope(...)`), provide a voluntary `observes` filter (`other.body_is::<T>()` or `other.is(handle)`), and write pure Rust `eval(Observations<A, V>) -> Option<B>` using typed `obs.get(handle)` and `obs.of::<T>()`.
+ *Compose modular subgraphs via `PromiseGraph::merge`:* Encapsulate subsystems (`set_opaque`, `contain`, `add_promise`) independently and merge them freely while preserving every `Copy` typed handle `PromiseHandle<B>`.
+ *Run static diagnostics (`lint()`):* Catch `TargetOutsideScope`, `TargetBehindOpaqueWall`, `UnknownAgent`, and `IncompleteInformation` before running any scenario.
+ *Resolve subjective scenarios & inspect geometry:* Evaluate `graph.resolve(|obs, p| ...)` for arbitrary $V$, read typed bodies via `resolved.get(handle) -> Option<&B>` and strata via `resolved.stratum(handle)`, project `project_sst(&graph)` for $J^+$ / $J^-$ light cones, and inspect superagent boundaries via `directory_of(&graph, &s)`.

#step-section("10", "Worked Rust Realization and Free Sandbox")[
  Below is an excerpt of the verified Rust realization in `examples/microgrid.rs`, showcasing the Conditional Promise Law (`-sense_mains` and `-recv_reqs` feeding `+priority_grant`), additive passive `scope \ target` auditing (`.also_visible_to`), and typed handle/payload queries (`obs.get` / `obs.of`):

  ```rust
  use baugr::{Observations, Polarity, Promise, PromiseGraph, PromiseHandle};

  #[derive(Clone, Debug, PartialEq, Eq)] struct DcPower { voltage: u16, watts: u32 }
  #[derive(Clone, Debug, PartialEq, Eq)] struct AcPower { voltage: u16, watts: u32 }
  #[derive(Clone, Debug, PartialEq, Eq)] struct PowerRequest { voltage: u16, watts: u32, priority: u8 }
  #[derive(Clone, Debug, PartialEq, Eq)] struct ResidualPower { voltage: u16, watts: u32 }
  #[derive(Clone, Debug, PartialEq, Eq)] struct MainsSense;
  #[derive(Clone, Debug, PartialEq, Eq)] struct AcceptedRequests(Vec<(u8, &'static str, u32)>);

  // 1. Bank's explicit `-` acceptance sensing mains (+ Complete Info scope for recipients)
  fn sense_mains(bank: &'static str, mains: &'static str, recipients: &[&'static str])
      -> Promise<&'static str, MainsSense, bool>
  {
      Promise::new(
          bank, Polarity::Minus, [mains],
          move |other| *other.promiser() == mains && other.body_is::<AcPower>(),
          |obs: Observations<'_, _, bool>| obs.of::<AcPower>()
              .any(|(p, o)| o.assessment && p.voltage == 230 && p.watts > 0)
              .then_some(MainsSense),
      ).also_visible_to(recipients.iter().copied())
  }

  // 2. Bank's `+` priority grant conditioned strictly on OWN `-sense`, OWN `-recv`, & `48V` cells
  fn priority_grant(
      bank: &'static str, min_cells: usize, sense: PromiseHandle<MainsSense>,
      recv: PromiseHandle<AcceptedRequests>, recipient: &'static str, auditor: &'static str,
  ) -> Promise<&'static str, AcPower, bool> {
      Promise::new(
          bank, Polarity::Plus, [recipient],
          move |other| other.is(sense) || other.is(recv) || other.body_is::<DcPower>(),
          move |obs: Observations<'_, _, bool>| {
              if obs.get(sense).is_some_and(|(_, o)| o.assessment) { return None; }
              let (cells, cap) = obs.of::<DcPower>()
                  .filter(|(dc, o)| o.assessment && dc.voltage == 48)
                  .fold((0usize, 0u32), |(c, w), (dc, _)| (c + 1, w.saturating_add(dc.watts)));
              if cells < min_cells { return None; }
              let (reqs, o) = obs.get(recv)?;
              if !o.assessment { return None; }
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
      ).also_visible_to([auditor]) // silent witness in `scope`, blocked from binding!
  }

  // Compose opaque banks via `merge` and inspect strongly typed resolved bodies:
  let r = graph.resolve(|obs, p| {
      !(*p.promiser() == "mains" || (*obs == "bank_east" && *p.promiser() == "east_cell1"))
  })?;
  assert_eq!(r.get(grant_hosp),   Some(&AcPower { voltage: 230, watts: 1000 }));
  assert_eq!(r.get(grant_clinic), Some(&AcPower { voltage: 230, watts: 600 }));
  assert_eq!(r.get(clinic_aux),   Some(&ResidualPower { voltage: 230, watts: 200 }));
  assert!(!r.is_active(pierce_cell1) && !r.is_active(auditor_hijack));
  ```

  #try-box("10", "default", "Open Full Free Sandbox", "Experiment freely with every feeder, cell, opaque wall, scope toggle, and UI consent—and open Inspect anytime to inspect promises, lint(), and γ(3,4).")
]

== Three Practical Deployment Patterns

+ *Pre-flight architecture gate (CI / GitOps):* Deserialize infrastructure manifests in an outer layer, assemble a `PromiseGraph`, and fail CI if an opaque wall is pierced, a causal cycle exists, `lint()` flags incomplete surface information, or an unintended dependency enters a critical service's $J^-$.
+ *Interactive fault-impact & trust simulator:* Sweep observer-local assessments $alpha$—binary outages, asymmetric partitions, or continuous trust degradation (`f32`)—to verify failover and blast radius $J^+$ before deployment.
+ *Embedded `#![no_std]` coordination kernel:* Embed directly inside edge controllers, custom schedulers, or policy engines with zero runtime dependencies and zero OS I/O.

// ============================================================================
// Section 8 — Verified Realization (Cedar VGD) & Mathematical Lineage
// ============================================================================

= Verified Realization and Mathematical Lineage

Following AWS Cedar's *Verification-Guided Development* (VGD) methodology @cutler2024cedar, Baugr keeps its formal Lean 4 specification and its executable Rust library clean, idiomatic, and mechanically locked together:

- *Formal Kernel (Lean 4):* Three specification modules (`Spacetime`, `Promise`, `Projection`) and five proof modules verifying all 27 theorems of @tab-theorems (`0 sorryAx`, zero `Mathlib`), compiled into an executable reference oracle whose tabulated evaluator `evalGraphTbl` carries its own machine-checked extensional equivalence proof (`lookupTbl_evalGraphTbl_eq`) against `evalGraph`.
- *Executable Library (Rust):* A zero-dependency `#![no_std]` (`alloc`), `#![forbid(unsafe_code)]` crate combining the proved $O(1)$ chamber equivalence (`chamber_map`), dense integer CSR edge discovery, mutation-time containment guards, lossless `PromiseGraph::merge`, and static `lint()` with transparent wait-free `OnceLock` plan and causal-CSR caching (auto-invalidated on `&mut self`, escaping seamlessly to a zero-size pass-through under `--no-default-features`), typed columnar body storage, and zero-copy `Arc<[usize]>` strata so repeated subjective sweeps run in $O(1)$ heap allocations behind a single `PromiseGraph<A, V>` type.
- *500-Case Non-Boolean Differential Randomized Testing (DRT):* Generates 500 randomized graphs mixing `+`/`-` polarities, random `target`/`scope` sets, nested opaque/transparent containment forests, non-monotonic XOR/OR `eval` rules, and *non-boolean assessments* $V = "usize" in \{0, 1, 2, 3\}$. On every acyclic case, Lean executes its proved-sound `checkValidStratification` validator before checking bit-for-bit equality across both cold and warm Rust passes for all resolved bodies, strata, projected $gamma(3,4)$ edges, $O(1)$ chamber equivalence, and zero `+LeadsTo` wall crossings (`0` divergences across 500/500 cases in `< 1 s`).
- *Cross-Domain Validation & L0 Purity Guard:* Three standalone examples (`examples/microgrid.rs`, `examples/raft.rs`, `examples/tenancy.rs`) plus an interactive GPUI WebAssembly studio (`demo/`, where the UI itself runs as `Agent::UiConsole`) and an automated purity test guarding `src/` against domain strings or OS I/O.

@tab-lineage traces every formal primitive directly back to the seven primary Bergstra and Burgess papers.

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
      [@burgess2014spacetimes1], [Voluntary bilateral coordination; conditional promises `+b | -c`], [`canDepend` bilateral binding; same-agent `inBoundary`],
      [@burgess2015spacetimes2], [Opaque/transparent superagents; directories $pi_"directory"$; emergence; incomplete info], [`Containment`, Opaque Chambers & Law II; `directory_of`; `IncompleteInformation`],
      [@burgess2016spacetimes3], [Four irreducible spacetime axes; multi-promise aggregation], [`LinkKind` ($0, plus.minus 1, plus.minus 2, plus.minus 3$); arbitrary `eval`],
      [@burgess2025sst], [Strict $gamma(3,4)$ rules 1–2; antisymmetry; Couch/Burgess inference; quotient $bold(G)$], [Strict `SstGraph`; dual cones; `coarse_grain`; $Phi$],
      [@burgess2026quantitative], [Observer-local quantitative assessment $alpha_a (pi)$], [Generic `Assessment` type $V$ (`bool`, `f32`, `Nat`, ...)],
    )
  },
  caption: [Direct mathematical lineage from the seven primary Bergstra and Burgess papers to Baugr.],
) <tab-lineage>

// ============================================================================
// Section 9 — Scope Boundaries & Future Directions
// ============================================================================

= Scope Boundaries and Future Directions

Keeping a mathematical kernel deep means knowing exactly where it stops. Baugr v0.8 deliberately leaves four adjacent concerns to composable outer layers or a dedicated second phase:

+ *Multi-step temporal dynamics:* Baugr evaluates voluntary activation and causal geometry at any observer-local snapshot $alpha : A times P -> V$. Time-evolving protocols, asynchronous message queues, and temporal liveness under fairness belong in a temporal specification layer (such as TLA+ or Quint) whose state invariants may invoke Baugr.
+ *Cyclic promise-level fixed points:* Baugr enforces pure acyclic causal stratification (F1) so practitioners write ordinary host functions in `eval` with zero closed timelike curves in $gamma(3,4)$. Genuine cyclic recursion (Tarski least fixed points @tarski1955fixedpoint) or unstratified negative equilibria belong in Datalog (`Soufflé`) or ASP (`Clingo`).
+ *Static-topology `no_alloc` code generation:* While Baugr already executes transparent dense-CSR discovery, typed body columns, lazy causal cones, and $O(1)$-allocation warm sweeps behind `PromiseGraph<A, V>`, compile-time monomorphized zero-heap (`no_alloc`) lowering for fixed hard-real-time topologies remains a cleanly separable backend optimization behind the exact same semantics.
+ *Domain syntax and authorization policy:* Declarative configuration schemas and capability/policy engines compose naturally *above* Baugr without leaking domain ontology into the mathematical core.

By uniting concrete independent `Promise<A, B, V>` values, uniform visibility, arbitrary subjective assessments $V$, and strict acyclic Semantic Spacetime, Baugr offers a minimal, auditable algebraic bedrock where autonomy, encapsulation, order independence, and causal locality are not aspirations—they are proved theorems.

#pdf-space(0.35em)
#show bibliography: set text(size: 8.6pt)
#show bibliography: set par(leading: 0.48em)
#bibliography("refs.bib", style: "ieee")
