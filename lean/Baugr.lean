/-
  Baugr — Pure Compositional Bergstra–Burgess Promise Theory Kernel + Automatic Prover in Lean 4

  - `Baugr.Kernel`: 100% pure mathematical Promise Theory kernel (zero `import Lean`, zero Mathlib,
    zero SST, zero `sorryAx`, 100% parametric over arbitrary `(A, B, C, S, E)` types).
  - `Baugr.Auto`: Zero-boilerplate automatic theorem generator (`baugr_prove`, `baugr_prove_rel`,
    `baugr_prove_trace`) emitting real, first-class kernel-verified Lean theorems.
-/
import Baugr.Kernel
import Baugr.Auto
