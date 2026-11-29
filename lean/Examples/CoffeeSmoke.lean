/-
  Examples.CoffeeSmoke — End-to-End Smoke Verification of Pure `Baugr` Kernel

  Lives strictly OUTSIDE `Baugr/` so the kernel stays 100% domain-free.
  Exercises on our upcoming Coffee Machine scenario:
    1. Arbitrary user-defined types `(A := CoffeeAgent, B := CoffeeBody, C := CoffeeBody)`
    2. Binary composition `compose (compose coinBox dispenser) display`
    3. Exact three-valued `Verdict` (`holds`, `violated`, `undetermined`)
    4. Emergent `HasBinding` & `AllQuenched` appearing only after `compose`
    5. Observer coarse-graining `coarseGrain` & `directoryOf` (machine boundary = observer choice!)
    6. Post-run dynamic `Trace` verification (including dynamic withdrawal + refuted impersonation!)
-/
import Baugr

namespace Examples.CoffeeSmoke

open Baugr

inductive CoffeeAgent where
  | restocker
  | coinBox
  | dispenser
  | display
  | buyer
  deriving DecidableEq, Repr

inductive CoffeeBody where
  | stock (drink : String)
  | credit
  | drink (name : String)
  | frame
  deriving DecidableEq, Repr

-- Atomic agents declared independently (zero global graph required!)
def dRestock : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .restocker, kind := .impose, body := .stock "espresso"
    target := [.dispenser], scope := [.restocker, .dispenser] }

def dCreditOffer : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .coinBox, kind := .offer, body := .credit
    target := [.dispenser], scope := [.coinBox, .dispenser, .display] }

def dCreditAccept : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .dispenser, kind := .accept, body := .credit
    target := [.coinBox], scope := [.dispenser, .coinBox, .buyer, .display] }

def dEspressoOffer : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .dispenser, kind := .offer, body := .drink "espresso"
    cond   := some .credit
    target := [.buyer], scope := [.dispenser, .buyer, .display] }

def dEspressoAccept : Directional CoffeeAgent CoffeeBody CoffeeBody :=
  { source := .buyer, kind := .accept, body := .drink "espresso"
    target := [.dispenser], scope := [.buyer, .dispenser, .display] }

def restocker : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .restocker [dRestock]
def coinBox   : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .coinBox [dCreditOffer]
def dispenser : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .dispenser [dCreditAccept, dEspressoOffer]
def display   : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .display []
def buyer     : Agent CoffeeAgent CoffeeBody CoffeeBody := Agent.atomic .buyer [dEspressoAccept]

-- Binary inductive composition (atomic & composed share the exact same type `Agent`!)
def machineInternal := Agent.compose (Agent.compose coinBox dispenser) display
def coffeeWorld     := Agent.compose (Agent.compose restocker machineInternal) buyer

-- 1. Compositional local verdicts (exact `holds` / `violated` proof terms!)
def vCoinBox   := analyzeAgent coinBox
def vDispenser := analyzeAgent dispenser
def vDisplay   := analyzeAgent display
def vRestocker := analyzeAgent restocker
def vBuyer     := analyzeAgent buyer

def vMachine := composeVerdicts (composeVerdicts vCoinBox vDispenser) vDisplay
def vWorld   := composeVerdicts (composeVerdicts vRestocker vMachine) vBuyer

example : vMachine.allSelfScoped.isHolds = true := rfl
example : vMachine.allCooperativeScope.isHolds = true := rfl
example : vMachine.nonImpersonating.isHolds = true := rfl
example : vMachine.promiseOnly.isHolds = true := rfl
-- `vRestocker` issues an imposition `!stock`, so `vWorld.promiseOnly` is REFUTED (`violated`)!
example : vWorld.promiseOnly.isViolated = true := rfl
-- `vMachine` targets external `buyer`, so `closedTargets` is REFUTED alone, yet HOLDS in `vWorld`!
example : vMachine.closedTargets.isViolated = true := rfl
example : vWorld.closedTargets.isHolds = true := rfl

-- 2. Emergent relational properties: `dispenser` is NOT quenched alone, yet IS quenched in `machineInternal`!
def rCoinBox   := analyzeRelational (fun b₁ b₂ => b₁ = b₂) (fun b c => b = c) coinBox
def rDispenser := analyzeRelational (fun b₁ b₂ => b₁ = b₂) (fun b c => b = c) dispenser
def rDisplay   := analyzeRelational (fun b₁ b₂ => b₁ = b₂) (fun b c => b = c) display
def rMachine   := composeRelationalVerdicts (composeRelationalVerdicts rCoinBox rDispenser) rDisplay

example : rDispenser.hasBinding.isViolated = true := rfl
example : rDispenser.allQuenched.isViolated = true := rfl
example : rMachine.hasBinding.isHolds = true := rfl
example : rMachine.allQuenched.isHolds = true := rfl
example : rMachine.completeInfo.isHolds = true := rfl

-- 3. Honest realized verdict: `NoCovertChannels` defaults to `.undetermined` (zero false confidence!)
def realizedMachine : RealizedAgent CoffeeAgent CoffeeBody CoffeeBody :=
  { spec := machineInternal, hasCovertAccess := false }

def rvDefault  := analyzeRealizedObservable realizedMachine
def rvIsolated := rvDefault.withIsolationProof rfl

example : rvDefault.noCovertChannels.isUndetermined = true := rfl
example : rvIsolated.noCovertChannels.isHolds = true := rfl

-- 4. Observer coarse-graining: collapse `{coinBox, dispenser, display}` into a single `machine` grain!
inductive CoarseActor where
  | restocker
  | machine
  | buyer
  deriving DecidableEq, Repr

def zoomOut : CoffeeAgent → CoarseActor
  | .restocker => .restocker
  | .coinBox   => .machine
  | .dispenser => .machine
  | .display   => .machine
  | .buyer     => .buyer

-- Interior credit exchange (`coinBox <-> dispenser`) vanishes from coarse exterior and lives in `directoryOf`!
example : (directoryOf zoomOut coffeeWorld).interiorDirs = [dCreditOffer, dCreditAccept] := rfl
example : (coarseGrain zoomOut coffeeWorld).dirs.length = 3 := rfl

-- 5. Post-run dynamic trace: emit -> observe -> dispense -> withdraw (out of stock!)
def goodTrace : Trace CoffeeAgent CoffeeBody CoffeeBody :=
  [ { step := 1, actor := .restocker, action := .emit dRestock }
  , { step := 2, actor := .dispenser, action := .observe dRestock }
  , { step := 3, actor := .dispenser, action := .emit dEspressoOffer }
  , { step := 4, actor := .display,   action := .observe dEspressoOffer }  -- passive in `scope \ target`!
  , { step := 5, actor := .buyer,     action := .observe dEspressoOffer }
  , { step := 6, actor := .dispenser, action := .withdraw dEspressoOffer } -- stock hit 0!
  ]

def badImpersonationTrace : Trace CoffeeAgent CoffeeBody CoffeeBody :=
  [ { step := 1, actor := .buyer, action := .emit dEspressoOffer } ] -- buyer impersonates dispenser!

def badStaleObserveTrace : Trace CoffeeAgent CoffeeBody CoffeeBody :=
  goodTrace ++ [ { step := 7, actor := .buyer, action := .observe dEspressoOffer } ] -- observed AFTER withdraw!

def vtGood := analyzeTrace goodTrace
def vtBadImp := analyzeTrace badImpersonationTrace
def vtBadStale := analyzeTrace badStaleObserveTrace

example : vtGood.nonImpersonating.isHolds = true := rfl
example : vtGood.selfScoped.isHolds = true := rfl
example : vtGood.causalActive.isHolds = true := rfl
example : vtGood.ordered.isHolds = true := rfl
example : vtBadImp.nonImpersonating.isViolated = true := rfl
example : vtBadStale.causalActive.isViolated = true := rfl

end Examples.CoffeeSmoke
