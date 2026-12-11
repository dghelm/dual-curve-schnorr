module

public import DualCurveSecurity.ManagedOracle
public import DualCurveSecurity.DirectSampling
public import DualCurveSecurity.SecondExtraction
public import DualCurveSecurity.Games
public import VCVio.CryptoFoundations.ReplayFork
public import VCVio.CryptoFoundations.ReplayForkCost

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

structure Candidate (A : Type) where
  signature : Signature F₁ F₂
  commitment : A
  ordinal : Nat
  position : Nat

structure Output (A : Type) where
  selected : Option (Candidate A)
  state : Managed.State

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- No surviving secret is an input. After a simulation failure the flag is
sticky and selection is disabled; the remaining finite adversary is still run. -/
def sign (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) : Run Envelope := do
  if ¬ inDomain m then return none
  let e ← privateSample ($ᵗ Challenge)
  let s₂ ← privateSample ($ᵗ F₂)
  let r₂ := s₂ • P.second.generator - RealEnvelope.reduce₂ e • y
  if r₂ = 0 then
    modify fun s => { s with badSim := true }
    return none
  let k₁ ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  let p₁ := x₁.val • P.first.generator
  let r₁ := k₁.val • P.first.generator
  let b₂ := innerInput P.encoding₂ r₂ y m
  let before ← get
  let old := (before.second.lookup b₂).isSome
  let h₁ ← answerFirst (innerInput P.encoding₁ r₁ p₁ m)
  let h₂ ← answerSecond b₂
  if old then
    modify fun s => { s with badSim := true }
    return none
  let ok ← program (combineInput P.encoding₁ P.encoding₂ p₁ y h₁ h₂) e m
  if ok then
    return some (Suite.envelope ⟨k₁.val + RealEnvelope.reduce₁ e * x₁.val, s₂, e⟩)
  else return none

def handler (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) :
    QueryImpl SigningBase Run := baseImpl true + sign P x₁ y

/-- Extra equality checks make selection fail closed if a future refactor were
to lose the table/verification correspondence. They require no hidden secret. -/
def select (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (verified : Bool) (s : Managed.State) : Option (Candidate A₂) := do
  if !verified || s.badSim || s.collision || s.late || s.signed.contains m then none
  else do
    let bytes ← bs
    let sig ← (decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes).toOption
    let x ← s.lastCombine
    let (e, origin) ← s.combine.lookup x
    match origin with
    | .adversary ordinal position =>
      if e = sig.challenge then
        some ⟨sig, (P.reconstructed pk sig).2, ordinal, position⟩
      else none
    | _ => none

/-- The concrete computation to which contextual replay will be applied.
Private coins, inner misses and Sign's programmed challenges use unifSpec.
Final verification uses the actual Stage 7.1 verifier. -/
def main (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) : OracleComp FocusSpec (Output A₂) := do
  let x₁ ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) :
    OracleComp FocusSpec (Nonzero F₁))
  let pk := (x₁.val • P.first.generator, y)
  let ((m, bs), s) ← (simulateQ (handler P x₁ y) (adv.main pk x₁.val)).run {}
  let (verified, t) ← (simulateQ (baseImpl false) (P.verify pk m bs)).run s
  pure ⟨select P pk m bs verified t, t⟩

/-- `slots = qb+1` is explicit. A separate structural reachability proof must
show that a selected ordinal is present on the primitive query path. -/
def selector {A : Type} (qb : Nat) (out : Output A) : Option (Fin (qb + 1)) := do
  let c ← out.selected
  if h : c.ordinal < qb + 1 then some ⟨c.ordinal, h⟩ else none

def extract {A : Type} (result : Option (Output A × Output A)) : F₂ :=
  match result with
  | some (a, b) => match a.selected, b.selected with
    | some x, some y => Suite.extractSecond x.signature y.signature
    | _, _ => 0
  | none => 0

def fork (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) : OracleComp FocusSpec (Option (Output A₂ × Output A₂)) :=
  contextFork (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)

def primitiveImpl : QueryImpl FocusSpec ProbComp :=
  (unifSpec.passthrough : QueryImpl unifSpec ProbComp) +
    ((fun (_ : Spy) => pure () : QueryImpl (Spy →ₒ Unit) ProbComp) +
      (fun (_ : Unit) => $ᵗ Challenge : QueryImpl (Unit →ₒ Challenge) ProbComp))

/-- Explicit DL solver candidate. Its security bound is a separate theorem;
this definition itself makes no success-probability claim. -/
def solver (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) : ProbComp F₂ :=
  extract <$> simulateQ primitiveImpl (fork P adv qb y)

end DualCurveSecurity.SecondReduction
