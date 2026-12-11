module

public import DualCurveSecurity.Companion.Second.Certified

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.ManagedOracle
public import DualCurveSecurity.DirectSampling
public import DualCurveSecurity.SecondExtraction
public import DualCurveSecurity.Games
public import VCVio.CryptoFoundations.ReplayFork
public import VCVio.CryptoFoundations.ReplayForkCost

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

abbrev SessionResult (A : Type) := (A × Message × Envelope) × Bool

def select (P : Suite A₁ A₂) (pk : A₁ × A₂) (_m : Message) (bs : Envelope)
    (verified : Bool) (s : Managed.State) : Option (Candidate A₂) := do
  if !verified || s.badSim || s.collision || s.late then none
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
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) : OracleComp FocusSpec (Output A₂) := do
  let x₁ ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) :
    OracleComp FocusSpec (Nonzero F₁))
  let pk := (x₁.val • P.first.generator, y)
  let ((other, m, bs), s) ← (simulateQ (handler P x₁ y) (adv.main pk x₁.val)).run {}
  let (verified, t) ← (simulateQ (baseImpl false) (P.verify (other, y) m bs)).run s
  pure ⟨select P (other, y) m bs
    verified t, t⟩

/-- `slots = qb+1` is explicit. A separate structural reachability proof must
show that a selected ordinal is present on the primitive query path. -/
def fork (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) : OracleComp FocusSpec (Option (Output A₂ × Output A₂)) :=
  contextFork (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)

def solver (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) : ProbComp F₂ :=
  extract <$> simulateQ primitiveImpl (fork P adv qb y)


end DualCurveSecurity.Strong.Second
