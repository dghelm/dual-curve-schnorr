module

public import DualCurveSecurity.Source.Reduction.Second.Sign
public import DualCurveSecurity.Source.Reduction.Output
public import VCVio.CryptoFoundations.ReplayForkCost

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Freshness is intentionally absent. K and SUF use the same source: their
eligibility predicates are applied only in the clean-selection event inclusion. -/
def select (P : Parameters A₁ A₂) (pk : A₁ × A₂) (_m : Message) (bs : Envelope)
    (verified : Bool) (s : State) : Option (Candidate A₂) := do
  if !verified || s.badSim || s.collision || s.late then none
  else
    let bytes ← bs
    let sig ← (decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes).toOption
    let input ← s.lastCombine
    if input.length ≠ 64 then none
    else
      let (e, origin) ← s.cache.lookup input
      match origin with
      | .adversary ordinal position =>
        if e = sig.challenge then some ⟨sig, (P.reconstructed pk sig).2, ordinal, position⟩ else none
      | _ => none

/-- The ordinary final continuation used also by explicit companion-DL forwarding. -/
def finish (P : Parameters A₁ A₂) (y : A₂) (r : A₁ × Message × Envelope)
    (s : State) : OracleComp FocusSpec (Output A₂) := do
  let v ← (simulateQ (baseImpl .second false) (Source.verify P (r.1, y) r.2.1 r.2.2)).run s
  pure ⟨select P (r.1, y) r.2.1 r.2.2 v.1 v.2, v.2⟩

/-- Transparent setup/adversary/final-Verify source. The companion-DL lane can
attach an open service around the adversary without changing the ordinary state. -/
def main (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    OracleComp FocusSpec (Output A₂) := do
  let x₁ ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) : OracleComp FocusSpec (Nonzero F₁))
  let r ← (simulateQ (handler P x₁ y) (adv.main (x₁.val • P.first.generator, y) x₁.val)).run {}
  finish P y r.1 r.2

def fork (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) (y : A₂) :=
  contextFork (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)

def solver (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) (y : A₂) : ProbComp F₂ :=
  extractSecond <$> simulateQ primitiveImpl (fork P adv qb y)

end DualCurveSecurity.Source.Reduction.Second
