module

public import DualCurveSecurity.Source.Reduction.First.Sign
public import DualCurveSecurity.Source.Reduction.Output
public import VCVio.CryptoFoundations.ReplayForkCost
public import DualCurveSecurity.ResidueFork

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Freshness is intentionally absent. K and SUF use the same source: their
eligibility predicates are applied only in the clean-selection event inclusion. -/
def select (P : Parameters A₁ A₂) (pk : A₁ × A₂) (_m : Message) (bs : Envelope)
    (verified : Bool) (s : State) : Option (Candidate A₁) := do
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
        if e = sig.challenge then some ⟨sig, (P.reconstructed pk sig).1, ordinal, position⟩ else none
      | _ => none

/-- The ordinary final continuation used also by explicit companion-DL forwarding. -/
def finish (P : Parameters A₁ A₂) (y : A₁) (r : A₂ × Message × Envelope)
    (s : State) : OracleComp FocusSpec (Output A₁) := do
  let v ← (simulateQ (baseImpl .first false) (Source.verify P (y, r.1) r.2.1 r.2.2)).run s
  pure ⟨select P (y, r.1) r.2.1 r.2.2 v.1 v.2, v.2⟩

/-- Transparent setup/adversary/final-Verify source. The companion-DL lane can
attach an open service around the adversary without changing the ordinary state. -/
def main (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    OracleComp FocusSpec (Output A₁) := do
  let x₂ ← (liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide)) : OracleComp FocusSpec (Nonzero F₂))
  let r ← (simulateQ (handler P x₂ y) (adv.main (y, x₂.val • P.second.generator) x₂.val)).run {}
  finish P y r.1 r.2

def richFork (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁) :=
  ResidueFork.residueFork (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb) RealEnvelope.reduce₁

def fork (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁) :=
  Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs <$> richFork P adv qb y

def solver (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁) : ProbComp F₁ :=
  extractFirst <$> simulateQ primitiveImpl (fork P adv qb y)

end DualCurveSecurity.Source.Reduction.First
