module

public import DualCurveSecurity.First.Corollaries

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

abbrev SessionResult (A : Type) := (A × Message × Envelope) × Bool

def select (P : Suite A₁ A₂) (pk : A₁ × A₂) (_m : Message) (bs : Envelope)
    (verified : Bool) (s : State) : Option (Candidate A₁) := do
  if !verified || s.badSim || s.collision || s.late then none
  else do
    let bytes ← bs
    let sig ← (decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes).toOption
    let input ← s.lastCombine
    let (e, origin) ← s.combine.lookup input
    match origin with
    | .adversary ordinal position =>
      if e = sig.challenge then
        some ⟨sig, (P.reconstructed pk sig).1, ordinal, position⟩
      else none
    | _ => none


def main (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) : OracleComp FocusSpec (Output A₁) := do
  let x₂ ← (liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide)) :
    OracleComp FocusSpec (Nonzero F₂))
  let pk := (y, x₂.val • P.second.generator)
  let ((other, m, bs), s) ← (simulateQ (handler P x₂ y) (adv.main pk x₂.val)).run {}
  let (verified, t) ← (simulateQ (baseImpl false) (P.verify (y, other) m bs)).run s
  pure ⟨select P (y, other) m bs
    (verified && (decide (other ≠ pk.2) || !t.signed.contains m)) t, t⟩


def richFork (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) :=
  ResidueFork.residueFork (main P adv y) (fun _ => qb) (.inr (.inr ()))
    (selector qb) RealEnvelope.reduce₁


def fork (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) : OracleComp FocusSpec (Option (Output A₁ × Output A₁)) :=
  Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs <$> richFork P adv qb y


def solver (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) : ProbComp F₁ :=
  extract <$> simulateQ primitiveImpl (fork P adv qb y)


end DualCurveSecurity.Companion.First
