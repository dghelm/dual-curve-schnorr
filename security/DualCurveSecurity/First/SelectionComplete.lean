module

public import DualCurveSecurity.First.VerificationGuess

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged

def RawSuccess (z : SessionResult × State) : Prop :=
  z.1.2 = true ∧ z.1.1.1 ∉ z.2.signed

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

/-- Every fresh verified forgery outside the three simulator bad flags is
selected, except for the separately charged final-verification guess. -/
theorem verified_fresh_selected_or_guess (P : Suite A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (bs : Envelope) (s t : State)
    (hv : (true, t) ∈ support ((simulateQ (baseImpl false) (P.verify pk m bs)).run s))
    (hg : SigningGood P pk.1 t) (hn : ¬ Fixing.InnerCollision t.trace)
    (hb : t.badSim = false) (hc : t.collision = false) (hl : t.late = false)
    (hf : m ∉ t.signed) :
    (select P pk m bs true t).isSome ∨ VerifierCell t := by
  obtain ⟨w⟩ := verify_success_witness P pk m bs s t hv
  obtain ⟨o, ho⟩ := w.cache
  cases o with
  | signing => exact (hf (signing_origin_not_fresh P pk m bs s t w hg hn ho)).elim
  | verification => exact Or.inr ⟨_, _, w.last, ho⟩
  | adversary ordinal position =>
    left
    simp [select, hb, hc, hl, hf, Except.toOption, w.envelope_eq, w.decoded, w.last, ho]

end DualCurveSecurity.FirstReduction
