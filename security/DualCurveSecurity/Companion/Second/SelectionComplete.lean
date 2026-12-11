module

public import DualCurveSecurity.Companion.Second.SigningKeys
public import DualCurveSecurity.SigningExclusion
public import DualCurveSecurity.VerificationGuess

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
open DualCurveSecurity.SecondReduction

/-- The K predicate is evaluated against the independently generated honest
companion, even though Verify uses the adversary's returned companion. -/
def RawSuccess {A : Type} (honest : A) (z : SessionResult A × State) : Prop :=
  z.1.2 = true ∧ (z.1.1.1 ≠ honest ∨ z.1.1.2.1 ∉ z.2.signed)

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Lemma B: signing-origin verification forces BOTH the honest companion key
and a previously signed message. Thus the two K-win branches are excluded by
one pointwise argument, without splitting probabilities or doubling losses. -/
theorem signing_origin_honest_queried (P : Suite A₁ A₂) (honest other : A₁) (y : A₂)
    (hh : honest ≠ 0) (m : Message) (bs : Envelope) (s t : State)
    (w : VerificationWitness P (other, y) m bs s t)
    (hk : SigningKeys (HonestInput P (honest, y)) t)
    (hg : SigningGood P y t) (hn : ¬ Fixing.InnerCollision t.trace)
    (hc : t.combine.lookup (combineInput P.encoding₁ P.encoding₂ other y
      w.firstDigest w.secondDigest) = some (w.signature.challenge, .signing)) :
    other = honest ∧ m ∈ t.signed := by
  obtain ⟨h₁, h₂, he⟩ := hk _ _ hc
  have hp : other = honest := (Encoding.combineInput_injective P.encoding₁ P.encoding₂
    other honest y y w.firstDigest w.secondDigest h₁ h₂ w.valid.1 hh
    w.valid.2.1 w.valid.2.1 he).1
  exact ⟨hp, signing_origin_not_fresh P (other, y) m bs s t w hg hn hc⟩

/-- One inclusion combines changed-key wins and fresh-message honest-key
wins. The only remaining exit is the final-verification guess, charged 1/M. -/
theorem verified_K_selected_or_guess (P : Suite A₁ A₂) (honest other : A₁) (y : A₂)
    (hh : honest ≠ 0) (m : Message) (bs : Envelope) (s t : State)
    (hv : (true, t) ∈ support ((simulateQ (baseImpl false) (P.verify (other, y) m bs)).run s))
    (hk : SigningKeys (HonestInput P (honest, y)) t)
    (hg : SigningGood P y t) (hn : ¬ Fixing.InnerCollision t.trace)
    (hb : t.badSim = false) (hc : t.collision = false) (hl : t.late = false)
    (hf : other ≠ honest ∨ m ∉ t.signed) :
    (select P (other, y) m bs true t).isSome ∨ VerifierCell t := by
  obtain ⟨w⟩ := verify_success_witness P (other, y) m bs s t hv
  obtain ⟨o, ho⟩ := w.cache
  cases o with
  | signing =>
    have h := signing_origin_honest_queried P honest other y hh m bs s t w hk hg hn ho
    exact (hf.elim (fun hn => hn h.1) (fun hn => hn h.2)).elim
  | verification => exact Or.inr ⟨_, _, w.last, ho⟩
  | adversary ordinal position =>
    left
    simp [select, hb, hc, hl, Except.toOption, w.envelope_eq, w.decoded, w.last, ho]

end DualCurveSecurity.Companion.Second
