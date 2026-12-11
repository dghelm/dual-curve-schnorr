module

public import DualCurveSecurity.Strong.First.Verification
public import DualCurveSecurity.Strong.First.Reduction
public import DualCurveSecurity.First.VerificationGuess

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- One event inclusion covers both changed-companion wins and a new byte
signature under the honest companion. The programmed-cell exit is impossible
outside the two inner collisions; final-verifier cells retain the 1/M exit. -/
theorem verified_strong_selected_or_guess (P : Suite A₁ A₂)
    (honest other : A₂) (y : A₁) (m : Message) (bs : Envelope)
    (s t : State) (log : QueryLog SignSpec)
    (hv : (true, t) ∈ support ((simulateQ (baseImpl false) (P.verify (y, other) m bs)).run s))
    (hg : ReturnedGood P (y, honest) t log)
    (hi₁ : t.first.AnswerInjective) (hi₂ : t.second.AnswerInjective)
    (hb : t.badSim = false) (hc : t.collision = false) (hl : t.late = false)
    (hf : other ≠ honest ∨ SignatureAlg.signingLogContains log m bs = false) :
    (select P (y, other) m bs true t).isSome ∨ VerifierCell t := by
  obtain ⟨w⟩ := verified_witness P (y, other) m bs s t hv
  obtain ⟨o, ho⟩ := w.cache
  cases o with
  | signing =>
    have h := signing_cell_replay P (y, honest) (y, other) m bs t log w hg hi₁ hi₂ ho
    exact (hf.elim (fun hn => hn (congrArg Prod.snd h.1))
      (fun hn => Bool.false_ne_true (hn.symm.trans h.2))).elim
  | verification => exact Or.inr ⟨_, _, w.last, ho⟩
  | adversary ordinal position =>
    left
    simp [select, hb, hc, hl, Except.toOption, w.envelope_eq, w.decoded, w.last, ho]

end DualCurveSecurity.Strong.First
