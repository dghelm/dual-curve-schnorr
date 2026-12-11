module

public import DualCurveSecurity.Source.Reduction.Second.Returned
public import DualCurveSecurity.Source.Reduction.Second.Reachability

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The final raw challenge was defined by verification rather than a focus or
programmed signing cell. Its probability charge is a separate Unq lemma. -/
def VerifierCell (s : State) : Prop :=
  ∃ input e, s.lastCombine = some input ∧ s.cache.lookup input = some (e, .verification)

/-- Clean classification BEFORE imposing any game freshness predicate. The
single global non64 collision event serves K and SUF without double charging. -/
theorem verified_selected_or_replay_or_guess (P : Parameters A₁ A₂)
    (honest other : A₁) (y : A₂) (m : Message) (bs : Envelope) (s t : State)
    (hv : (true, t) ∈ support ((simulateQ (baseImpl .second false) (Source.verify P (other, y) m bs)).run s))
    (hg : ReturnedGood P (honest, y) t) (hi : (innerTable t.cache).AnswerInjective)
    (hinner : NoInner64 t) (hb : t.badSim = false) (hc : t.collision = false) (hl : t.late = false) :
    (select P (other, y) m bs true t).isSome ∨ VerifierCell t ∨
      (other = honest ∧ SignatureAlg.signingLogContains t.replyLog m bs = true) := by
  obtain ⟨w⟩ := verify_success_witness .second P (other, y) m bs s t hv
  obtain ⟨o, ho⟩ := w.cache
  cases o with
  | inner => exact (hinner _ _ (Source.combineInput_length _ _) ho).elim
  | signing =>
    have h := signing_cell_replay .second P (honest, y) (other, y) m bs s t w hg hi ho
    exact Or.inr (Or.inr ⟨congrArg Prod.fst h.1, h.2⟩)
  | verification => exact Or.inr (Or.inl ⟨_, _, w.last, ho⟩)
  | adversary ordinal position =>
    left
    simp [select, Except.toOption, hb, hc, hl, w.envelope_eq, w.decoded, w.last, ho]

/-- ONE event inclusion excludes both K win branches, with zero branch-split
loss. Quantitative bad-event bounds are required separately. -/
theorem verified_K_selected_or_guess (P : Parameters A₁ A₂)
    (honest other : A₁) (y : A₂) (m : Message) (bs : Envelope) (s t : State)
    (hv : (true, t) ∈ support ((simulateQ (baseImpl .second false) (Source.verify P (other, y) m bs)).run s))
    (hg : ReturnedGood P (honest, y) t) (hi : (innerTable t.cache).AnswerInjective)
    (hinner : NoInner64 t) (hb : t.badSim = false) (hc : t.collision = false) (hl : t.late = false)
    (hf : other ≠ honest ∨ t.replyLog.wasQueried m = false) :
    (select P (other, y) m bs true t).isSome ∨ VerifierCell t := by
  rcases verified_selected_or_replay_or_guess P honest other y m bs s t hv hg hi hinner hb hc hl with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rcases hf with hne | hfresh
    · exact (hne h.1).elim
    · have hq := SignatureAlg.wasQueried_eq_true_of_signingLogContains_eq_true t.replyLog m bs h.2
      exact (Bool.false_ne_true (hfresh.symm.trans hq)).elim

end DualCurveSecurity.Source.Reduction.Second
