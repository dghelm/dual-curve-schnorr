module

public import DualCurveSecurity.SecondReduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] in
theorem sign_history (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) :
    StateT.PreservesInv (sign P x₁ y m) History := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ _ (privateSample_history _)
    intro e
    apply StateT.preservesInv_bind _ _ _ (privateSample_history _)
    intro s₂
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ _ (modify_history (fun s => { s with badSim := true }) (fun _ hs => hs))
      intro _
      exact StateT.preservesInv_pure _ _
    · apply StateT.preservesInv_bind _ _ _ (privateSample_history _)
      intro k₁
      apply StateT.preservesInv_get_bind History
      intro before _
      apply StateT.preservesInv_bind _ _ _ (answerFirst_history _)
      intro h₁
      apply StateT.preservesInv_bind _ _ _ (answerSecond_history _)
      intro h₂
      split
      · apply StateT.preservesInv_bind _ _ _ (modify_history (fun s => { s with badSim := true }) (fun _ hs => hs))
        intro _
        exact StateT.preservesInv_pure _ _
      · apply StateT.preservesInv_bind _ _ _ (program_history _ _ _)
        intro ok
        split <;> exact StateT.preservesInv_pure _ _

omit [DecidableEq A₁] in
theorem handler_history (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (handler P x₁ y) History :=
  (baseImpl_history true).add (fun m => sign_history P x₁ y m)

/-- The actual source program, not just the local table updates, returns a
consistent projected trace on every supported execution. -/
theorem main_consistent (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (out : Output A₂) (h : out ∈ support (main P adv y)) :
    Fixing.Consistent out.state.trace := by
  rw [main] at h
  obtain ⟨x₁, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨result, hresult, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨last, hlast, hout⟩ := mem_support_bind_peel _ _ h
  rw [support_pure, Set.mem_singleton_iff] at hout
  subst out
  have hi := simulateQ_run_preservesInv _ History (handler_history P x₁ y)
    (adv.main (x₁.val • P.first.generator, y) x₁.val) {} history_empty result hresult
  exact (simulateQ_run_preservesInv _ History (baseImpl_history false) _ _ hi last hlast).consistent

end DualCurveSecurity.SecondReduction
