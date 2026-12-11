module

public import DualCurveSecurity.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem sign_history (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) :
    StateT.PreservesInv (sign P x₂ y m) History := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ _ (privateSample_history _)
    intro e
    apply StateT.preservesInv_bind _ _ _ (privateSample_history _)
    intro s₁
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ _ (modify_history (fun s => { s with badSim := true }) (fun _ hs => hs))
      intro _
      exact StateT.preservesInv_pure _ _
    · apply StateT.preservesInv_bind _ _ _ (privateSample_history _)
      intro k₂
      apply StateT.preservesInv_get_bind History
      intro before _
      apply StateT.preservesInv_bind _ _ _ (answerSecond_history _)
      intro h₂
      apply StateT.preservesInv_bind _ _ _ (answerFirst_history _)
      intro h₁
      split
      · apply StateT.preservesInv_bind _ _ _ (modify_history (fun s => { s with badSim := true }) (fun _ hs => hs))
        intro _
        exact StateT.preservesInv_pure _ _
      · apply StateT.preservesInv_bind _ _ _ (program_history _ _ _)
        intro ok
        split <;> exact StateT.preservesInv_pure _ _

omit [DecidableEq A₂] in
theorem handler_history (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) :
    QueryImpl.PreservesInv (handler P x₂ y) History :=
  (baseImpl_history true).add (fun m => sign_history P x₂ y m)

/-- The actual source program, not just the local table updates, returns a
consistent projected trace on every supported execution. -/
theorem main_consistent (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) (out : Output A₁) (h : out ∈ support (main P adv y)) :
    Fixing.Consistent out.state.trace := by
  rw [main] at h
  obtain ⟨x₂, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨result, hresult, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨last, hlast, hout⟩ := mem_support_bind_peel _ _ h
  rw [support_pure, Set.mem_singleton_iff] at hout
  subst out
  have hi := simulateQ_run_preservesInv _ History (handler_history P x₂ y)
    (adv.main (y, x₂.val • P.second.generator) x₂.val) {} history_empty result hresult
  exact (simulateQ_run_preservesInv _ History (baseImpl_history false) _ _ hi last hlast).consistent

end DualCurveSecurity.FirstReduction
