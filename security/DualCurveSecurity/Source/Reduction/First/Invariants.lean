module

public import DualCurveSecurity.Source.Reduction.First.Source
public import DualCurveSecurity.Source.Reduction.Invariants

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable {Inv : Managed.State → Prop}

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_invariant (I : Managed.InvariantRules Inv)
    (P : Parameters A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r : A₁) (response : F₁) :
    StateT.PreservesInv (signTail P x₂ y m e r response) (fun s => Inv (safetyView s)) := by
  unfold signTail
  apply StateT.preservesInv_bind _ _ _ (privateSample_invariant _)
  intro k
  apply StateT.preservesInv_get_bind
  intro before _
  split
  · exact fail_invariant m
  · apply StateT.preservesInv_bind _ _ _ (hash_invariant I _ _ _)
    intro h
    apply StateT.preservesInv_bind _ _ _ (hash_invariant I _ _ _)
    intro h'
    exact program_invariant I _ _

omit [DecidableEq A₂] in
theorem sign_invariant (I : Managed.InvariantRules Inv)
    (P : Parameters A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) :
    StateT.PreservesInv (sign P x₂ y m) (fun s => Inv (safetyView s)) := by
  unfold sign
  split
  · exact returnReply_invariant m none
  · split
    · exact fail_invariant m
    · apply StateT.preservesInv_bind _ _ _ (privateSample_invariant _)
      intro e
      apply StateT.preservesInv_bind _ _ _ (privateSample_invariant _)
      intro response
      dsimp only
      split
      · exact fail_invariant m
      · exact signTail_invariant I P x₂ y m e _ response

omit [DecidableEq A₂] in
theorem handler_invariant (I : Managed.InvariantRules Inv)
    (P : Parameters A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) :
    QueryImpl.PreservesInv (handler P x₂ y) (fun s => Inv (safetyView s)) :=
  (base_invariant I _ _).add (fun m => sign_invariant I P x₂ y m)

theorem finish_invariant (I : Managed.InvariantRules Inv)
    (P : Parameters A₁ A₂) (y : A₁) (r : A₂ × Message × Envelope)
    (s : State) (hs : Inv (safetyView s)) (out : Output A₁)
    (hout : out ∈ support (finish P y r s)) : Inv (safetyView out.state) := by
  rw [finish] at hout
  obtain ⟨z, hz, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  exact simulateQ_run_preservesInv _ _ (base_invariant I _ _) _ _ hs z hz

theorem main_invariant (I : Managed.InvariantRules Inv) (hzero : Inv {})
    (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) (out : Output A₁) (hout : out ∈ support (main P adv y)) :
    Inv (safetyView out.state) := by
  rw [main] at hout
  obtain ⟨x, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨z, hz, hout⟩ := mem_support_bind_peel _ _ hout
  have hstate := simulateQ_run_preservesInv _ _ (handler_invariant I P x y) _ {} (show Inv (safetyView {}) from hzero) z hz
  exact finish_invariant I P y z.1 z.2 hstate out hout

theorem main_consistent (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) (out : Output A₁) (hout : out ∈ support (main P adv y)) :
    Fixing.Consistent out.state.trace :=
  (main_invariant historyRules Managed.history_empty P adv y out hout).consistent

theorem main_no_collision (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) (out : Output A₁) (hout : out ∈ support (main P adv y))
    (hclear : out.state.collision = false) : (innerTable out.state.cache).AnswerInjective :=
  (main_invariant Managed.collisionRules Managed.collisionState_empty P adv y out hout).2 hclear

theorem main_no_late (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) (out : Output A₁) (hout : out ∈ support (main P adv y))
    (hclear : out.state.late = false) : ¬ Fixing.LateFirstPreimage out.state.trace :=
  (main_invariant Managed.lateRules Managed.lateState_empty P adv y out hout).2.2 hclear

end DualCurveSecurity.Source.Reduction.First
