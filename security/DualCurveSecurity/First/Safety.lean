module

public import DualCurveSecurity.First.Invariants
public import DualCurveSecurity.First.TraceSafety
public import DualCurveSecurity.First.LateSafety

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]
variable {Inv : State → Prop}

omit [DecidableEq A₂] in
theorem sign_invariant (I : InvariantRules Inv) (P : Suite A₁ A₂)
    (x₂ : Nonzero F₂) (y : A₁) (m : Message) : StateT.PreservesInv (sign P x₂ y m) Inv := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ _ (privateSample_inv Inv _)
    intro e
    apply StateT.preservesInv_bind _ _ _ (privateSample_inv Inv _)
    intro s₁
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ _
        (modify_inv Inv (fun s => { s with badSim := true })
          (fun s hs => I.frame s _ rfl rfl rfl rfl rfl hs))
      intro _
      exact StateT.preservesInv_pure _ _
    · apply StateT.preservesInv_bind _ _ _ (privateSample_inv Inv _)
      intro k₂
      apply StateT.preservesInv_get_bind Inv
      intro before _
      apply StateT.preservesInv_bind _ _ _ (I.second _)
      intro h₂
      apply StateT.preservesInv_bind _ _ _ (I.first _)
      intro h₁
      split
      · apply StateT.preservesInv_bind _ _ _
          (modify_inv Inv (fun s => { s with badSim := true })
            (fun s hs => I.frame s _ rfl rfl rfl rfl rfl hs))
        intro _
        exact StateT.preservesInv_pure _ _
      · apply StateT.preservesInv_bind _ _ _ (I.program_inv _ _ _)
        intro ok
        split <;> exact StateT.preservesInv_pure _ _

omit [DecidableEq A₂] in
theorem handler_invariant (I : InvariantRules Inv) (P : Suite A₁ A₂)
    (x₂ : Nonzero F₂) (y : A₁) : QueryImpl.PreservesInv (handler P x₂ y) Inv :=
  (I.base true).add (fun m => sign_invariant I P x₂ y m)

theorem main_invariant (I : InvariantRules Inv) (hinit : Inv {}) (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) (out : Output A₁) (h : out ∈ support (main P adv y)) : Inv out.state := by
  rw [main] at h
  obtain ⟨x₂, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨result, hresult, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨last, hlast, hout⟩ := mem_support_bind_peel _ _ h
  rw [support_pure, Set.mem_singleton_iff] at hout
  subst out
  have hi := simulateQ_run_preservesInv _ Inv (handler_invariant I P x₂ y)
    (adv.main (y, x₂.val • P.second.generator) x₂.val) {} hinit result hresult
  exact simulateQ_run_preservesInv _ Inv (I.base false) _ _ hi last hlast

theorem main_no_collision (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) (out : Output A₁) (h : out ∈ support (main P adv y))
    (hf : out.state.collision = false) : ¬ Fixing.InnerCollision out.state.trace :=
  no_collision_of_flag out.state (by
    rw [main] at h
    obtain ⟨x₂, _, h⟩ := mem_support_bind_peel _ _ h
    obtain ⟨result, hr, h⟩ := mem_support_bind_peel _ _ h
    obtain ⟨last, hl, ho⟩ := mem_support_bind_peel _ _ h
    rw [support_pure, Set.mem_singleton_iff] at ho
    subst out
    have hi := simulateQ_run_preservesInv _ History (handler_history P x₂ y)
      _ {} history_empty result hr
    exact simulateQ_run_preservesInv _ History (baseImpl_history false) _ _ hi last hl)
    (main_invariant collisionRules collisionState_empty P adv y out h) hf

theorem main_no_late (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) (out : Output A₁) (h : out ∈ support (main P adv y))
    (hf : out.state.late = false) : ¬ Fixing.LateFirstPreimage out.state.trace :=
  (main_invariant lateRules lateState_empty P adv y out h).2.2 hf

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem select_safe_flags (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (verified : Bool) (s : State) (c : Candidate A₁)
    (h : select P pk m bs verified s = some c) : s.collision = false ∧ s.late = false := by
  unfold select at h
  split at h
  · cases h
  next hf =>
    constructor
    · apply Bool.eq_false_iff.mpr
      intro hc
      exact hf (by simp [hc])
    · apply Bool.eq_false_iff.mpr
      intro hl
      exact hf (by simp [hl])

/-- Both bad trace events are excluded by the source selector, before the
forking bound is applied. These are actual source invariants, not hypotheses
conditioned on successful replay. -/
theorem main_selected_safe (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) (out : Output A₁) (h : out ∈ support (main P adv y)) (c : Candidate A₁)
    (hc : out.selected = some c) :
    Fixing.Consistent out.state.trace ∧ ¬ Fixing.InnerCollision out.state.trace ∧
      ¬ Fixing.LateFirstPreimage out.state.trace := by
  have hf : out.state.collision = false ∧ out.state.late = false := by
    rw [main] at h
    obtain ⟨x₂, _, h⟩ := mem_support_bind_peel _ _ h
    obtain ⟨result, _, h⟩ := mem_support_bind_peel _ _ h
    obtain ⟨last, _, ho⟩ := mem_support_bind_peel _ _ h
    rw [support_pure, Set.mem_singleton_iff] at ho
    subst out
    exact select_safe_flags P _ _ _ _ _ c hc
  exact ⟨main_consistent P adv y out h,
    main_no_collision P adv y out h hf.1, main_no_late P adv y out h hf.2⟩

end DualCurveSecurity.FirstReduction
