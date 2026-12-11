module

public import DualCurveSecurity.Strong.Second.CompanionOracle
public import DualCurveSecurity.SecondHazards

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed ENNReal
open DualCurveSecurity.SecondReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem companion_after_frame (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s₂ : F₂) (old : Bool) (h₁ h₂ : Challenge) :
    TableFrame companionTable (afterSecond P x₁ y m e k₁ s₂ old h₁ h₂) := by
  unfold afterSecond
  split
  · apply TableFrame.bind
    · apply TableFrame.modify
      intro t
      rfl
    · intro _
      exact TableFrame.pure companionTable _
  · apply (companion_program_frame _ _ _).bind
    intro ok
    split <;> exact TableFrame.pure companionTable _

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem companion_tail_collision (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) (s : State) (hs : s.first.values.Nodup) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₁ y m e r₂ s₂).run s)}[
      ¬ z.2.first.values.Nodup] ≤ (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [tail_factor]
  apply prEvent_bind_le_of_forall_le
  intro k₁
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun z : Challenge × State => ¬ z.2.first.values.Nodup)
    (fun z : Envelope × State => ¬ z.2.first.values.Nodup) ?_).trans
      (companion_first_collision s _ hs)
  intro z₁ _ hn
  have hf := (companion_second_frame (innerInput P.encoding₂ r₂ y m)).bind
    (fun h₂ => companion_after_frame P x₁ y m e k₁ s₂
      (s.second.lookup (innerInput P.encoding₂ r₂ y m)).isSome z₁.1 h₂)
  simpa only [StateT.run_bind, simulateQ_bind] using hf.event_zero z₁.2 (not_not.mp hn)

omit [DecidableEq A₁] in
theorem companion_sign_collision (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (s : State) (hs : s.first.values.Nodup) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₁ y m).run s)}[
      ¬ z.2.first.values.Nodup] ≤ (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [sign_factor]
  split
  · simp [hs]
  · apply prEvent_bind_le_of_forall_le
    intro e
    apply prEvent_bind_le_of_forall_le
    intro z
    cases z with
    | none => simp [signDispatch, hs]
    | some pair => exact companion_tail_collision P x₁ y m e pair.1 pair.2 s hs

omit [DecidableEq A₁] in
theorem companion_sign_grow (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) :
    TableGrow companionTable (sign P x₁ y m) 1 := by
  unfold sign
  split
  · exact TableGrow.pure companionTable _ _
  · apply TableGrow.then (TableGrow.lift companionTable _) (by omega)
    intro e
    apply TableGrow.then (TableGrow.lift companionTable _) (by omega)
    intro response
    dsimp only
    split
    · refine TableGrow.then (a := 0) ?_ (by omega) ?_
      · apply TableGrow.modify
        intro t
        exact ⟨le_rfl, le_rfl⟩
      · intro _
        exact TableGrow.pure companionTable _ _
    · apply TableGrow.then (TableGrow.lift companionTable _) (by omega)
      intro k₁
      apply TableGrow.then (TableGrow.get companionTable) (by omega)
      intro before
      apply TableGrow.then (companion_first_grow _) (by omega)
      intro h₁
      apply TableGrow.then ((companion_second_frame _).grow 0) (by omega)
      intro h₂
      split
      · refine TableGrow.then (a := 0) ?_ (by omega) ?_
        · apply TableGrow.modify
          intro t
          exact ⟨le_rfl, le_rfl⟩
        · intro _
          exact TableGrow.pure companionTable _ _
      · apply TableGrow.then ((companion_program_frame _ _ _).grow 0) (by omega)
        intro ok
        split <;> exact TableGrow.pure companionTable _ _

end DualCurveSecurity.Strong.Second
