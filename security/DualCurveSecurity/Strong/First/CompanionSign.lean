module

public import DualCurveSecurity.Strong.First.CompanionOracle
public import DualCurveSecurity.First.Hazards

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem companion_after_frame (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (s₁ : F₁) (old : Bool) (h₂ h₁ : Challenge) :
    TableFrame companionTable (afterFirst P x₂ y m e k₂ s₁ old h₂ h₁) := by
  unfold afterFirst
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

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem companion_tail_collision (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) (s : State) (hs : s.second.values.Nodup) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₂ y m e r₁ s₁).run s)}[
      ¬ z.2.second.values.Nodup] ≤ (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [tail_factor]
  apply prEvent_bind_le_of_forall_le
  intro k₂
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun z : Challenge × State => ¬ z.2.second.values.Nodup)
    (fun z : Envelope × State => ¬ z.2.second.values.Nodup) ?_).trans
      (companion_second_collision s _ hs)
  intro z₂ _ hn
  have hf := (companion_first_frame (innerInput P.encoding₁ r₁ y m)).bind
    (fun h₁ => companion_after_frame P x₂ y m e k₂ s₁
      (s.first.lookup (innerInput P.encoding₁ r₁ y m)).isSome z₂.1 h₁)
  simpa only [StateT.run_bind, simulateQ_bind] using hf.event_zero z₂.2 (not_not.mp hn)

omit [DecidableEq A₂] in
theorem companion_sign_collision (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (s : State) (hs : s.second.values.Nodup) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₂ y m).run s)}[
      ¬ z.2.second.values.Nodup] ≤ (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [sign_factor]
  split
  · simp [hs]
  · apply prEvent_bind_le_of_forall_le
    intro e
    apply prEvent_bind_le_of_forall_le
    intro z
    cases z with
    | none => simp [signDispatch, hs]
    | some pair => exact companion_tail_collision P x₂ y m e pair.1 pair.2 s hs

omit [DecidableEq A₂] in
theorem companion_sign_grow (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) :
    TableGrow companionTable (sign P x₂ y m) 1 := by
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
      intro k₂
      apply TableGrow.then (TableGrow.get companionTable) (by omega)
      intro before
      apply TableGrow.then (companion_second_grow _) (by omega)
      intro h₂
      apply TableGrow.then ((companion_first_frame _).grow 0) (by omega)
      intro h₁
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

end DualCurveSecurity.Strong.First
