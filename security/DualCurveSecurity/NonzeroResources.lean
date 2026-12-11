module

public import DualCurveSecurity.NonzeroSupport
public import DualCurveSecurity.CombineAccounting

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

theorem afterSecond_growth (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s₂ : F₂) (old : Bool) (h₁ h₂ : Challenge) :
    Grow (afterSecond P x₁ y m e k₁ s₂ old h₁ h₂) 0 1 := by
  unfold afterSecond
  split
  · refine Grow.then (a := 0) (b := 0) ?_ (by omega) (by omega) (fun _ => Grow.pure _ _ _)
    apply Grow.modify
    intro t
    exact SizeBounds.refl t _ _
  · apply Grow.then (program_grow _ _ _) (by omega) (by omega)
    intro ok
    split <;> exact Grow.pure _ _ _

theorem tail_growth (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) : Grow (signTail P x₁ y m e r₂ s₂) 1 1 := by
  unfold signTail
  apply Grow.then (privateSample_grow _) (by omega) (by omega)
  intro k₁
  apply Grow.then Grow.get (by omega) (by omega)
  intro before
  apply Grow.then (first_grow _) (by omega) (by omega)
  intro h₁
  apply Grow.then (second_grow _) (by omega) (by omega)
  intro h₂
  exact afterSecond_growth P x₁ y m e k₁ s₂ _ h₁ h₂

theorem nonzero_sign_growth (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) :
    Grow (nonzeroSign P x₁ x₂ m) 1 1 := by
  unfold nonzeroSign
  split
  · exact Grow.pure _ _ _
  · apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro e
    apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro k₂
    exact tail_growth P x₁ _ m e _ _

theorem afterSecond_keys (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s₂ : F₂) (old : Bool) (h₁ h₂ : Challenge) :
    KeyGrow (afterSecond P x₁ y m e k₁ s₂ old h₁ h₂) 1 := by
  unfold afterSecond
  split
  · refine KeyGrow.then (n := 0) ?_ (by omega) (fun _ => KeyGrow.pure _ _)
    apply KeyGrow.modify
    intro t
    exact ⟨le_rfl, le_rfl⟩
  · apply KeyGrow.then (program_keys _ _ _) (by omega)
    intro ok
    split <;> exact KeyGrow.pure _ _

theorem tail_keys (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) : KeyGrow (signTail P x₁ y m e r₂ s₂) 1 := by
  unfold signTail
  apply KeyGrow.then (privateSample_keys _) (by omega)
  intro k₁
  apply KeyGrow.then KeyGrow.get (by omega)
  intro before
  apply KeyGrow.then (first_keys _) (by omega)
  intro h₁
  apply KeyGrow.then (second_keys _) (by omega)
  intro h₂
  exact afterSecond_keys P x₁ y m e k₁ s₂ _ h₁ h₂

theorem nonzero_sign_keys (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) :
    KeyGrow (nonzeroSign P x₁ x₂ m) 1 := by
  unfold nonzeroSign
  split
  · exact KeyGrow.pure _ _
  · apply KeyGrow.then (privateSample_keys _) (by omega)
    intro e
    apply KeyGrow.then (privateSample_keys _) (by omega)
    intro k₂
    exact tail_keys P x₁ _ m e _ _

theorem nonzero_sign_marker (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) (s : State)
    (flag : State → Bool) (weight : State → ℝ≥0∞)
    (hflag : ∀ a b, FlagsEqual a b → flag a = flag b)
    (hweight : ∀ a b, a.second = b.second → a.combineFields = b.combineFields → weight a = weight b)
    (hsecond : ∀ t b, flag t = false →
      Pr{let z ← simulateQ primitiveImpl ((answerSecond b).run t)}[flag z.2] ≤ weight t)
    (hs : flag s = false) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s)}[flag z.2] ≤ weight s := by
  rw [nonzero_sign_factor]
  split
  · simp [hs]
  · apply prEvent_bind_le_of_forall_le
    intro e
    apply prEvent_bind_le_of_forall_le
    intro k₂
    exact tail_marker_bound P x₁ _ m e _ _ s flag weight hflag hweight hsecond hs

noncomputable def nonzeroRawHandler (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) : QueryImpl SigningBase Run :=
  baseImpl true + nonzeroSign P x₁ x₂

theorem nonzero_handler_growth (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (q : SigningBase.Domain) : Grow (nonzeroRawHandler P x₁ x₂ q)
      (if innerCharged q then 1 else 0) (if combineCharged q then 1 else 0) := by
  rcases q with (q | (b | (b | b))) | m
  · exact Grow.lift _
  · exact first_grow b
  · exact second_grow b
  · exact combine_grow true b
  · exact nonzero_sign_growth P x₁ x₂ m

theorem nonzero_handler_keys (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (q : SigningBase.Domain) : KeyGrow (nonzeroRawHandler P x₁ x₂ q)
      (if combineCharged q then 1 else 0) := by
  rcases q with (q | (b | (b | b))) | m
  · exact KeyGrow.lift _
  · exact first_keys b
  · exact second_keys b
  · exact combiner_keys true b
  · exact nonzero_sign_keys P x₁ x₂ m

end DualCurveSecurity.SecondReduction
