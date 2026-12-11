module

public import DualCurveSecurity.First.Nonzero
public import DualCurveSecurity.First.ManagedFlags
public import VCVio.OracleComp.QueryTracking.QueryBound.Hazard

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem afterFirst_flags (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (s₁ : F₁) (old : Bool) (h₂ h₁ : Challenge) :
    FlagsFrame (afterFirst P x₂ y m e k₂ s₁ old h₂ h₁) := by
  unfold afterFirst
  split
  · refine FlagsFrame.bind ?_ (fun _ => FlagsFrame.pure _)
    apply FlagsFrame.modify
    intro s
    exact ⟨rfl, rfl⟩
  · apply (program_flags _ _ _).bind
    intro ok
    split <;> exact FlagsFrame.pure _

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem tail_factor (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) (s : State) :
    simulateQ primitiveImpl ((signTail P x₂ y m e r₁ s₁).run s) = (do
      let k₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
      let z₁ ← simulateQ primitiveImpl ((answerSecond
        (innerInput P.encoding₂ (k₂.val • P.second.generator) (x₂.val • P.second.generator) m)).run s)
      let z₂ ← simulateQ primitiveImpl ((answerFirst (innerInput P.encoding₁ r₁ y m)).run z₁.2)
      simulateQ primitiveImpl ((afterFirst P x₂ y m e k₂ s₁
        (s.first.lookup (innerInput P.encoding₁ r₁ y m)).isSome z₁.1 z₂.1).run z₂.2)) := by
  simp [signTail, StateT.run_bind, privateSample]

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem tail_marker_bound (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) (s : State)
    (flag : State → Bool) (weight : State → ℝ≥0∞)
    (hflag : ∀ a b, FlagsEqual a b → flag a = flag b)
    (hweight : ∀ a b, a.first = b.first → a.combineFields = b.combineFields → weight a = weight b)
    (hfirst : ∀ t b, flag t = false →
      Pr{let z ← simulateQ primitiveImpl ((answerFirst b).run t)}[flag z.2] ≤ weight t)
    (hs : flag s = false) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₂ y m e r₁ s₁).run s)}[flag z.2] ≤
      weight s := by
  rw [tail_factor]
  apply prEvent_bind_le_of_forall_le
  intro k₂
  apply prEvent_bind_le_of_forall_le_of_support
  intro z₁ hz₁
  have hf := second_fields _ s z₁ (support_simulateQ_subset _ _ hz₁)
  have hz : flag z₁.2 = false := (hflag s z₁.2 hf.2.2).symm.trans hs
  have hw : weight z₁.2 = weight s := hweight z₁.2 s hf.1 hf.2.1
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun z : Challenge × State => flag z.2)
    (fun z : Envelope × State => flag z.2)
    (fun z₂ _ hn => ?_)).trans ((hfirst z₁.2 _ hz).trans (le_of_eq hw))
  have hn' : flag z₂.2 = false := Bool.eq_false_iff.mpr hn
  exact (afterFirst_flags P x₂ y m e k₂ s₁ _ _ _).event_zero z₂.2 flag hflag hn'

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem tail_collision (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) (s : State) (hs : s.collision = false) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₂ y m e r₁ s₁).run s)}[z.2.collision] ≤
      (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply tail_marker_bound P x₂ y m e r₁ s₁ s (fun t => t.collision)
    (fun t => (t.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.1) _ first_collision hs
  intro a b hab _
  rw [hab]

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem tail_late (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) (s : State) (hs : s.late = false) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₂ y m e r₁ s₁).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply tail_marker_bound P x₂ y m e r₁ s₁ s (fun t => t.late)
    (fun t => (t.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.2) _ first_late hs
  intro a b _ hab
  rw [hab]

omit [DecidableEq A₂] in
theorem sign_marker_bound (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) (s : State)
    (flag : State → Bool) (weight : State → ℝ≥0∞)
    (hflag : ∀ a b, FlagsEqual a b → flag a = flag b)
    (hweight : ∀ a b, a.first = b.first → a.combineFields = b.combineFields → weight a = weight b)
    (hfirst : ∀ t b, flag t = false →
      Pr{let z ← simulateQ primitiveImpl ((answerFirst b).run t)}[flag z.2] ≤ weight t)
    (hs : flag s = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₂ y m).run s)}[flag z.2] ≤ weight s := by
  rw [sign_factor]
  split
  · simp [hs]
  · apply prEvent_bind_le_of_forall_le
    intro e
    apply prEvent_bind_le_of_forall_le
    intro z
    cases z with
    | none =>
      have hf : FlagsFrame (signDispatch P x₂ y m e none) := by
        apply FlagsFrame.bind
        · apply FlagsFrame.modify
          intro t
          exact ⟨rfl, rfl⟩
        · intro _
          exact FlagsFrame.pure _
      rw [hf.event_zero s flag hflag hs]
      exact zero_le
    | some pair =>
      exact tail_marker_bound P x₂ y m e pair.1 pair.2 s
        flag weight hflag hweight hfirst hs

omit [DecidableEq A₂] in
theorem sign_collision (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (s : State) (hs : s.collision = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₂ y m).run s)}[z.2.collision] ≤
      (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply sign_marker_bound P x₂ y m s (fun t => t.collision)
    (fun t => (t.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.1) _ first_collision hs
  intro a b hab _
  rw [hab]

omit [DecidableEq A₂] in
theorem sign_late (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (s : State) (hs : s.late = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₂ y m).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply sign_marker_bound P x₂ y m s (fun t => t.late)
    (fun t => (t.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.2) _ first_late hs
  intro a b _ hab
  rw [hab]

end DualCurveSecurity.FirstReduction
