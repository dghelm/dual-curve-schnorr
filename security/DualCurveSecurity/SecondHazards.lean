module

public import DualCurveSecurity.SecondNonzero
public import DualCurveSecurity.ManagedFlags
public import VCVio.OracleComp.QueryTracking.QueryBound.Hazard

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem afterSecond_flags (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s₂ : F₂) (old : Bool) (h₁ h₂ : Challenge) :
    FlagsFrame (afterSecond P x₁ y m e k₁ s₂ old h₁ h₂) := by
  unfold afterSecond
  split
  · refine FlagsFrame.bind ?_ (fun _ => FlagsFrame.pure _)
    apply FlagsFrame.modify
    intro s
    exact ⟨rfl, rfl⟩
  · apply (program_flags _ _ _).bind
    intro ok
    split <;> exact FlagsFrame.pure _

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem tail_factor (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) (s : State) :
    simulateQ primitiveImpl ((signTail P x₁ y m e r₂ s₂).run s) = (do
      let k₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      let z₁ ← simulateQ primitiveImpl ((answerFirst
        (innerInput P.encoding₁ (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)).run s)
      let z₂ ← simulateQ primitiveImpl ((answerSecond (innerInput P.encoding₂ r₂ y m)).run z₁.2)
      simulateQ primitiveImpl ((afterSecond P x₁ y m e k₁ s₂
        (s.second.lookup (innerInput P.encoding₂ r₂ y m)).isSome z₁.1 z₂.1).run z₂.2)) := by
  simp [signTail, StateT.run_bind, privateSample]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem tail_marker_bound (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) (s : State)
    (flag : State → Bool) (weight : State → ℝ≥0∞)
    (hflag : ∀ a b, FlagsEqual a b → flag a = flag b)
    (hweight : ∀ a b, a.second = b.second → a.combineFields = b.combineFields → weight a = weight b)
    (hsecond : ∀ t b, flag t = false →
      Pr{let z ← simulateQ primitiveImpl ((answerSecond b).run t)}[flag z.2] ≤ weight t)
    (hs : flag s = false) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₁ y m e r₂ s₂).run s)}[flag z.2] ≤
      weight s := by
  rw [tail_factor]
  apply prEvent_bind_le_of_forall_le
  intro k₁
  apply prEvent_bind_le_of_forall_le_of_support
  intro z₁ hz₁
  have hf := first_fields _ s z₁ (support_simulateQ_subset _ _ hz₁)
  have hz : flag z₁.2 = false := (hflag s z₁.2 hf.2.2).symm.trans hs
  have hw : weight z₁.2 = weight s := hweight z₁.2 s hf.1 hf.2.1
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun z : Challenge × State => flag z.2)
    (fun z : Envelope × State => flag z.2)
    (fun z₂ _ hn => ?_)).trans ((hsecond z₁.2 _ hz).trans (le_of_eq hw))
  have hn' : flag z₂.2 = false := Bool.eq_false_iff.mpr hn
  exact (afterSecond_flags P x₁ y m e k₁ s₂ _ _ _).event_zero z₂.2 flag hflag hn'

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem tail_collision (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) (s : State) (hs : s.collision = false) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₁ y m e r₂ s₂).run s)}[z.2.collision] ≤
      (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply tail_marker_bound P x₁ y m e r₂ s₂ s (fun t => t.collision)
    (fun t => (t.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.1) _ second_collision hs
  intro a b hab _
  rw [hab]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem tail_late (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) (s : State) (hs : s.late = false) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₁ y m e r₂ s₂).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply tail_marker_bound P x₁ y m e r₂ s₂ s (fun t => t.late)
    (fun t => (t.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.2) _ second_late hs
  intro a b _ hab
  rw [hab]

omit [DecidableEq A₁] in
theorem sign_marker_bound (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) (s : State)
    (flag : State → Bool) (weight : State → ℝ≥0∞)
    (hflag : ∀ a b, FlagsEqual a b → flag a = flag b)
    (hweight : ∀ a b, a.second = b.second → a.combineFields = b.combineFields → weight a = weight b)
    (hsecond : ∀ t b, flag t = false →
      Pr{let z ← simulateQ primitiveImpl ((answerSecond b).run t)}[flag z.2] ≤ weight t)
    (hs : flag s = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₁ y m).run s)}[flag z.2] ≤ weight s := by
  rw [sign_factor]
  split
  · simp [hs]
  · apply prEvent_bind_le_of_forall_le
    intro e
    apply prEvent_bind_le_of_forall_le
    intro z
    cases z with
    | none =>
      have hf : FlagsFrame (signDispatch P x₁ y m e none) := by
        apply FlagsFrame.bind
        · apply FlagsFrame.modify
          intro t
          exact ⟨rfl, rfl⟩
        · intro _
          exact FlagsFrame.pure _
      rw [hf.event_zero s flag hflag hs]
      exact zero_le
    | some pair =>
      exact tail_marker_bound P x₁ y m e pair.1 pair.2 s
        flag weight hflag hweight hsecond hs

omit [DecidableEq A₁] in
theorem sign_collision (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (s : State) (hs : s.collision = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₁ y m).run s)}[z.2.collision] ≤
      (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply sign_marker_bound P x₁ y m s (fun t => t.collision)
    (fun t => (t.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.1) _ second_collision hs
  intro a b hab _
  rw [hab]

omit [DecidableEq A₁] in
theorem sign_late (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (s : State) (hs : s.late = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₁ y m).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  apply sign_marker_bound P x₁ y m s (fun t => t.late)
    (fun t => (t.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
    (fun _ _ h => h.2) _ second_late hs
  intro a b _ hab
  rw [hab]

end DualCurveSecurity.SecondReduction
