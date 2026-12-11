module

public import DualCurveSecurity.First.FullDomination
public import DualCurveSecurity.First.Freshness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁]

omit [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)] in
theorem second_combine (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerSecond b).run s)) : z.2.combine = s.combine := by
  cases hc : s.second.lookup b with
  | some h =>
    have he : (answerSecond b).run s = pure (h, s) := by simp [answerSecond, StateT.run_bind, hc]
    rw [he, mem_support_pure_iff] at hz
    subst z
    rfl
  | none =>
    have he : (answerSecond b).run s =
        (fun h => (h, { s with second := s.second.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl

theorem afterFirst_fault_probability (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (response : F₁) (h₂ h₁ : Challenge)
    (s : State) (hs : s.badSim = false) :
    Pr{let z ← (simulateQ primitiveImpl
      ((afterFirst P x₂ y m e k₂ response false h₂ h₁).run s))}[z.2.badSim] =
      if (s.combine.lookup (P.combineForFirst
        (x₂.val • P.second.generator) y h₂ h₁)).isSome then 1 else 0 := by
  by_cases hc : (s.combine.lookup (P.combineForFirst
    (x₂.val • P.second.generator) y h₂ h₁)).isSome
  · simp [afterFirst, program, StateT.run_bind, hc]
  · simp [afterFirst, program, StateT.run_bind, hc, observe, recordCombine, hs]

theorem fresh_tail_fault (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (response : F₁) (s : State) (hs : s.badSim = false)
    (hc : s.first.lookup (innerInput P.encoding₁ r₁ y m) = none) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₂ y m e r₁ response).run s)}[z.2.badSim] ≤
      (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [tail_factor]
  have hold : (s.first.lookup (innerInput P.encoding₁ r₁ y m)).isSome = false := by simp [hc]
  simp only [hold]
  apply prEvent_bind_le_of_forall_le
  intro k₂
  apply prEvent_bind_le_of_forall_le_of_support
  intro z₁ hz₁
  have hz₁' := support_simulateQ_subset primitiveImpl _ hz₁
  have hfirst : z₁.2.first.lookup (innerInput P.encoding₁ r₁ y m) = none := by
    rw [(second_fields _ s z₁ hz₁').1, hc]
  have hbad : z₁.2.badSim = false := (second_fault _ s z₁ hz₁').trans hs
  have hcomb := second_combine _ s z₁ hz₁'
  have hdraw : simulateQ primitiveImpl ((answerFirst (innerInput P.encoding₁ r₁ y m)).run z₁.2) =
      (fun h => (h, recordFirst z₁.2 (innerInput P.encoding₁ r₁ y m) h true)) <$>
        ($ᵗ Challenge) := by
    simp [answerFirst, StateT.run_bind, hfirst, privateSample, observe]
  rw [hdraw, bind_map_left]
  dsimp only
  simp only [prEvent_norm]
  have he : Pr{let h₁ ← $ᵗ Challenge; let z ← (simulateQ primitiveImpl
      ((afterFirst P x₂ y m e k₂ response false z₁.1 h₁).run
        (recordFirst z₁.2 (innerInput P.encoding₁ r₁ y m) h₁ true)))}[z.2.badSim] =
      Pr{let h₁ ← $ᵗ Challenge}[(s.combine.lookup (P.combineForFirst
        (x₂.val • P.second.generator) y z₁.1 h₁)).isSome] := by
    have hp := prEvent_bind_congr_of_forall ($ᵗ Challenge)
      (fun h₁ => simulateQ primitiveImpl ((afterFirst P x₂ y m e k₂ response false z₁.1 h₁).run
        (recordFirst z₁.2 (innerInput P.encoding₁ r₁ y m) h₁ true)))
      (fun h₁ => pure h₁ : Challenge → ProbComp Challenge)
      (fun _ z => z.2.badSim = true)
      (fun _ h₁ => (s.combine.lookup (P.combineForFirst
        (x₂.val • P.second.generator) y z₁.1 h₁)).isSome = true) (by
        intro h₁
        rw [afterFirst_fault_probability P x₂ y m e k₂ response z₁.1 h₁
          (recordFirst z₁.2 (innerInput P.encoding₁ r₁ y m) h₁ true) hbad]
        simp [recordFirst, hcomb])
    simpa only [prEvent_norm, pure_bind] using hp
  rw [he]
  exact old_combine_input P.encoding₂ P.encoding₁ _ _ z₁.1 s.combine

theorem nonzero_sign_failure_bound (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (s : State) (hs : s.badSim = false) (hy : x₁ • P.first.generator ≠ 0) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x₂ x₁ m).run s)}[z.2.badSim] ≤
      (s.first.values.length : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞) +
        (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [nonzero_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp [hm, hs]
  · rw [ite_eq_right hm]
    apply prEvent_bind_le_of_forall_le
    intro e
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun k : Nonzero F₁ => (s.first.lookup (innerInput P.encoding₁
        (k.val • P.first.generator) (x₁ • P.first.generator) m)).isSome)
      (fun z : Envelope × State => z.2.badSim) (ε := (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
      (fun k _ hn => ?_)).trans (add_le_add ?_ le_rfl)
    · have hc : s.first.lookup (innerInput P.encoding₁
          (k.val • P.first.generator) (x₁ • P.first.generator) m) = none := by
        cases ht : s.first.lookup (innerInput P.encoding₁
          (k.val • P.first.generator) (x₁ • P.first.generator) m) with
        | none => rfl
        | some h => exact (hn (by simp [ht])).elim
      exact fresh_tail_fault P x₂ _ m e _ _ s hs hc
    · simpa only [ZMod.card] using old_inner_input P.first P.cyclic₁.injective P.encoding₁
        (x₁ • P.first.generator) m hy (not_not.mp hm) s.first

/-- Local new-failure charge, before conditioning on simulation or forgery
success. The single full/nonzero sampling loss is charged here. -/
theorem full_sign_failure_bound [DecidableEq A₁] (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (s : State) (hs : s.badSim = false) (hy : x₁ • P.first.generator ≠ 0) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₂ (x₁ • P.first.generator) m).run s)}[z.2.badSim] ≤
      (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ +
        (s.first.values.length : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞) +
        (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let nz := simulateQ primitiveImpl ((nonzeroSign P x₂ x₁ m).run s)
  let full := simulateQ primitiveImpl ((sign P x₂ (x₁ • P.first.generator) m).run s)
  have hc : Pr{let z ← nz}[¬ z.2.badSim] ≤ Pr{let z ← full}[¬ z.2.badSim] +
      (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ :=
    (prEvent_le_prEvent_add_measureETVDist nz full _ Measurable.of_discrete).trans
      (add_le_add le_rfl (sign_nonzero_tv P x₂ x₁ m s))
  have hr := Sampling.reverse_event_bound nz full (RealEnvelope.n₁ : ℝ≥0∞)⁻¹
    (fun z => z.2.badSim = true) hc
  refine (hr.trans (add_le_add (nonzero_sign_failure_bound P x₂ x₁ m s hs hy) le_rfl)).trans
    (le_of_eq ?_)
  ac_rfl

end DualCurveSecurity.FirstReduction
