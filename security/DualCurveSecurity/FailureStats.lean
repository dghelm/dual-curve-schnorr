module

public import DualCurveSecurity.FullDomination
public import DualCurveSecurity.Freshness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
theorem first_combine (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerFirst b).run s)) : z.2.combine = s.combine := by
  cases hc : s.first.lookup b with
  | some h =>
    have he : (answerFirst b).run s = pure (h, s) := by simp [answerFirst, StateT.run_bind, hc]
    rw [he, mem_support_pure_iff] at hz
    subst z
    rfl
  | none =>
    have he : (answerFirst b).run s =
        (fun h => (h, { s with first := s.first.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl

theorem afterSecond_fault_probability (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (response : F₂) (h₁ h₂ : Challenge)
    (s : State) (hs : s.badSim = false) :
    Pr{let z ← (simulateQ primitiveImpl
      ((afterSecond P x₁ y m e k₁ response false h₁ h₂).run s))}[z.2.badSim] =
      if (s.combine.lookup (combineInput P.encoding₁ P.encoding₂
        (x₁.val • P.first.generator) y h₁ h₂)).isSome then 1 else 0 := by
  by_cases hc : (s.combine.lookup (combineInput P.encoding₁ P.encoding₂
    (x₁.val • P.first.generator) y h₁ h₂)).isSome
  · simp [afterSecond, program, StateT.run_bind, hc]
  · simp [afterSecond, program, StateT.run_bind, hc, observe, recordCombine, hs]

theorem fresh_tail_fault (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (response : F₂) (s : State) (hs : s.badSim = false)
    (hc : s.second.lookup (innerInput P.encoding₂ r₂ y m) = none) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₁ y m e r₂ response).run s)}[z.2.badSim] ≤
      (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [tail_factor]
  have hold : (s.second.lookup (innerInput P.encoding₂ r₂ y m)).isSome = false := by simp [hc]
  simp only [hold]
  apply prEvent_bind_le_of_forall_le
  intro k₁
  apply prEvent_bind_le_of_forall_le_of_support
  intro z₁ hz₁
  have hz₁' := support_simulateQ_subset primitiveImpl _ hz₁
  have hsecond : z₁.2.second.lookup (innerInput P.encoding₂ r₂ y m) = none := by
    rw [(first_fields _ s z₁ hz₁').1, hc]
  have hbad : z₁.2.badSim = false := (first_fault _ s z₁ hz₁').trans hs
  have hcomb := first_combine _ s z₁ hz₁'
  have hdraw : simulateQ primitiveImpl ((answerSecond (innerInput P.encoding₂ r₂ y m)).run z₁.2) =
      (fun h => (h, recordSecond z₁.2 (innerInput P.encoding₂ r₂ y m) h true)) <$>
        ($ᵗ Challenge) := by
    simp [answerSecond, StateT.run_bind, hsecond, privateSample, observe]
  rw [hdraw, bind_map_left]
  dsimp only
  simp only [prEvent_norm]
  have he : Pr{let h₂ ← $ᵗ Challenge; let z ← (simulateQ primitiveImpl
      ((afterSecond P x₁ y m e k₁ response false z₁.1 h₂).run
        (recordSecond z₁.2 (innerInput P.encoding₂ r₂ y m) h₂ true)))}[z.2.badSim] =
      Pr{let h₂ ← $ᵗ Challenge}[(s.combine.lookup (combineInput P.encoding₁ P.encoding₂
        (x₁.val • P.first.generator) y z₁.1 h₂)).isSome] := by
    have hp := prEvent_bind_congr_of_forall ($ᵗ Challenge)
      (fun h₂ => simulateQ primitiveImpl ((afterSecond P x₁ y m e k₁ response false z₁.1 h₂).run
        (recordSecond z₁.2 (innerInput P.encoding₂ r₂ y m) h₂ true)))
      (fun h₂ => pure h₂ : Challenge → ProbComp Challenge)
      (fun _ z => z.2.badSim = true)
      (fun _ h₂ => (s.combine.lookup (combineInput P.encoding₁ P.encoding₂
        (x₁.val • P.first.generator) y z₁.1 h₂)).isSome = true) (by
        intro h₂
        rw [afterSecond_fault_probability P x₁ y m e k₁ response z₁.1 h₂
          (recordSecond z₁.2 (innerInput P.encoding₂ r₂ y m) h₂ true) hbad]
        simp [recordSecond, hcomb])
    simpa only [prEvent_norm, pure_bind] using hp
  rw [he]
  exact old_combine_input P.encoding₁ P.encoding₂ _ _ z₁.1 s.combine

theorem nonzero_sign_failure_bound (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (s : State) (hs : s.badSim = false) (hy : x₂ • P.second.generator ≠ 0) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s)}[z.2.badSim] ≤
      (s.second.values.length : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) +
        (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [nonzero_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp [hm, hs]
  · rw [ite_eq_right hm]
    apply prEvent_bind_le_of_forall_le
    intro e
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun k : Nonzero F₂ => (s.second.lookup (innerInput P.encoding₂
        (k.val • P.second.generator) (x₂ • P.second.generator) m)).isSome)
      (fun z : Envelope × State => z.2.badSim) (ε := (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
      (fun k _ hn => ?_)).trans (add_le_add ?_ le_rfl)
    · have hc : s.second.lookup (innerInput P.encoding₂
          (k.val • P.second.generator) (x₂ • P.second.generator) m) = none := by
        cases ht : s.second.lookup (innerInput P.encoding₂
          (k.val • P.second.generator) (x₂ • P.second.generator) m) with
        | none => rfl
        | some h => exact (hn (by simp [ht])).elim
      exact fresh_tail_fault P x₁ _ m e _ _ s hs hc
    · simpa only [ZMod.card] using old_inner_input P.second P.cyclic₂.injective P.encoding₂
        (x₂ • P.second.generator) m hy (not_not.mp hm) s.second

/-- Local new-failure charge, before conditioning on simulation or forgery
success. The single full/nonzero sampling loss is charged here. -/
theorem full_sign_failure_bound [DecidableEq A₂] (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (s : State) (hs : s.badSim = false) (hy : x₂ • P.second.generator ≠ 0) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₁ (x₂ • P.second.generator) m).run s)}[z.2.badSim] ≤
      (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
        (s.second.values.length : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) +
        (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let nz := simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s)
  let full := simulateQ primitiveImpl ((sign P x₁ (x₂ • P.second.generator) m).run s)
  have hc : Pr{let z ← nz}[¬ z.2.badSim] ≤ Pr{let z ← full}[¬ z.2.badSim] +
      (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ :=
    (prEvent_le_prEvent_add_measureETVDist nz full _ Measurable.of_discrete).trans
      (add_le_add le_rfl (sign_nonzero_tv P x₁ x₂ m s))
  have hr := Sampling.reverse_event_bound nz full (RealEnvelope.n₂ : ℝ≥0∞)⁻¹
    (fun z => z.2.badSim = true) hc
  refine (hr.trans (add_le_add (nonzero_sign_failure_bound P x₁ x₂ m s hs hy) le_rfl)).trans
    (le_of_eq ?_)
  ac_rfl

end DualCurveSecurity.SecondReduction
