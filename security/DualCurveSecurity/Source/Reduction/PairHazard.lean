module

public import DualCurveSecurity.Source.Reduction.TargetCount
public import DualCurveSecurity.Source.Reduction.WeightedHazard
public import DualCurveSecurity.Source.Reduction.EvaluationGrowth

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp ENNReal

noncomputable def challengeWeight (n : Nat) : ℝ≥0∞ := (n : ℝ≥0∞) / (2^256 : ℝ≥0∞)

theorem challengeWeight_mono : Monotone challengeWeight := by
  intro a b hab
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hab) _

theorem FlagsEqual.oracleBad_eq {s t : State} (h : FlagsEqual s t) : oracleBad s = oracleBad t := by
  rw [oracleBad, oracleBad, h.1, h.2]

/-- Both hash calls use the SAME cache. Their adaptive replies and the complete
final continuation are retained. A marker-preserving continuation may program
one combiner event; the three-event allowance matches the source's real cost. -/
theorem pair_bad {V : Type} (side : Survivor) (adv : Bool) (a b : Bytes)
    (after : Challenge → Challenge → Run V) (hf : ∀ u v, FlagsFrame (after u v))
    (s : State) (ht : TargetCount (safetyView s)) (hs : oracleBad s = false) :
    Pr{let z ← (do
       let z₁ ← simulateQ primitiveImpl ((answerHash side adv a).run s)
       let z₂ ← simulateQ primitiveImpl ((answerHash side adv b).run z₁.2)
       simulateQ primitiveImpl ((after z₁.1 z₂.1).run z₂.2))}[oracleBad z.2] ≤
      hazardSum challengeWeight s.trace.length 3 := by
  refine (prEvent_bind_le_prEvent_add_of_support (m := ProbComp)
    (simulateQ primitiveImpl ((answerHash side adv a).run s))
    (fun z₁ => do
      let z₂ ← simulateQ primitiveImpl ((answerHash side adv b).run z₁.2)
      simulateQ primitiveImpl ((after z₁.1 z₂.1).run z₂.2)) (fun z : Challenge × State => oracleBad z.2 = true) (fun z : V × State => oracleBad z.2 = true)
    (ε := challengeWeight (s.trace.length + 1)) (fun z₁ hz₁ hn₁ => ?_)).trans ?_
  · have hraw₁ := support_simulateQ_subset primitiveImpl _ hz₁
    have ht₁ := invariant_hash_step targetCountRules ht (answerHash_step side adv a s z₁ hraw₁)
    have hs₁ := Bool.eq_false_iff.mpr hn₁
    refine (prEvent_bind_le_prEvent_of_support (m := ProbComp)
      (simulateQ primitiveImpl ((answerHash side adv b).run z₁.2))
      (fun z₂ => simulateQ primitiveImpl ((after z₁.1 z₂.1).run z₂.2)) (fun z : Challenge × State => oracleBad z.2 = true)
      (fun z : V × State => oracleBad z.2 = true) (fun z₂ _ hn₂ => ?_)).trans ?_
    · exact (hf z₁.1 z₂.1).event_zero z₂.2 oracleBad (fun _ _ h => h.oracleBad_eq)
        (Bool.eq_false_iff.mpr hn₂)
    · refine (hash_oracle_bad side adv b z₁.2 ht₁ hs₁).trans ?_
      exact challengeWeight_mono (hash_evaluation_grow side adv a s z₁ hraw₁)
  · have h := add_le_add (hash_oracle_bad side adv a s ht hs)
      (le_refl (challengeWeight (s.trace.length + 1)))
    refine h.trans ?_
    have hle : challengeWeight s.trace.length + challengeWeight (s.trace.length + 1) ≤
        (challengeWeight s.trace.length + challengeWeight (s.trace.length + 1)) +
          challengeWeight (s.trace.length + 2) := le_add_right le_rfl
    simpa only [challengeWeight, hazardSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.add_zero] using hle

end DualCurveSecurity.Source.Reduction
