module

public import DualCurveSecurity.First.ManagedROM
public import DualCurveSecurity.LocalHazards

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleSpec OracleComp ENNReal

/-- A final-Verify combiner miss has one fresh challenge atom, even for an
arbitrary table established by the complete preceding adaptive interaction. -/
theorem verification_miss (s : State) (b : Bytes) (e : Challenge)
    (hc : s.combine.lookup b = none) :
    Pr{let z ← simulateQ FirstReduction.primitiveImpl ((answerCombine false b).run s)}[
      z.1 = e] = (2^256 : ℝ≥0∞)⁻¹ := by
  simp [answerCombine, StateT.run_bind, hc, privateSample, observe, prEvent_norm,
    SampleableType.prEvent_uniformSample_eq_singleton, challenge_card]
  norm_num

/-- Local late-preimage charge. It is applied before drawing the new inner
answer. All preceding combiner evaluations and programming events are targets. -/
theorem late_step (s : State) (b : Bytes) (hs : s.late = false) :
    Pr{let h ← $ᵗ Challenge}[(recordFirst s b h true).late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  simpa only [recordFirst, hs, Bool.false_or, Bool.true_and,
    List.contains_iff_mem] using challenge_hits_list s.combineFields

theorem challenge_hits_values (values : List Challenge) :
    Pr{let e ← $ᵗ Challenge}[e ∈ values] ≤
      (values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have he : ∀ e : Challenge, e.bytes ∈ values.map Challenge.bytes ↔ e ∈ values := by
    intro e
    constructor
    · intro hm
      obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hm
      have hfe' := (Encoding.raw_challenge_eq f e).mpr hfe
      exact hfe' ▸ hf
    · exact List.mem_map_of_mem
  have h := challenge_hits_list (values.map Challenge.bytes)
  simpa only [he, List.length_map] using h

/-- Local birthday charge at a fresh surviving-inner definition. Cached
evaluations are free and do not draw a new collision opportunity. -/
theorem collision_step (s : State) (b : Bytes) (hs : s.collision = false) :
    Pr{let h ← $ᵗ Challenge}[(recordFirst s b h true).collision] ≤
      (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  simpa only [recordFirst, hs, Bool.false_or, Bool.true_and,
    List.contains_iff_mem] using challenge_hits_values s.first.values

end DualCurveSecurity.FirstManaged
