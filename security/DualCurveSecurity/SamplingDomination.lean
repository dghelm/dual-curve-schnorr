module

public import DualCurveSecurity.Sampling
public import VCVio.OracleComp.EvalDist.Sum

@[expose] public section
namespace DualCurveSecurity.Sampling
open OracleComp ENNReal

/-- Removing a zero-contributing field atom and renormalizing can only
increase an event's probability, even with an arbitrary randomized continuation.
This is subprobability domination, rather than equality or a TV bound. -/
theorem full_nonzero_bind_le {F V : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (f : F → ProbComp V) (event : V → Prop)
    (hzero : Pr{let v ← f 0}[event v] = 0) :
    Pr{let k ← $ᵗ F; let v ← f k}[event v] ≤
      Pr{let k ← $ᵗ (Nonzero F); let v ← f k.val}[event v] := by
  let weight := fun k : F => Pr{let v ← f k}[event v]
  have hz : (∑ k : {k : F // ¬ k ≠ 0}, weight k.val) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hk : k.val = 0 := by simpa using k.property
    simpa only [weight, hk] using hzero
  have he : (∑ k : F, weight k) = ∑ k : Nonzero F, weight k.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun k : F => k ≠ 0) weight
    rw [hz, add_zero] at h
    exact h.symm
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent]
  simp_rw [SampleableType.prEvent_uniformSample_eq_singleton, tsum_fintype]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  change (Fintype.card F : ℝ≥0∞)⁻¹ * (∑ k : F, weight k) ≤
    (Fintype.card (Nonzero F) : ℝ≥0∞)⁻¹ * (∑ k : Nonzero F, weight k.val)
  rw [he]
  have hf : (Fintype.card F : ℝ≥0∞)⁻¹ ≤ (Fintype.card (Nonzero F) : ℝ≥0∞)⁻¹ := by
    apply ENNReal.inv_le_inv.mpr
    exact_mod_cast Fintype.card_subtype_le (fun k : F => k ≠ 0)
  gcongr

end DualCurveSecurity.Sampling
