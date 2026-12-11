module

public import DualCurveSecurity.O7.Generic
public import DualCurveSecurity.OrderPrimality

/-! Specializations to register groups with the two certified scalar orders. -/

@[expose] public section
namespace DualCurveSecurity.O7
open DCS OracleComp
open scoped OrderPrimality ENNReal

variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem generic_first [Module F₁ G] (g : G) (hg : g ≠ 0)
    (A : OracleComp (relativeSpec F₁ F₂) F₁) (t : ℕ)
    (h : IsQueryBoundP A (fun q => charged q = true) t) :
    Pr{let b ← nonzeroExperiment g A}[b = true] ≤
      (((t + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : ℕ) : ℝ≥0∞) := by
  simpa only [ZMod.card] using nonzero_bound g hg A t h

theorem generic_second [Module F₂ G] (g : G) (hg : g ≠ 0)
    (A : OracleComp (relativeSpec F₂ F₁) F₂) (t : ℕ)
    (h : IsQueryBoundP A (fun q => charged q = true) t) :
    Pr{let b ← nonzeroExperiment g A}[b = true] ≤
      (((t + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : ℕ) : ℝ≥0∞) := by
  simpa only [ZMod.card] using nonzero_bound g hg A t h

end DualCurveSecurity.O7
