module

public import DualCurveSecurity.SelectionBound
public import DualCurveSecurity.First.SelectionBound

@[expose] public section
namespace DualCurveSecurity.Strong
open ENNReal

/-- Companion collision term; q_j = qa_j + qs + 1 includes final Verify. -/
noncomputable def companionError (qa_j qs : Nat) : ℝ≥0∞ :=
  ((qa_j + qs + 1 : Nat) : ℝ≥0∞) * ((qa_j + qs : Nat) : ℝ≥0∞) /
    (2 * (2^256 : ℝ≥0∞))

/-- SUF loses the original simulation/fixing error plus one companion birthday term. -/
noncomputable def errorStrong₂ (qa₁ qa₂ qaC qs : Nat) : ℝ≥0∞ :=
  SecondReduction.error₂ qa₂ qaC qs + companionError qa₁ qs

noncomputable def errorStrong₁ (qa₁ qa₂ qaC qs : Nat) : ℝ≥0∞ :=
  FirstReduction.error₁ qa₁ qaC qs + companionError qa₂ qs

end DualCurveSecurity.Strong
