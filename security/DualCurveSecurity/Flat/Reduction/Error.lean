module

public import DualCurveSecurity.Flat.Reduction.State

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleComp ENNReal

/-- Total definition/evaluation cap, including signing programs and the ONE
final verifier. Focused adversarial misses are separately bounded by qa. -/
def hashBudget (qa qs : Nat) : Nat := qa + qs + 1

/-- Exact flat simulation loss; no collision, late or programming-conflict term. -/
noncomputable def error (n qa qs : Nat) : ℝ≥0∞ :=
  (qs : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ +
    (hashBudget qa qs : ℝ≥0∞) / ((n-1 : Nat) : ℝ≥0∞)) + (2^256 : ℝ≥0∞)⁻¹

noncomputable abbrev error₂ (qa qs : Nat) := error RealEnvelope.n₂ qa qs
noncomputable abbrev error₁ (qa qs : Nat) := error RealEnvelope.n₁ qa qs

theorem union_three {V : Type} (mx : ProbComp V) (a b c : V → Prop) :
    Pr{let v ← mx}[a v ∨ b v ∨ c v] ≤
      Pr{let v ← mx}[a v] + Pr{let v ← mx}[b v] + Pr{let v ← mx}[c v] := by
  have h := (prEvent_or_le mx a (fun v => b v ∨ c v)).trans
    (add_le_add le_rfl (prEvent_or_le mx b c))
  simpa only [add_assoc] using h
end DualCurveSecurity.Flat.Reduction
