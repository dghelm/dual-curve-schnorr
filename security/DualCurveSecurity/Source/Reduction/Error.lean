module

public import DualCurveSecurity.Source.Reduction.WeightedHazard

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleComp ENNReal

/-- Total definition/evaluation cap, including signing programs and the ONE
final verifier. Focused adversarial misses are separately bounded by qa. -/
def hashBudget (qa qs : Nat) : Nat := qa + 3*qs + 3

/-- One combined collision-or-late birthday term covers ALL fresh non64
answers and prior surviving fields. It absorbs the K companion-collision event.
Real widths separate both inner roles from the combiner, so there is no +2/M. -/
noncomputable def error (n qa qs : Nat) : ℝ≥0∞ :=
  (qs : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ +
    (hashBudget qa qs : ℝ≥0∞) / ((n-1 : Nat) : ℝ≥0∞) +
    (hashBudget qa qs : ℝ≥0∞) / (2^256 : ℝ≥0∞)) +
  (hashBudget qa qs : ℝ≥0∞) * ((qa+3*qs+2 : Nat) : ℝ≥0∞) / (2*(2^256 : ℝ≥0∞)) +
  (2^256 : ℝ≥0∞)⁻¹

noncomputable abbrev error₂ (qa qs : Nat) := error RealEnvelope.n₂ qa qs
noncomputable abbrev error₁ (qa qs : Nat) := error RealEnvelope.n₁ qa qs

theorem union_four {V : Type} (mx : ProbComp V) (a b c d : V → Prop) :
    Pr{let v ← mx}[a v ∨ b v ∨ c v ∨ d v] ≤
      Pr{let v ← mx}[a v] + Pr{let v ← mx}[b v] + Pr{let v ← mx}[c v] + Pr{let v ← mx}[d v] := by
  have h₂ := (prEvent_or_le mx b (fun v => c v ∨ d v)).trans (add_le_add le_rfl (prEvent_or_le mx c d))
  have h₁ := (prEvent_or_le mx a (fun v => b v ∨ c v ∨ d v)).trans (add_le_add le_rfl h₂)
  simpa only [add_assoc] using h₁

end DualCurveSecurity.Source.Reduction
