module

public import DualCurveSecurity.Source.Reduction.SafetyView
public import DualCurveSecurity.Source.Reduction.LocalHazards

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp ENNReal

/-- Each earlier evaluation/program event contributes at most one bad target.
The first term covers both inner roles in the same one-cache projection. -/
def TargetCount (s : Managed.State) : Prop :=
  s.second.values.length + s.combineFields.length ≤ s.trace.length

theorem targetCount_empty : TargetCount {} := by exact Nat.le_refl _

theorem targetCountRules : Managed.InvariantRules TargetCount where
  frame := by
    intro s t ht hr hf _ _ hs
    simpa only [TargetCount, ← ht, ← hr, ← hf] using hs
  inner := by
    intro s b h fresh hs _
    cases fresh <;> simp only [TargetCount, Managed.recordSecond, Bool.false_eq_true,
      ↓reduceIte, List.length_append, List.length_singleton]
    · exact Nat.le_add_right _ _ |>.trans' hs
    · simpa only [Managed.Table.insert, Managed.Table.values, List.length_cons] using
        (show s.second.values.length + 1 + s.combineFields.length ≤ s.trace.length + 1 by
          change s.second.values.length + s.combineFields.length ≤ s.trace.length at hs
          omega)
  combine := by
    intro s b hs
    have hc : (s.combineFields.insert (Managed.secondField b)).length ≤ s.combineFields.length + 1 := by
      by_cases hb : Managed.secondField b ∈ s.combineFields <;> simp [List.insert, hb]
    change s.second.values.length + (s.combineFields.insert (Managed.secondField b)).length ≤
      (s.trace ++ [Fixing.Event.combine (Managed.secondField b)]).length
    simp only [List.length_append, List.length_singleton]
    change s.second.values.length + s.combineFields.length ≤ s.trace.length at hs
    omega

abbrev oracleBad (s : State) : Bool := s.collision || s.late

theorem hash_oracle_bad (side : Survivor) (adv : Bool) (b : Bytes) (s : State)
    (ht : TargetCount (safetyView s)) (hs : oracleBad s = false) :
    Pr{let z ← simulateQ primitiveImpl ((answerHash side adv b).run s)}[oracleBad z.2] ≤
      (s.trace.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have hc : s.collision = false := (Bool.or_eq_false_iff.mp hs).1
  have hl : s.late = false := (Bool.or_eq_false_iff.mp hs).2
  have h := (prEvent_or_le (simulateQ primitiveImpl ((answerHash side adv b).run s))
    (fun z => z.2.collision = true) (fun z => z.2.late = true)).trans
    (add_le_add (hash_collision side adv b s hc) (hash_late side adv b s hl))
  simp only [oracleBad, Bool.or_eq_true]
  refine h.trans ?_
  simp only [div_eq_mul_inv]
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_left (Nat.cast_le.mpr ht) _

end DualCurveSecurity.Source.Reduction
