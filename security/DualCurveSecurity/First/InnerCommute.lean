module

public import DualCurveSecurity.First.ManagedROM

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec

def innerFirstThenSecond (b₁ b₂ : Bytes) (s : State) : ProbComp ((Challenge × Challenge) × State) := do
  let z₁ ← simulateQ FirstReduction.primitiveImpl ((answerFirst b₁).run s)
  let z₂ ← simulateQ FirstReduction.primitiveImpl ((answerSecond b₂).run z₁.2)
  pure ((z₁.1, z₂.1), z₂.2)

def innerSecondThenFirst (b₁ b₂ : Bytes) (s : State) : ProbComp ((Challenge × Challenge) × State) := do
  let z₂ ← simulateQ FirstReduction.primitiveImpl ((answerSecond b₂).run s)
  let z₁ ← simulateQ FirstReduction.primitiveImpl ((answerFirst b₁).run z₂.2)
  pure ((z₁.1, z₂.1), z₁.2)

set_option linter.unusedSimpArgs false in
/-- The independent lazy inner roles commute in joint replies and full managed
state. Only the H₁ role records a trace event or changes collision/late flags.
This equality is after private interpretation; primitive query logs may differ. -/
theorem inner_commute (b₁ b₂ : Bytes) (s : State) :
    innerSecondThenFirst b₁ b₂ s =ᵈ innerFirstThenSecond b₁ b₂ s := by
  cases hc₁ : s.first.lookup b₁ with
  | some h₁ =>
    cases hc₂ : s.second.lookup b₂ <;>
      simp [innerFirstThenSecond, innerSecondThenFirst, answerFirst, answerSecond,
        StateT.run_bind, hc₁, hc₂, privateSample, observe, recordFirst, Functor.map_map]
  | none =>
    cases hc₂ : s.second.lookup b₂ with
    | some h₂ =>
      simp [innerFirstThenSecond, innerSecondThenFirst, answerFirst, answerSecond,
        StateT.run_bind, hc₁, hc₂, privateSample, observe, recordFirst, Functor.map_map]
    | none =>
      simp [innerFirstThenSecond, innerSecondThenFirst, answerFirst, answerSecond,
        StateT.run_bind, hc₁, hc₂, privateSample, observe, recordFirst, Functor.map_map]
      have h := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Challenge) ($ᵗ Challenge)
        (fun h₂ h₁ => pure ((h₁, h₂),
          { recordFirst s b₁ h₁ true with second := s.second.insert b₂ h₂ }))
      simpa [bind_pure_comp, recordFirst] using h

end DualCurveSecurity.FirstManaged
