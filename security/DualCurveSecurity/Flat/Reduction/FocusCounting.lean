module
public import DualCurveSecurity.Flat.Reduction.Provenance
public import DualCurveSecurity.Source.Reduction.FocusCounting
@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
open Source.Reduction (query_passive)
theorem hash_focus_cost (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerHash true b).run s)) : z.2.focusCount ≤ s.focusCount + 1 := by
  cases answerHash_step true b s z hz <;> simp [record,fresh,Source.Reduction.recordCombine]
theorem base_verify_passive (q : Flat.Base.Domain) : Passive (baseImpl false q) := by
  rcases q with n | b
  · exact query_passive (.inl n) (by intro h; cases h)
  · exact hash_verify_passive b
end DualCurveSecurity.Flat.Reduction
