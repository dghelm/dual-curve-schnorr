module

public import DualCurveSecurity.Source.Reduction.Growth

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

abbrev evaluations (s : State) : Nat := s.trace.length

theorem hash_evaluation_grow (side : Survivor) (adv : Bool) (b : Bytes) : Grow evaluations (answerHash side adv b) 1 := by
  intro s z hz
  cases answerHash_step side adv b s z hz <;> simp [evaluations, recordInner, recordCombine, fresh64]

theorem returnReply_evaluation_grow (m : Message) (bs : Envelope) : Grow evaluations (returnReply m bs) 0 := by
  intro s z hz
  rw [returnReply_run, mem_support_pure_iff] at hz
  subst z
  exact Nat.le_refl _

theorem fail_evaluation_grow (m : Message) : Grow evaluations (fail m) 0 := by
  intro s z hz
  rw [fail_run, mem_support_pure_iff] at hz
  subst z
  exact Nat.le_refl _

theorem program_evaluation_grow (side : Survivor) (w : StoredReply) : Grow evaluations (program side w) 1 := by
  intro s z hz
  cases hc : s.cache.lookup w.input with
  | some cell =>
    rw [program_hit side s w (by simp [hc]), fail_run, mem_support_pure_iff] at hz
    subst z
    exact Nat.le_add_right _ _
  | none =>
    rw [program_miss side s w hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp [evaluations, programState, recordCombine]

end DualCurveSecurity.Source.Reduction
