module

public import DualCurveSecurity.Flat.Reduction.Invariants
public import DualCurveSecurity.Source.Reduction.Growth

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
open Source.Reduction (Grow returnReply_grow fail_grow returnReply_run fail_run)

theorem hash_grow (adv : Bool) (b : Bytes) : Grow definitions (answerHash adv b) 1 := by
  intro s z hz
  cases answerHash_step adv b s z hz <;>
    simp [definitions,record,fresh,Source.Reduction.recordCombine,Managed.Table.insert]

theorem program_grow (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) :
    Grow definitions (program b e m reply) 1 := by
  intro s z hz
  cases hc : s.cache.lookup b with
  | some cell =>
    rw [program_hit _ _ _ _ _ (by simp [hc]),fail_run,mem_support_pure_iff] at hz
    subst z
    exact Nat.le_add_right _ _
  | none =>
    rw [program_miss _ _ _ _ _ hc,support_map] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact le_rfl

end DualCurveSecurity.Flat.Reduction
