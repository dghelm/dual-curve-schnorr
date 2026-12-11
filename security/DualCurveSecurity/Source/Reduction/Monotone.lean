module

public import DualCurveSecurity.Source.Reduction.CacheShape
public import DualCurveSecurity.Source.Reduction.Growth

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

/-- Cache definitions never disappear, including on abort paths. Terminal
resource caps can therefore mask adaptive hazards without conditioning. -/
theorem definitionFloorRules (n : Nat) : ProtocolRules (fun s => n ≤ definitions s) where
  hash := by
    intro side adv b s hs z hz
    cases answerHash_step side adv b s z hz with
    | innerHit => exact hs
    | combineHit => exact hs
    | innerMiss => simpa [definitions, recordInner, Managed.Table.insert] using hs.trans (Nat.le_succ _)
    | combineMiss => simpa [definitions, fresh64, Managed.Table.insert] using hs.trans (Nat.le_succ _)
  program := by
    intro side w s hs z hz
    cases hc : s.cache.lookup w.input with
    | some cell =>
      rw [program_hit side s w (by simp [hc]), fail_run, mem_support_pure_iff] at hz
      subst z
      exact hs
    | none =>
      rw [program_miss side s w hc, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      simpa [definitions, programState, Managed.Table.insert] using hs.trans (Nat.le_succ _)
  reply := by
    intro m bs s hs z hz
    rw [returnReply_run, mem_support_pure_iff] at hz
    subst z
    exact hs
  fail := by
    intro m s hs z hz
    rw [fail_run, mem_support_pure_iff] at hz
    subst z
    exact hs

end DualCurveSecurity.Source.Reduction
