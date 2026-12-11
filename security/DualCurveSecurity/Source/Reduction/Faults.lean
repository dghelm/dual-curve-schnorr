module

public import DualCurveSecurity.Source.Reduction.CacheShape

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

theorem faultRules : ProtocolRules (fun s => s.badSim = true) where
  hash := by
    intro side adv b s hs z hz
    cases answerHash_step side adv b s z hz <;> exact hs
  program := by
    intro side w s hs z hz
    cases hc : s.cache.lookup w.input with
    | some cell =>
      rw [program_hit side s w (by simp [hc]), fail_run, mem_support_pure_iff] at hz
      subst z
      rfl
    | none =>
      rw [program_miss side s w hc, support_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact hs
  reply := by
    intro m bs s hs z hz
    rw [returnReply_run, mem_support_pure_iff] at hz
    subst z
    exact hs
  fail := by
    intro m s _ z hz
    rw [fail_run, mem_support_pure_iff] at hz
    subst z
    rfl

end DualCurveSecurity.Source.Reduction
