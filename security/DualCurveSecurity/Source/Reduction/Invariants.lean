module

public import DualCurveSecurity.Source.Reduction.SafetyView

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

/-- History uses the same generic interface as collision and late safety. -/
theorem historyRules : Managed.InvariantRules Managed.History where
  frame := by
    intro s t htable htrace _ _ _ hs b h hb
    rw [← htrace] at hb
    simpa only [← htable] using hs b h hb
  inner := Managed.history_recordSecond
  combine := Managed.history_recordCombine

variable {Inv : Managed.State → Prop}

theorem returnReply_invariant (m : Message) (bs : Envelope) :
    StateT.PreservesInv (returnReply m bs) (fun s => Inv (safetyView s)) := by
  intro s hs z hz
  rw [returnReply_run, mem_support_pure_iff] at hz
  subst z
  exact hs

theorem fail_invariant (m : Message) :
    StateT.PreservesInv (fail m) (fun s => Inv (safetyView s)) := by
  intro s hs z hz
  rw [fail_run, mem_support_pure_iff] at hz
  subst z
  exact hs

theorem program_invariant (I : Managed.InvariantRules Inv) (side : Survivor) (w : StoredReply) :
    StateT.PreservesInv (program side w) (fun s => Inv (safetyView s)) := by
  intro s hs z hz
  cases hc : s.cache.lookup w.input with
  | some cell =>
    rw [program_hit side s w (by simp [hc])] at hz
    exact fail_invariant w.message s hs z hz
  | none =>
    rw [program_miss side s w hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact invariant_programState I side s w hs

/-- These laws ignore private samples because they do not mutate the real cache. -/
theorem privateSample_invariant {V : Type} (p : ProbComp V) :
    StateT.PreservesInv (privateSample p) (fun s => Inv (safetyView s)) :=
  StateT.preservesInv_monadLift _ _

end DualCurveSecurity.Source.Reduction
