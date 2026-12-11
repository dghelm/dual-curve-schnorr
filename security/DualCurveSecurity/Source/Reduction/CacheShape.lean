module

public import DualCurveSecurity.Source.Reduction.Recorded

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

/-- Generic structural invariants of the protocol's cache operations. Signing
validity/provenance requires the separate, more precise ReturnedGood proof. -/
structure ProtocolRules (Inv : State → Prop) : Prop where
  hash : ∀ side adv b, StateT.PreservesInv (answerHash side adv b) Inv
  program : ∀ side w, StateT.PreservesInv (program side w) Inv
  reply : ∀ m bs, StateT.PreservesInv (returnReply m bs) Inv
  fail : ∀ m, StateT.PreservesInv (Reduction.fail m) Inv

variable {Inv : State → Prop}

theorem ProtocolRules.base (I : ProtocolRules Inv) (side : Survivor) (adv : Bool) :
    QueryImpl.PreservesInv (baseImpl side adv) Inv := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · exact I.hash side adv b

theorem noInner64_empty : NoInner64 {} := by intro b e _ h; cases h

theorem noInner64Rules : ProtocolRules NoInner64 where
  hash := by
    intro side adv b s hs z hz
    exact (answerHash_step side adv b s z hz).noInner64 hs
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
      intro b e hb he
      by_cases h : b = w.input
      · subst b
        simp [programState, Managed.Table.lookup_insert] at he
      · exact hs b e hb ((Managed.Table.lookup_insert_ne _ _ _ _ h).symm.trans he)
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
