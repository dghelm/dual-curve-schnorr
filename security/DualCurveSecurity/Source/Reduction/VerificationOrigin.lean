module

public import DualCurveSecurity.Source.Reduction.CacheShape

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

def NoVerify (s : State) : Prop := ∀ b e, s.cache.lookup b ≠ some (e, .verification)

theorem noVerify_empty : NoVerify {} := by intro b e h; cases h

theorem hash_noVerify (side : Survivor) (adv : Bool) (b : Bytes)
    (ha : adv = true ∨ b.length ≠ 64) : StateT.PreservesInv (answerHash side adv b) NoVerify := by
  intro s hs z hz input e he
  have step := answerHash_step side adv b s z hz
  by_cases hi : input = b
  · subst input
    cases step with
    | innerHit => exact hs b e he
    | combineHit => exact hs b e he
    | innerMiss => simp [recordInner, Managed.Table.lookup_insert] at he
    | combineMiss h hb hc =>
      have hav : adv = true := ha.resolve_right (fun hn => hn hb)
      simp [fresh64, hav, Managed.Table.lookup_insert] at he
  · exact hs input e ((step.other input hi).symm.trans he)

/-- These rules apply to the pre-verifier interaction only. They explicitly
restrict adversarial hash requests to `adversarial = true`. -/
structure AdversaryRules (Inv : State → Prop) : Prop where
  hash : ∀ side b, StateT.PreservesInv (answerHash side true b) Inv
  program : ∀ side w, StateT.PreservesInv (program side w) Inv
  reply : ∀ m bs, StateT.PreservesInv (returnReply m bs) Inv
  fail : ∀ m, StateT.PreservesInv (Reduction.fail m) Inv

theorem AdversaryRules.base {Inv : State → Prop} (I : AdversaryRules Inv) (side : Survivor) :
    QueryImpl.PreservesInv (baseImpl side true) Inv := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · exact I.hash side b

theorem noVerifyRules : AdversaryRules NoVerify where
  hash := fun side b => hash_noVerify side true b (Or.inl rfl)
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
      intro b e he
      by_cases hb : b = w.input
      · subst b
        simp [programState, Managed.Table.lookup_insert] at he
      · exact hs b e ((Managed.Table.lookup_insert_ne _ _ _ _ hb).symm.trans he)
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
