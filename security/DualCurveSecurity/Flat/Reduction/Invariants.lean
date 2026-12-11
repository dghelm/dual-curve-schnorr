module

public import DualCurveSecurity.Flat.Reduction.Equations

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
open Source.Reduction (returnReply_run fail_run)

/-- Sign has only these operations plus private sampling; it never hashes. -/
structure SignRules (Inv : State → Prop) : Prop where
  program : ∀ b e m reply, StateT.PreservesInv (program b e m reply) Inv
  reply : ∀ m bs, StateT.PreservesInv (returnReply m bs) Inv
  fail : ∀ m, StateT.PreservesInv (Flat.Reduction.fail m) Inv

def Absent (o : Origin) (s : State) : Prop := ∀ b e, s.cache.lookup b ≠ some (e,o)
abbrev NoInner := Absent .inner
abbrev NoVerify := Absent .verification

theorem absent_empty (o : Origin) : Absent o {} := by intro b e h; cases h

theorem hash_absent (adv : Bool) (b : Bytes) (o : Origin)
    (hmiss : ∀ s : State, (if adv then (.adversary s.focusCount s.trace.length : Origin) else .verification) ≠ o) :
    StateT.PreservesInv (answerHash adv b) (Absent o) := by
  intro s hs z hz input e he
  have h := answerHash_step adv b s z hz
  by_cases hi : input = b
  · subst input
    cases h with
    | hit => exact hs b e he
    | miss =>
      change (s.cache.insert b _).lookup b = some (e,o) at he
      rw [Managed.Table.lookup_insert,Option.some.injEq,Prod.mk.injEq] at he
      exact hmiss s he.2
  · exact hs input e ((h.other input hi).symm.trans he)

theorem absent_sign_rules (o : Origin) (ho : (.signing : Origin) ≠ o) : SignRules (Absent o) where
  program := by
    intro b e m reply s hs z hz
    cases hc : s.cache.lookup b with
    | some cell =>
      rw [program_hit _ _ _ _ _ (by simp [hc]),fail_run,mem_support_pure_iff] at hz
      subst z
      exact hs
    | none =>
      rw [program_miss _ _ _ _ _ hc,support_map] at hz
      obtain ⟨_,_,rfl⟩ := hz
      intro input h he
      change (s.cache.insert b (e,.signing)).lookup input = some (h,o) at he
      by_cases hi : input = b
      · subst input
        rw [Managed.Table.lookup_insert,Option.some.injEq,Prod.mk.injEq] at he
        exact ho he.2
      · exact hs input h ((Managed.Table.lookup_insert_ne _ _ _ _ hi).symm.trans he)
  reply := by
    intro m bs s hs z hz
    rw [returnReply_run,mem_support_pure_iff] at hz
    subst z
    exact hs
  fail := by
    intro m s hs z hz
    rw [fail_run,mem_support_pure_iff] at hz
    subst z
    exact hs

theorem hash_badSim (adv : Bool) (b : Bytes) (v : Bool) :
    StateT.PreservesInv (answerHash adv b) (fun s => s.badSim = v) := by
  intro s hs z hz
  exact (answerHash_step adv b s z hz).badSim.trans hs

theorem base_badSim (adv : Bool) (v : Bool) : QueryImpl.PreservesInv (baseImpl adv) (fun s => s.badSim = v) := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · exact hash_badSim adv b v

theorem fault_rules : SignRules (fun s => s.badSim = true) where
  program := by
    intro b e m reply s hs z hz
    cases hc : s.cache.lookup b with
    | some cell => rw [program_hit _ _ _ _ _ (by simp [hc]),fail_run,mem_support_pure_iff] at hz; subst z; rfl
    | none =>
      rw [program_miss _ _ _ _ _ hc,support_map] at hz
      obtain ⟨_,_,rfl⟩ := hz
      exact hs
  reply := by intro m bs s hs z hz; rw [returnReply_run,mem_support_pure_iff] at hz; subst z; exact hs
  fail := by intro m s hs z hz; rw [fail_run,mem_support_pure_iff] at hz; subst z; rfl

theorem hash_definition_mono {adv b s z} (h : HashStep adv b s z) : definitions s ≤ definitions z.2 := by
  cases h with
  | hit => exact le_rfl
  | miss => simp [definitions,fresh,Managed.Table.insert]

theorem floor_rules (n : Nat) : SignRules (fun s => n ≤ definitions s) where
  program := by
    intro b e m reply s hs z hz
    cases hc : s.cache.lookup b with
    | some cell => rw [program_hit _ _ _ _ _ (by simp [hc]),fail_run,mem_support_pure_iff] at hz; subst z; exact hs
    | none =>
      rw [program_miss _ _ _ _ _ hc,support_map] at hz
      obtain ⟨_,_,rfl⟩ := hz
      simpa [definitions,programmed,Managed.Table.insert] using hs.trans (Nat.le_succ _)
  reply := by intro m bs s hs z hz; rw [returnReply_run,mem_support_pure_iff] at hz; subst z; exact hs
  fail := by intro m s hs z hz; rw [fail_run,mem_support_pure_iff] at hz; subst z; exact hs

end DualCurveSecurity.Flat.Reduction
