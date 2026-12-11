module

public import DualCurveSecurity.Source.Reduction.FocusBridge

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

theorem returnReply_passive (m : Message) (bs : Envelope) : Passive (returnReply m bs) := by
  unfold returnReply
  apply Passive.bind
  · exact Passive.modify _ (fun _ => rfl) (fun _ _ _ _ _ h => h)
  · intro _
    exact Passive.pure bs

theorem fail_passive (m : Message) : Passive (fail m) := by
  unfold fail
  apply Passive.bind
  · exact Passive.modify _ (fun _ => rfl) (fun _ _ _ _ _ h => h)
  · intro _
    exact returnReply_passive m none

theorem program_passive (side : Survivor) (w : StoredReply) : Passive (program side w) := by
  unfold program
  apply Passive.get.bind
  intro s
  split
  · exact fail_passive w.message
  · apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro t input answer n p he
        exact insert_no_new_adversary t.cache w.input w.signature.challenge .signing
          (fun _ _ h => by cases h) input answer n p he
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure w.envelope

theorem answerHash_inner_passive (side : Survivor) (adv : Bool) (b : Bytes)
    (hb : b.length ≠ 64) : Passive (answerHash side adv b) := by
  unfold answerHash
  apply Passive.get.bind
  intro s
  simp only [hb, ↓reduceIte]
  cases hc : s.cache.lookup b with
  | some entry =>
    apply Passive.bind
    · exact Passive.modify _ (fun _ => rfl) (fun _ _ _ _ _ h => h)
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure entry.1
  | none =>
    apply (privateSample_passive _).bind
    intro h
    apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro t input answer n p he
        exact insert_no_new_adversary t.cache b h .inner
          (fun _ _ h => by cases h) input answer n p he
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure h

theorem answerHash_verify_passive (side : Survivor) (b : Bytes) : Passive (answerHash side false b) := by
  by_cases hb : b.length = 64
  · unfold answerHash
    apply Passive.get.bind
    intro s
    simp only [hb, ↓reduceIte]
    cases hc : s.cache.lookup b with
    | some entry =>
      apply Passive.bind
      · exact Passive.modify _ (fun _ => rfl) (fun _ _ _ _ _ h => h)
      · intro _
        apply (observe_passive _).bind
        intro _
        exact Passive.pure entry.1
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Passive.bind
      · exact Passive.modify _ (fun _ => rfl) (fun _ _ _ _ _ h => h)
      · intro _
        apply (observe_passive _).bind
        intro _
        apply (privateSample_passive _).bind
        intro h
        apply Passive.bind
        · apply Passive.modify
          · intro _
            rfl
          · intro t input answer n p he
            exact insert_no_new_adversary t.cache b h .verification
              (fun _ _ h => by cases h) input answer n p he
        · intro _
          exact Passive.pure h
  · exact answerHash_inner_passive side false b hb

theorem answerHash_focus_preserves (side : Survivor) (adv : Bool) (b : Bytes) :
    FocusPreserves side (answerHash side adv b) := by
  by_cases hb : b.length = 64
  · cases adv with
    | false => exact passive_traced_preserves (answerHash_verify_passive side b) (answerHash_traced side false b)
    | true =>
      intro s before hs z hz
      obtain ⟨ht, hc, hcells⟩ := hs
      cases hcache : s.cache.lookup b with
      | some entry =>
        rw [answerHash_64_hit side true b s entry.1 entry.2 hb hcache, logged_map, spyQuery_log,
          support_map] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        obtain ⟨_, _, hu⟩ := mem_support_bind_peel _ _ hu
        rw [mem_support_pure_iff] at hu
        subst u
        change FocusGood side (recordCombine side s b) (before ++ [spyEntry (.combine b none)])
        refine ⟨?_, ?_, ?_⟩
        · change s.trace ++ [.combine (targetField side b)] = _
          rw [projectLog_append, projectLog_spy, ht]
          rfl
        · change s.focusCount = _
          rw [countFocus_append, countFocus_spy, Nat.add_zero, hc]
        · intro input answer ordinal position he
          exact (hcells input answer ordinal position he).append _
      | none =>
        let event := Spy.combine b (some (.adversary s.focusCount s.trace.length))
        have heq : (answerHash side true b).run s =
            (do let _ ← spyQuery event; (fun h => (h, fresh64 side true s b h)) <$> focused) := by
          rw [answerHash_64_miss side true b s hb hcache]
          rfl
        rw [heq, log_spy_focus] at hz
        obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
        obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
        rw [mem_support_pure_iff] at hz
        subst z
        change FocusGood side (fresh64 side true s b h) (before ++ [spyEntry event, focusEntry h])
        refine ⟨?_, ?_, ?_⟩
        · change s.trace ++ [.combine (targetField side b)] = _
          rw [projectLog_append, ht]
          rfl
        · change s.focusCount + 1 = _
          rw [countFocus_append, hc]
          rfl
        · intro input answer ordinal position he
          change (s.cache.insert b (h, .adversary s.focusCount s.trace.length)).lookup input =
            some (answer, .adversary ordinal position) at he
          by_cases hi : input = b
          · subst input
            rw [Managed.Table.lookup_insert, Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, horigin⟩ := he
            obtain ⟨rfl, rfl⟩ := Origin.adversary.inj horigin
            exact ⟨before, [], by simp [event], hc.symm, congrArg List.length ht.symm⟩
          · have hold := (Managed.Table.lookup_insert_ne s.cache b input
              (h, .adversary s.focusCount s.trace.length) hi).symm.trans he
            exact (hcells input answer ordinal position hold).append _
  · exact passive_traced_preserves (answerHash_inner_passive side adv b hb) (answerHash_traced side adv b)

theorem base_focus_preserves (side : Survivor) (adv : Bool) (q : Source.Base.Domain) :
    FocusPreserves side (baseImpl side adv q) := by
  rcases q with n | b
  · exact passive_traced_preserves
      (query_passive (.inl n) (by intro h; cases h)) (query_traced (.inl n) (fun _ => rfl))
  · exact answerHash_focus_preserves side adv b

end DualCurveSecurity.Source.Reduction
