module

public import DualCurveSecurity.Flat.Reduction.Equations

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp Source.Reduction
attribute [local implicit_reducible] PFunctor.Idx

theorem hash_traced (adv : Bool) (b : Bytes) : Traced .second (answerHash adv b) := by
  unfold answerHash
  apply Traced.get.bind
  intro s
  cases hc : s.cache.lookup b with
  | some cell => exact modify_observe_return_traced _ _ (fun _ => rfl) cell.1
  | none =>
    cases adv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← bind_assoc]
      apply (modify_observe_traced _ _ (fun _ => rfl)).bind
      intro _
      apply (privateSample_traced _).bind
      intro e
      apply Traced.bind
      · exact Traced.modify _ (fun _ => rfl)
      · intro _; exact Traced.pure e
    · dsimp only
      rw [← bind_assoc]
      apply (modify_observe_traced _ _ (fun _ => rfl)).bind
      intro _
      apply (query_traced focusIndex (fun _ => rfl)).bind
      intro e
      apply Traced.bind
      · exact Traced.modify _ (fun _ => rfl)
      · intro _; exact Traced.pure e

theorem program_traced (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) :
    Traced .second (program b e m reply) := by
  unfold program
  apply Traced.get.bind
  intro before
  split
  · exact fail_traced .second m
  · exact modify_observe_return_traced _ _ (fun _ => rfl) reply

theorem program_passive (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) :
    Passive (program b e m reply) := by
  unfold program
  apply Passive.get.bind
  intro before
  split
  · exact fail_passive m
  · apply Passive.bind
    · apply Passive.modify
      · intro _; rfl
      · intro s input answer n p he
        exact insert_no_new_adversary s.cache b e .signing (fun _ _ h => by cases h) input answer n p he
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure reply

theorem hash_verify_passive (b : Bytes) : Passive (answerHash false b) := by
  unfold answerHash
  apply Passive.get.bind
  intro s
  cases hc : s.cache.lookup b with
  | some cell =>
    apply Passive.bind
    · exact Passive.modify _ (fun _ => rfl) (fun _ _ _ _ _ h => h)
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure cell.1
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Passive.bind
    · exact Passive.modify _ (fun _ => rfl) (fun _ _ _ _ _ h => h)
    · intro _
      apply (observe_passive _).bind
      intro _
      apply (privateSample_passive _).bind
      intro e
      apply Passive.bind
      · apply Passive.modify
        · intro _; rfl
        · intro t input answer n p he
          exact insert_no_new_adversary t.cache b e .verification (fun _ _ h => by cases h) input answer n p he
      · intro _; exact Passive.pure e

theorem hash_focus_preserves (adv : Bool) (b : Bytes) : FocusPreserves .second (answerHash adv b) := by
  cases adv
  · exact passive_traced_preserves (hash_verify_passive b) (hash_traced false b)
  · intro s before hs z hz
    obtain ⟨ht, hc, hcells⟩ := hs
    cases hcache : s.cache.lookup b with
    | some cell =>
      rw [hash_hit true b s cell.1 cell.2 hcache, logged_map, spyQuery_log, support_map] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨_, _, hu⟩ := mem_support_bind_peel _ _ hu
      rw [mem_support_pure_iff] at hu
      subst u
      change FocusGood .second (record s b) (before ++ [spyEntry (.combine b none)])
      refine ⟨?_, ?_, ?_⟩
      · change s.trace ++ [.combine (targetField .second b)] = _
        rw [projectLog_append, projectLog_spy, ht]; rfl
      · change s.focusCount = _
        rw [countFocus_append, countFocus_spy, Nat.add_zero, hc]
      · intro input answer ordinal position he
        exact (hcells input answer ordinal position he).append _
    | none =>
      let event := Spy.combine b (some (.adversary s.focusCount s.trace.length))
      have heq : (answerHash true b).run s = (do
          let _ ← spyQuery event
          (fun h => (h, fresh true s b h)) <$> focused) := by rw [hash_miss true b s hcache]; rfl
      rw [heq, log_spy_focus] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
      rw [mem_support_pure_iff] at hz
      subst z
      change FocusGood .second (fresh true s b h) (before ++ [spyEntry event, focusEntry h])
      refine ⟨?_, ?_, ?_⟩
      · change s.trace ++ [.combine (targetField .second b)] = _
        rw [projectLog_append, ht]; rfl
      · change s.focusCount+1 = _
        rw [countFocus_append, hc]; rfl
      · intro input answer ordinal position he
        change (s.cache.insert b (h, .adversary s.focusCount s.trace.length)).lookup input =
          some (answer, .adversary ordinal position) at he
        by_cases hi : input = b
        · subst input
          rw [Managed.Table.lookup_insert, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, horigin⟩ := he
          obtain ⟨rfl, rfl⟩ := Origin.adversary.inj horigin
          exact ⟨before, [], by simp [event], hc.symm, congrArg List.length ht.symm⟩
        · exact (hcells input answer ordinal position
            ((Managed.Table.lookup_insert_ne _ _ _ _ hi).symm.trans he)).append _

theorem program_focus_preserves (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) :
    FocusPreserves .second (program b e m reply) :=
  passive_traced_preserves (program_passive b e m reply) (program_traced b e m reply)

theorem base_focus_preserves (adv : Bool) (q : Flat.Base.Domain) : FocusPreserves .second (baseImpl adv q) := by
  cases q with
  | inl n =>
    exact passive_traced_preserves (query_passive (.inl n) (by intro h; cases h))
      (query_traced (.inl n) (fun _ => rfl))
  | inr b => exact hash_focus_preserves adv b

/-- The FULL spy marker is immediately before the selected typed occurrence.
This replaces the nested construction's digest projection/fixing argument. -/
theorem located_marker {V : Type} {p : OracleComp FocusSpec V} {n : Nat}
    (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor) focusIndex p n)
    (c : occ.Completion) (input : Bytes) (answer : Challenge) (position : Nat)
    (hl : LocatedFocus .second (PFunctor.FreeM.Path.trace p c.path).toList input answer n position) :
    occ.before.toList.getLast? = some (spyEntry (.combine input (some (.adversary n position)))) ∧
      c.answer = answer := by
  obtain ⟨before, after, hlog, hn, hp⟩ := hl
  let marker := spyEntry (.combine input (some (.adversary n position)))
  have he : List.append (α := Entry) occ.before.toList
        (List.cons (α := Entry) (focusEntry c.answer)
          (PFunctor.FreeM.Path.trace (occ.resume c.answer) c.suffix).toList) =
      (before ++ [marker]) ++ focusEntry answer :: after := by
    rw [← completion_log_split occ c, hlog]
    simp [marker, List.append_assoc]
  have hc : (occ.before.toList).countP isFocus = (before ++ [marker]).countP isFocus := by
    change countFocus occ.before.toList = countFocus (before ++ [marker])
    rw [countFocus_before, countFocus_append, countFocus_spy, Nat.add_zero, hn]
  have hs := split_countP_unique isFocus occ.before.toList
    (PFunctor.FreeM.Path.trace (occ.resume c.answer) c.suffix).toList
    (before ++ [marker]) after (focusEntry c.answer) (focusEntry answer) rfl rfl he hc
  refine ⟨?_, ?_⟩
  · rw [hs.1]; simp [marker]
  · have h₁ := getQueryValue?_completion_path_eq_answer occ c
    have h₂ := (show LocatedFocus .second (PFunctor.FreeM.Path.trace p c.path).toList input answer n position from
      ⟨before, after, hlog, hn, hp⟩).query_value
    exact Option.some.inj (h₁.symm.trans h₂)

end DualCurveSecurity.Flat.Reduction
