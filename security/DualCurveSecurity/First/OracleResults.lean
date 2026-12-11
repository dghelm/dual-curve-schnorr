module

public import DualCurveSecurity.First.ManagedOracle

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleSpec OracleComp

theorem answerSecond_trace (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerSecond b).run s)) : z.2.trace = s.trace := by
  cases hc : s.second.lookup b with
  | some h =>
    have he : (answerSecond b).run s = pure (h, s) := by simp [answerSecond, StateT.run_bind, hc]
    rw [he, support_pure, Set.mem_singleton_iff] at hz
    subst z
    rfl
  | none =>
    have he : (answerSecond b).run s =
        (fun h => (h, { s with second := s.second.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨h, _, rfl⟩ := hz
    rfl

theorem answerFirst_trace (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerFirst b).run s)) :
    z.2.trace = s.trace ++ [.inner b z.1.bytes] := by
  cases hc : s.first.lookup b with
  | some h =>
    rw [answerFirst_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | none =>
    have he : (answerFirst b).run s = (do
        let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        (fun _ => (h, recordFirst s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    rfl

theorem answerCombine_result (adversarial : Bool) (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerCombine adversarial b).run s)) :
    z.2.trace = s.trace ++ [.combine (firstField b)] ∧ z.2.lastCombine = some b ∧
      ∃ o, z.2.combine.lookup b = some (z.1, o) := by
  cases hc : s.combine.lookup b with
  | some entry =>
    rw [answerCombine_hit adversarial s b entry.1 entry.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, rfl, entry.2, hc⟩
  | none =>
    cases adversarial with
    | false =>
      have he : (answerCombine false b).run s = (do
          let _ ← spyQuery (.combine b (some .verification))
          (fun h => (h, { recordCombine s b with
            combine := (recordCombine s b).combine.insert b (h, .verification) })) <$>
            (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)) := by
        simp [answerCombine, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
      rw [he] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, rfl⟩ := mem_support_map_peel _ _ hz
      exact ⟨rfl, rfl, .verification, DualCurveSecurity.Managed.Table.lookup_insert _ _ _⟩
    | true =>
      have he : (answerCombine true b).run s = (do
          let _ ← spyQuery (.combine b (some (.adversary s.focusCount s.trace.length)))
          (fun h => (h, { recordCombine s b with
            combine := (recordCombine s b).combine.insert b (h, .adversary s.focusCount s.trace.length)
            focusCount := s.focusCount + 1 })) <$>
            (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge)) := by
        simp [answerCombine, StateT.run_bind, hc, observe, Functor.map_map]
      rw [he] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, rfl⟩ := mem_support_map_peel _ _ hz
      exact ⟨rfl, rfl, .adversary s.focusCount s.trace.length, DualCurveSecurity.Managed.Table.lookup_insert _ _ _⟩

end DualCurveSecurity.FirstManaged
