module

public import DualCurveSecurity.Strong.Frames
public import DualCurveSecurity.Strong.First.CacheFlow
public import DualCurveSecurity.First.ManagedHazards

@[expose] public section
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal
open DualCurveSecurity.FirstReduction

abbrev companionTable (s : State) := s.second

theorem companion_second_grow (b : Bytes) : TableGrow companionTable (answerSecond b) 1 := by
  unfold answerSecond
  apply TableGrow.then (TableGrow.get companionTable) (by omega)
  intro s
  split
  · exact TableGrow.pure companionTable _ _
  · apply TableGrow.then (TableGrow.lift companionTable _) (by omega)
    intro h
    apply TableGrow.then (TableGrow.modify companionTable _ 1 (fun t => by
      simp [companionTable, DualCurveSecurity.Managed.Table.insert])) (by omega)
    intro _
    exact TableGrow.pure companionTable _ _

theorem companion_first_frame (b : Bytes) : TableFrame companionTable (answerFirst b) := by
  intro s z hz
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
    obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    rfl

theorem companion_combine_frame (a : Bool) (b : Bytes) : TableFrame companionTable (answerCombine a b) := by
  intro s z hz
  cases hc : s.combine.lookup b with
  | some entry =>
    rw [answerCombine_hit a s b entry.1 entry.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | none =>
    cases a <;> simp [answerCombine, StateT.run_bind, hc, observe, privateSample] at hz
    all_goals
      obtain ⟨_, _, _, _, rfl⟩ := hz
      rfl

theorem companion_program_frame (b : Bytes) (e : Challenge) (m : Message) :
    TableFrame companionTable (program b e m) := by
  unfold program
  apply (TableFrame.get companionTable).bind
  intro s
  split
  · apply TableFrame.bind
    · apply TableFrame.modify
      intro t
      rfl
    · intro _
      exact TableFrame.pure companionTable _
  · apply TableFrame.bind
    · apply TableFrame.modify
      intro t
      rfl
    · intro _
      exact (TableFrame.lift companionTable _).bind (fun _ => TableFrame.pure companionTable _)

/-- A companion miss samples a new digest uniformly. Cache hits are free. -/
theorem companion_second_collision (s : State) (b : Bytes) (hs : s.second.values.Nodup) :
    Pr{let z ← simulateQ primitiveImpl ((answerSecond b).run s)}[¬ z.2.second.values.Nodup] ≤
      (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  cases hc : s.second.lookup b with
  | some h => simp [answerSecond, StateT.run_bind, hc, hs]
  | none =>
    simpa [answerSecond, StateT.run_bind, hc, privateSample, DualCurveSecurity.Managed.Table.insert, hs,
      List.nodup_cons] using Managed.challenge_hits_values s.second.values

end DualCurveSecurity.Strong.First
