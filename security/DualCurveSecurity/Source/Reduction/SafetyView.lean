module

public import DualCurveSecurity.Source.Reduction.Transition
public import DualCurveSecurity.LateSafety

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

/-- Proof-only projection to the existing trace-invariant interface. Its second
field is the analytical non-64 projection of the ONE real cache. The other old
cache fields are empty and are never used to implement an oracle. -/
def safetyView (s : State) : Managed.State :=
  { second := innerTable s.cache, trace := s.trace, combineFields := s.combineFields,
    collision := s.collision, late := s.late }

@[simp] theorem safetyView_empty : safetyView {} = {} := rfl

variable {Inv : Managed.State → Prop}

theorem invariant_recordInner (I : Managed.InvariantRules Inv) (s : State) (b : Bytes)
    (e : Challenge) (fresh : Bool) (hb : b.length ≠ 64) (hs : Inv (safetyView s))
    (hc : if fresh then (innerTable s.cache).lookup b = none else (innerTable s.cache).lookup b = some e) :
    Inv (safetyView (recordInner s b e fresh)) := by
  have he : safetyView (recordInner s b e fresh) = Managed.recordSecond (safetyView s) b e fresh := by
    cases fresh <;> simp [safetyView, recordInner, Managed.recordSecond, innerTable, Managed.Table.insert, hb]
  rw [he]
  exact I.inner _ _ _ _ hs hc

theorem invariant_recordCombine (I : Managed.InvariantRules Inv) (side : Survivor) (s : State) (b : Bytes)
    (hs : Inv (safetyView s)) : Inv (safetyView (recordCombine side s b)) := by
  let dummy : Bytes := List.replicate 132 0 ++ targetField side b
  have he : Managed.secondField dummy = targetField side b := by simp [Managed.secondField, dummy]
  exact I.frame (Managed.recordCombine (safetyView s) dummy) (safetyView (recordCombine side s b))
    rfl (by simp [safetyView, Managed.recordCombine, recordCombine, he])
    (by simp [safetyView, Managed.recordCombine, recordCombine, he]) rfl rfl (I.combine _ _ hs)

theorem invariant_fresh64 (I : Managed.InvariantRules Inv) (side : Survivor) (adv : Bool)
    (s : State) (b : Bytes) (e : Challenge) (hb : b.length = 64) (hs : Inv (safetyView s)) :
    Inv (safetyView (fresh64 side adv s b e)) := by
  have he : safetyView (fresh64 side adv s b e) = safetyView (recordCombine side s b) := by
    simp [safetyView, fresh64, recordCombine, innerTable, Managed.Table.insert, hb]
  rw [he]
  exact invariant_recordCombine I side s b hs

theorem invariant_programState (I : Managed.InvariantRules Inv) (side : Survivor) (s : State)
    (w : StoredReply) (hs : Inv (safetyView s)) : Inv (safetyView (programState side s w)) := by
  have hw : w.input.length = 64 := Source.combineInput_length _ _
  have he : safetyView (programState side s w) = safetyView (recordCombine side s w.input) := by
    simp [safetyView, programState, recordCombine, innerTable, Managed.Table.insert, hw]
  rw [he]
  exact invariant_recordCombine I side s w.input hs

theorem invariant_hash_step (I : Managed.InvariantRules Inv) {side adv b s z}
    (hs : Inv (safetyView s)) (h : HashStep side adv b s z) : Inv (safetyView z.2) := by
  cases h with
  | innerHit e o hb hc =>
    exact invariant_recordInner I s b e false hb hs (by simp [innerTable_lookup, hb, hc])
  | innerMiss e hb hc =>
    exact invariant_recordInner I s b e true hb hs (by simp [innerTable_lookup, hb, hc])
  | combineHit e o hb hc => exact invariant_recordCombine I side s b hs
  | combineMiss e hb hc => exact invariant_fresh64 I side adv s b e hb hs

theorem hash_invariant (I : Managed.InvariantRules Inv) (side : Survivor) (adv : Bool) (b : Bytes) :
    StateT.PreservesInv (answerHash side adv b) (fun s => Inv (safetyView s)) := by
  intro s hs z hz
  exact invariant_hash_step I hs (answerHash_step side adv b s z hz)

theorem base_invariant (I : Managed.InvariantRules Inv) (side : Survivor) (adv : Bool) :
    QueryImpl.PreservesInv (baseImpl side adv) (fun s => Inv (safetyView s)) := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · exact hash_invariant I side adv b

end DualCurveSecurity.Source.Reduction
