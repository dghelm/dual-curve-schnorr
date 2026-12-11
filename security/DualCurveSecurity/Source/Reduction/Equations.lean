module

public import DualCurveSecurity.Source.Reduction.Oracle

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

def fresh64 (side : Survivor) (adversarial : Bool) (s : State) (b : Bytes) (h : Challenge) : State :=
  { recordCombine side s b with
    cache := s.cache.insert b (h, if adversarial then .adversary s.focusCount s.trace.length else .verification)
    focusCount := if adversarial then s.focusCount + 1 else s.focusCount }

def programState (side : Survivor) (s : State) (w : StoredReply) : State :=
  { recordCombine side s w.input with
    cache := s.cache.insert w.input (w.signature.challenge, .signing)
    programmed := w :: s.programmed
    replyLog := s.replyLog ++ [⟨w.message, w.envelope⟩] }

theorem answerHash_inner_hit (side : Survivor) (adv : Bool) (b : Bytes) (s : State)
    (e : Challenge) (o : Origin) (hb : b.length ≠ 64) (hc : s.cache.lookup b = some (e, o)) :
    (answerHash side adv b).run s =
      (fun _ => (e, recordInner s b e false)) <$> spyQuery (.inner b e) := by
  simp [answerHash, StateT.run_bind, hb, hc, observe, Functor.map_map]

theorem answerHash_inner_miss (side : Survivor) (adv : Bool) (b : Bytes) (s : State)
    (hb : b.length ≠ 64) (hc : s.cache.lookup b = none) :
    (answerHash side adv b).run s = (do
      let e ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
      (fun _ => (e, recordInner s b e true)) <$> spyQuery (.inner b e)) := by
  simp [answerHash, StateT.run_bind, hb, hc, privateSample, observe, Functor.map_map]

theorem answerHash_64_hit (side : Survivor) (adv : Bool) (b : Bytes) (s : State)
    (e : Challenge) (o : Origin) (hb : b.length = 64) (hc : s.cache.lookup b = some (e, o)) :
    (answerHash side adv b).run s =
      (fun _ => (e, recordCombine side s b)) <$> spyQuery (.combine b none) := by
  simp [answerHash, StateT.run_bind, hb, hc, observe, Functor.map_map]

theorem answerHash_64_miss (side : Survivor) (adv : Bool) (b : Bytes) (s : State)
    (hb : b.length = 64) (hc : s.cache.lookup b = none) :
    (answerHash side adv b).run s = (do
      let _ ← spyQuery (.combine b (some (if adv then .adversary s.focusCount s.trace.length else .verification)))
      let e ← if adv then
          (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge)
        else (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
      pure (e, fresh64 side adv s b e)) := by
  cases adv <;> simp [answerHash, StateT.run_bind, hb, hc, observe, privateSample, fresh64, recordCombine]

theorem returnReply_run (m : Message) (bs : Envelope) (s : State) :
    (returnReply m bs).run s = pure (bs, {s with replyLog := s.replyLog ++ [⟨m, bs⟩]}) := by
  simp [returnReply]

theorem fail_run (m : Message) (s : State) :
    (fail m).run s = pure (none, {s with badSim := true, replyLog := s.replyLog ++ [⟨m, none⟩]}) := by
  simp [fail, returnReply_run, StateT.run_bind]

theorem program_hit (side : Survivor) (s : State) (w : StoredReply)
    (hc : (s.cache.lookup w.input).isSome) : (program side w).run s = (fail w.message).run s := by
  simp [program, StateT.run_bind, hc]

theorem program_miss (side : Survivor) (s : State) (w : StoredReply)
    (hc : s.cache.lookup w.input = none) :
    (program side w).run s =
      (fun _ => (w.envelope, programState side s w)) <$> spyQuery (.combine w.input (some .signing)) := by
  simp [program, StateT.run_bind, hc, observe, programState, Functor.map_map]

end DualCurveSecurity.Source.Reduction
