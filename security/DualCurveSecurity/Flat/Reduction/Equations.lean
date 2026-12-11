module

public import DualCurveSecurity.Flat.Reduction.State

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp

theorem hash_hit (adv : Bool) (b : Bytes) (s : State) (e : Challenge) (o : Origin)
    (hc : s.cache.lookup b = some (e,o)) :
    (answerHash adv b).run s = (fun _ => (e, record s b)) <$> spyQuery (.combine b none) := by
  simp [answerHash, StateT.run_bind, hc, observe, Functor.map_map]

theorem hash_miss (adv : Bool) (b : Bytes) (s : State) (hc : s.cache.lookup b = none) :
    (answerHash adv b).run s = (do
      let _ ← spyQuery (.combine b (some (if adv then .adversary s.focusCount s.trace.length else .verification)))
      let e ← if adv then focused else (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
      pure (e, fresh adv s b e)) := by
  cases adv <;> simp [answerHash, StateT.run_bind, hc, observe, privateSample, fresh, record, Source.Reduction.recordCombine]

theorem program_hit (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) (s : State)
    (hc : (s.cache.lookup b).isSome) : (program b e m reply).run s = (fail m).run s := by
  simp [program, StateT.run_bind, hc]

theorem program_miss (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) (s : State)
    (hc : s.cache.lookup b = none) :
    (program b e m reply).run s = (fun _ => (reply, programmed s b e m reply)) <$>
      spyQuery (.combine b (some .signing)) := by
  simp [program, StateT.run_bind, hc, observe, Functor.map_map]

inductive HashStep (adv : Bool) (b : Bytes) (s : State) : Challenge × State → Prop
  | hit (e : Challenge) (o : Origin) (hc : s.cache.lookup b = some (e,o)) :
      HashStep adv b s (e, record s b)
  | miss (e : Challenge) (hc : s.cache.lookup b = none) : HashStep adv b s (e, fresh adv s b e)

theorem answerHash_step (adv : Bool) (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerHash adv b).run s)) : HashStep adv b s z := by
  cases hc : s.cache.lookup b with
  | some cell =>
    rw [hash_hit adv b s cell.1 cell.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact .hit _ _ hc
  | none =>
    rw [hash_miss adv b s hc] at hz
    obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
    cases adv <;>
      (obtain ⟨e, _, hz⟩ := mem_support_bind_peel _ _ hz
       rw [mem_support_pure_iff] at hz
       subst z
       exact .miss e hc)

theorem HashStep.other {adv b s z} (h : HashStep adv b s z) (x : Bytes) (hx : x ≠ b) :
    z.2.cache.lookup x = s.cache.lookup x := by
  cases h with
  | hit => rfl
  | miss => exact Managed.Table.lookup_insert_ne _ _ _ _ hx

theorem HashStep.lookup {adv b s z} (h : HashStep adv b s z) : z.2.lookup b = some z.1 := by
  cases h <;> simp [Source.Reduction.State.lookup, record, fresh, recordCombine, *]

theorem HashStep.replyLog {adv b s z} (h : HashStep adv b s z) : z.2.replyLog = s.replyLog := by cases h <;> rfl

theorem HashStep.badSim {adv b s z} (h : HashStep adv b s z) : z.2.badSim = s.badSim := by cases h <;> rfl

theorem HashStep.last {adv b s z} (h : HashStep adv b s z) : z.2.lastCombine = some b := by cases h <;> rfl

/-- An occupied program cell is the ONE old-address abort. -/
theorem program_badSim (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) (s : State)
    (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((program b e m reply).run s)}[z.2.badSim] =
      if (s.cache.lookup b).isSome then 1 else 0 := by
  cases hc : s.cache.lookup b with
  | some cell => rw [program_hit _ _ _ _ _ (by simp [hc]),Source.Reduction.fail_run]; simp
  | none => rw [program_miss _ _ _ _ _ hc]; simp [programmed,record,Source.Reduction.recordCombine,hs]

end DualCurveSecurity.Flat.Reduction
