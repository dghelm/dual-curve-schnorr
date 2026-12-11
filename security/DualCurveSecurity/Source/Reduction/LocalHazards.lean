module

public import DualCurveSecurity.Source.Reduction.ROM
public import DualCurveSecurity.Source.Reduction.Growth
public import DualCurveSecurity.ManagedHazards

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp ENNReal

theorem innerTable_length (t : Managed.Table Cell) : (innerTable t).values.length ≤ t.keys.length := by
  induction t with
  | empty => exact Nat.le_refl _
  | entry t b v ih =>
    by_cases hb : b.length = 64 <;> simp [innerTable, hb, Managed.Table.insert] <;> omega

def FlagsEqual (s t : State) : Prop := s.collision = t.collision ∧ s.late = t.late
def FlagsFrame {V : Type} (p : Run V) : Prop :=
  ∀ s z, z ∈ support (p.run s) → FlagsEqual s z.2

theorem FlagsFrame.pure {V : Type} (v : V) : FlagsFrame (pure v) := by
  intro s z hz
  rw [StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  exact ⟨rfl, rfl⟩

theorem FlagsFrame.bind {V W : Type} {p : Run V} {f : V → Run W}
    (hp : FlagsFrame p) (hf : ∀ v, FlagsFrame (f v)) : FlagsFrame (p >>= f) := by
  intro s z hz
  rw [StateT.run_bind] at hz
  obtain ⟨v, hv, hz⟩ := mem_support_bind_peel _ _ hz
  exact ⟨(hp s v hv).1.trans (hf v.1 v.2 z hz).1,
    (hp s v hv).2.trans (hf v.1 v.2 z hz).2⟩

theorem returnReply_flags (m : Message) (bs : Envelope) : FlagsFrame (returnReply m bs) := by
  intro s z hz
  rw [returnReply_run, mem_support_pure_iff] at hz
  subst z
  exact ⟨rfl, rfl⟩

theorem fail_flags (m : Message) : FlagsFrame (fail m) := by
  intro s z hz
  rw [fail_run, mem_support_pure_iff] at hz
  subst z
  exact ⟨rfl, rfl⟩

theorem program_flags (side : Survivor) (w : StoredReply) : FlagsFrame (program side w) := by
  intro s z hz
  cases hc : s.cache.lookup w.input with
  | some cell =>
    rw [program_hit side s w (by simp [hc])] at hz
    exact fail_flags w.message s z hz
  | none =>
    rw [program_miss side s w hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, rfl⟩

theorem hash64_flags (side : Survivor) (adv : Bool) (b : Bytes) (hb : b.length = 64) :
    FlagsFrame (answerHash side adv b) := by
  intro s z hz
  cases answerHash_step side adv b s z hz with
  | innerHit e o hn hc => exact (hn hb).elim
  | innerMiss e hn hc => exact (hn hb).elim
  | combineHit => exact ⟨rfl, rfl⟩
  | combineMiss => exact ⟨rfl, rfl⟩

theorem FlagsFrame.event_zero {V : Type} {p : Run V} (hp : FlagsFrame p)
    (s : State) (flag : State → Bool) (hflag : ∀ a b, FlagsEqual a b → flag a = flag b)
    (hs : flag s = false) : Pr{let z ← simulateQ primitiveImpl (p.run s)}[flag z.2] = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz he
  have h := hflag s z.2 (hp s z (support_simulateQ_subset _ _ hz))
  rw [← h, hs] at he
  exact Bool.false_ne_true he

theorem hash_collision (side : Survivor) (adv : Bool) (b : Bytes) (s : State) (hs : s.collision = false) :
    Pr{let z ← simulateQ primitiveImpl ((answerHash side adv b).run s)}[z.2.collision] ≤
      ((innerTable s.cache).values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  by_cases hb : b.length = 64
  · rw [(hash64_flags side adv b hb).event_zero s (fun t => t.collision) (fun _ _ h => h.1) hs]
    exact zero_le
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [answerHash_inner_hit side adv b s cell.1 cell.2 hb hc]
      simp [recordInner, hs, prEvent_norm]
    | none =>
      rw [answerHash_inner_miss side adv b s hb hc]
      simpa only [simulateQ_bind, simulateQ_map, primitive_sample, primitive_spy, map_pure,
        pure_bind, prEvent_norm, recordInner, hs, Bool.false_or, Bool.true_and,
        List.contains_iff_mem] using Managed.challenge_hits_values (innerTable s.cache).values

theorem hash_late (side : Survivor) (adv : Bool) (b : Bytes) (s : State) (hs : s.late = false) :
    Pr{let z ← simulateQ primitiveImpl ((answerHash side adv b).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  by_cases hb : b.length = 64
  · rw [(hash64_flags side adv b hb).event_zero s (fun t => t.late) (fun _ _ h => h.2) hs]
    exact zero_le
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [answerHash_inner_hit side adv b s cell.1 cell.2 hb hc]
      simp [recordInner, hs, prEvent_norm]
    | none =>
      rw [answerHash_inner_miss side adv b s hb hc]
      simpa only [simulateQ_bind, simulateQ_map, primitive_sample, primitive_spy, map_pure,
        pure_bind, prEvent_norm, recordInner, hs, Bool.false_or, Bool.true_and,
        List.contains_iff_mem] using challenge_hits_list s.combineFields

end DualCurveSecurity.Source.Reduction
