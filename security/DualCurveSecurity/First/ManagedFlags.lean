module

public import DualCurveSecurity.First.ManagedROM
public import DualCurveSecurity.First.ManagedHazards
public import DualCurveSecurity.First.RunGrowth

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec ENNReal

def FlagsEqual (s t : State) : Prop := s.collision = t.collision ∧ s.late = t.late
def FlagsFrame {V : Type} (p : Run V) : Prop :=
  ∀ s z, z ∈ support (p.run s) → FlagsEqual s z.2

theorem FlagsFrame.pure {V : Type} (v : V) : FlagsFrame (pure v) := by
  intro s z hz
  simp only [StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  exact ⟨rfl, rfl⟩

theorem FlagsFrame.lift {V : Type} (p : OracleComp FocusSpec V) : FlagsFrame (liftM p) := by
  intro s z hz
  have hr : (liftM p : Run V).run s = (fun v => (v, s)) <$> p := by simp
  rw [hr, support_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

theorem FlagsFrame.modify (f : State → State) (hf : ∀ s, FlagsEqual s (f s)) :
    FlagsFrame (modify f) := by
  intro s z hz
  simp only [StateT.run_modify, mem_support_pure_iff] at hz
  subst z
  exact hf s

theorem FlagsFrame.bind {V W : Type} {p : Run V} {f : V → Run W}
    (hp : FlagsFrame p) (hf : ∀ v, FlagsFrame (f v)) : FlagsFrame (p >>= f) := by
  intro s z hz
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨v, hv, hz⟩ := hz
  exact ⟨(hp s v hv).1.trans (hf v.1 v.2 z hz).1,
    (hp s v hv).2.trans (hf v.1 v.2 z hz).2⟩

theorem second_fields (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerSecond b).run s)) :
    z.2.first = s.first ∧ z.2.combineFields = s.combineFields ∧ FlagsEqual s z.2 := by
  cases hc : s.second.lookup b with
  | some h =>
    have he : (answerSecond b).run s = pure (h, s) := by simp [answerSecond, StateT.run_bind, hc]
    rw [he, mem_support_pure_iff] at hz
    subst z
    exact ⟨rfl, rfl, rfl, rfl⟩
  | none =>
    have he : (answerSecond b).run s =
        (fun h => (h, { s with second := s.second.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem combine_flags (adv : Bool) (b : Bytes) : FlagsFrame (answerCombine adv b) := by
  intro s z hz
  cases hc : s.combine.lookup b with
  | some pair =>
    rw [answerCombine_hit adv s b pair.1 pair.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, rfl⟩
  | none =>
    cases adv <;> simp [answerCombine, StateT.run_bind, hc, observe, privateSample] at hz
    · obtain ⟨_, _, _, _, rfl⟩ := hz
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, _, _, rfl⟩ := hz
      exact ⟨rfl, rfl⟩

theorem second_flags (b : Bytes) : FlagsFrame (answerSecond b) :=
  fun s z hz => (second_fields b s z hz).2.2

theorem program_flags (b : Bytes) (h : Challenge) (m : Message) : FlagsFrame (program b h m) := by
  intro s z hz
  by_cases hc : (s.combine.lookup b).isSome
  · have he : (program b h m).run s = pure (false, { s with badSim := true }) := by
      simp [program, StateT.run_bind, hc]
    rw [he, mem_support_pure_iff] at hz
    subst z
    exact ⟨rfl, rfl⟩
  · have he : (program b h m).run s = (fun _ => (true,
        { recordCombine s b with
          combine := (recordCombine s b).combine.insert b (h, .signing)
          programmed := (b, m) :: (recordCombine s b).programmed
          signed := m :: (recordCombine s b).signed })) <$> spyQuery (.combine b (some .signing)) := by
      simp [program, StateT.run_bind, hc, observe, Functor.map_map]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨rfl, rfl⟩

/-- Preserve either sticky oracle marker through arbitrary future work that
does not evaluate the surviving-inner oracle. -/
theorem FlagsFrame.prEvent {V : Type} {p : Run V} (hp : FlagsFrame p)
    (s : State) (flag : State → Bool)
    (hflag : ∀ a b, FlagsEqual a b → flag a = flag b) :
    Pr{let z ← simulateQ FirstReduction.primitiveImpl (p.run s)}[flag z.2] =
      Pr{let _ ← simulateQ FirstReduction.primitiveImpl (p.run s)}[flag s] := by
  apply prEvent_congr_of_support
  intro z hz
  rw [← hflag s z.2 (hp s z (support_simulateQ_subset _ _ hz))]

theorem FlagsFrame.event_zero {V : Type} {p : Run V} (hp : FlagsFrame p)
    (s : State) (flag : State → Bool)
    (hflag : ∀ a b, FlagsEqual a b → flag a = flag b) (hs : flag s = false) :
    Pr{let z ← simulateQ FirstReduction.primitiveImpl (p.run s)}[flag z.2] = 0 := by
  rw [hp.prEvent s flag hflag]
  simp [hs]

theorem first_collision (s : State) (b : Bytes) (hs : s.collision = false) :
    Pr{let z ← simulateQ FirstReduction.primitiveImpl ((answerFirst b).run s)}[z.2.collision] ≤
      (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  cases hc : s.first.lookup b with
  | some h =>
    rw [answerFirst_hit s b h hc]
    simp [recordFirst, hs]
  | none =>
    have he : simulateQ FirstReduction.primitiveImpl ((answerFirst b).run s) =
        (fun h => (h, recordFirst s b h true)) <$> ($ᵗ Challenge) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample, observe]
    rw [he, prEvent_map]
    exact collision_step s b hs

theorem first_late (s : State) (b : Bytes) (hs : s.late = false) :
    Pr{let z ← simulateQ FirstReduction.primitiveImpl ((answerFirst b).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  cases hc : s.first.lookup b with
  | some h =>
    rw [answerFirst_hit s b h hc]
    simp [recordFirst, hs]
  | none =>
    have he : simulateQ FirstReduction.primitiveImpl ((answerFirst b).run s) =
        (fun h => (h, recordFirst s b h true)) <$> ($ᵗ Challenge) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample, observe]
    rw [he, prEvent_map]
    exact late_step s b hs

end DualCurveSecurity.FirstManaged
