module

public import DualCurveSecurity.TraceSafety
public import DualCurveSecurity.TraceEvents

@[expose] public section
namespace DualCurveSecurity.Managed
open DCS OracleSpec OracleComp

def Recorded (s : State) : Prop :=
  ∀ b h, s.second.lookup b = some h → Fixing.Event.inner b h.bytes ∈ s.trace

def CombineCovered (s : State) : Prop :=
  ∀ h, Fixing.Event.combine h ∈ s.trace → h ∈ s.combineFields

def LateState (s : State) : Prop :=
  Recorded s ∧ CombineCovered s ∧ (s.late = false → ¬ Fixing.LateFirstPreimage s.trace)

theorem lateState_empty : LateState ({} : State) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b h he
    cases he
  · intro h hh
    cases hh
  · intro _
    rintro ⟨c, _, _, h, hc, _⟩
    cases hc

theorem recorded_recordSecond (s : State) (b : Bytes) (h : Challenge) (fresh : Bool)
    (hs : Recorded s) : Recorded (recordSecond s b h fresh) := by
  intro input answer he
  cases fresh with
  | false => exact List.mem_append_left _ (hs input answer he)
  | true =>
    change (s.second.insert b h).lookup input = some answer at he
    by_cases hi : input = b
    · subst input
      rw [Table.lookup_insert, Option.some.injEq] at he
      subst answer
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (hs input answer
        ((Table.lookup_insert_ne s.second b input h hi).symm.trans he))

theorem combineCovered_recordSecond (s : State) (b : Bytes) (h : Challenge) (fresh : Bool)
    (hs : CombineCovered s) : CombineCovered (recordSecond s b h fresh) := by
  intro g hg
  simp only [recordSecond, List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | hg
  · exact hs g hg
  · cases hg

theorem lateState_recordSecond (s : State) (b : Bytes) (h : Challenge) (fresh : Bool)
    (hs : LateState s)
    (hc : if fresh then s.second.lookup b = none else s.second.lookup b = some h) :
    LateState (recordSecond s b h fresh) := by
  refine ⟨recorded_recordSecond s b h fresh hs.1, combineCovered_recordSecond s b h fresh hs.2.1, ?_⟩
  intro hf
  cases fresh with
  | false =>
    have hold : s.late = false := by simpa only [recordSecond, Bool.false_and, Bool.or_false] using hf
    exact Fixing.no_late_append_inner s.trace b h.bytes (hs.2.2 hold) (Or.inl ⟨h.bytes, hs.1 b h hc⟩)
  | true =>
    change (s.late || s.combineFields.contains h.bytes) = false at hf
    have hp := Bool.or_eq_false_iff.mp hf
    apply Fixing.no_late_append_inner s.trace b h.bytes (hs.2.2 hp.1)
    right
    intro c he
    have hm := hs.2.1 h.bytes (List.mem_of_getElem? he)
    have hc' : s.combineFields.contains h.bytes = true := List.contains_iff_mem.mpr hm
    rw [hc'] at hp
    cases hp.2

theorem lateState_recordCombine (s : State) (b : Bytes) (hs : LateState s) :
    LateState (recordCombine s b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro input h he
    exact List.mem_append_left _ (hs.1 input h he)
  · intro h hh
    simp only [recordCombine, List.mem_append, List.mem_singleton] at hh
    change h ∈ s.combineFields.insert (secondField b)
    rcases hh with hh | hh
    · exact List.mem_insert_of_mem (hs.2.1 h hh)
    · cases hh
      exact List.mem_insert_self
  · intro hf
    exact Fixing.no_late_append_combine s.trace (secondField b) (hs.2.2 hf)

theorem lateRules : InvariantRules LateState where
  frame s t hsecond htrace hcombine _ hlate hs := by
    simpa only [LateState, Recorded, CombineCovered, ← hsecond, ← htrace, ← hcombine, ← hlate] using hs
  inner := lateState_recordSecond
  combine := lateState_recordCombine

end DualCurveSecurity.Managed
