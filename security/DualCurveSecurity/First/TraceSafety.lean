module

public import DualCurveSecurity.TraceSafety
public import DualCurveSecurity.First.ManagedInvariant

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec

def CollisionState (s : State) : Prop :=
  s.first.Covered ∧ (s.collision = false → s.first.AnswerInjective)

theorem collisionState_empty : CollisionState ({} : State) :=
  ⟨DualCurveSecurity.Managed.Table.covered_empty, fun _ => DualCurveSecurity.Managed.Table.injective_empty⟩

theorem collisionState_recordFirst (s : State) (b : Bytes) (h : Challenge) (fresh : Bool)
    (hs : CollisionState s) : CollisionState (recordFirst s b h fresh) := by
  cases fresh with
  | false =>
    simpa only [CollisionState, recordFirst, Bool.false_and, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte] using hs
  | true =>
    refine ⟨hs.1.insert b h, ?_⟩
    intro hf
    change (s.collision || s.first.values.contains h) = false at hf
    have hp := Bool.or_eq_false_iff.mp hf
    have hn : h ∉ s.first.values := by
      intro hm
      have he : s.first.values.contains h = true := List.contains_iff_mem.mpr hm
      rw [he] at hp
      cases hp.2
    exact (hs.2 hp.1).insert hs.1 b h hn

/-- A false collision flag excludes collisions in the actual recorded trace.
The history hypothesis is already established for complete source executions. -/
theorem no_collision_of_flag (s : State) (hh : History s) (hs : CollisionState s)
    (hf : s.collision = false) : ¬ Fixing.InnerCollision s.trace := by
  rintro ⟨a, b, input, other, digest, ha, hb, hne⟩
  obtain ⟨e, he, hed⟩ := hh input digest (List.mem_of_getElem? ha)
  obtain ⟨f, hf', hfd⟩ := hh other digest (List.mem_of_getElem? hb)
  have hef : e = f := (Encoding.raw_challenge_eq e f).mpr (hed.trans hfd.symm)
  subst f
  exact hne (hs.2 hf input other e he hf')

theorem collisionRules : InvariantRules CollisionState where
  frame s t hfirst _ _ hcollision _ hs := by
    simpa only [CollisionState, ← hfirst, ← hcollision] using hs
  inner s b h fresh hs _ := collisionState_recordFirst s b h fresh hs
  combine _ _ hs := hs

end DualCurveSecurity.FirstManaged
