module

public import DualCurveSecurity.ManagedOracle
public import DualCurveSecurity.Encoding
public import DualCurveSecurity.ManagedInvariant

@[expose] public section
namespace DualCurveSecurity.Managed
open DCS OracleSpec OracleComp

def Table.Covered (t : Table Challenge) : Prop :=
  ∀ b h, t.lookup b = some h → h ∈ t.values

def Table.AnswerInjective (t : Table Challenge) : Prop :=
  ∀ b c h, t.lookup b = some h → t.lookup c = some h → b = c

theorem Table.covered_empty : ({} : Table Challenge).Covered := by
  intro b h he
  cases he

theorem Table.injective_empty : ({} : Table Challenge).AnswerInjective := by
  intro b c h he
  cases he

theorem Table.Covered.insert {t : Table Challenge} (hc : t.Covered) (b : Bytes) (h : Challenge) :
    (t.insert b h).Covered := by
  intro input answer he
  by_cases hi : input = b
  · subst input
    rw [Table.lookup_insert, Option.some.injEq] at he
    subst answer
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hc input answer
      ((Table.lookup_insert_ne t b input h hi).symm.trans he))

theorem Table.AnswerInjective.insert {t : Table Challenge} (hi : t.AnswerInjective)
    (hc : t.Covered) (b : Bytes) (h : Challenge) (hn : h ∉ t.values) :
    (t.insert b h).AnswerInjective := by
  intro input other answer he hf
  by_cases heq : input = b
  · subst input
    rw [Table.lookup_insert, Option.some.injEq] at he
    subst answer
    by_cases hfq : other = b
    · exact hfq.symm
    · exact False.elim (hn (hc other h
        ((Table.lookup_insert_ne t b other h hfq).symm.trans hf)))
  · by_cases hfq : other = b
    · subst other
      rw [Table.lookup_insert, Option.some.injEq] at hf
      subst answer
      exact False.elim (hn (hc input h
        ((Table.lookup_insert_ne t b input h heq).symm.trans he)))
    · exact hi input other answer
        ((Table.lookup_insert_ne t b input h heq).symm.trans he)
        ((Table.lookup_insert_ne t b other h hfq).symm.trans hf)

def CollisionState (s : State) : Prop :=
  s.second.Covered ∧ (s.collision = false → s.second.AnswerInjective)

theorem collisionState_empty : CollisionState ({} : State) :=
  ⟨Table.covered_empty, fun _ => Table.injective_empty⟩

theorem collisionState_recordSecond (s : State) (b : Bytes) (h : Challenge) (fresh : Bool)
    (hs : CollisionState s) : CollisionState (recordSecond s b h fresh) := by
  cases fresh with
  | false =>
    simpa only [CollisionState, recordSecond, Bool.false_and, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte] using hs
  | true =>
    refine ⟨hs.1.insert b h, ?_⟩
    intro hf
    change (s.collision || s.second.values.contains h) = false at hf
    have hp := Bool.or_eq_false_iff.mp hf
    have hn : h ∉ s.second.values := by
      intro hm
      have he : s.second.values.contains h = true := List.contains_iff_mem.mpr hm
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
  frame s t hsecond _ _ hcollision _ hs := by
    simpa only [CollisionState, ← hsecond, ← hcollision] using hs
  inner s b h fresh hs _ := collisionState_recordSecond s b h fresh hs
  combine _ _ hs := hs

end DualCurveSecurity.Managed
