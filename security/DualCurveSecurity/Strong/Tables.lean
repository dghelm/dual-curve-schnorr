module

public import DualCurveSecurity.TraceSafety

@[expose] public section
namespace DualCurveSecurity.Strong
open DCS OracleComp OracleSpec Managed

/-- Cache entries already answered are never changed. -/
def Extends {V : Type} (a b : Table V) : Prop :=
  ∀ k v, a.lookup k = some v → b.lookup k = some v

theorem Extends.refl {V : Type} (a : Table V) : Extends a a := fun _ _ h => h

theorem Extends.trans {V : Type} {a b c : Table V} (h : Extends a b) (g : Extends b c) :
    Extends a c := fun k v hv => g k v (h k v hv)

theorem extends_insert {V : Type} (t : Table V) (b : Bytes) (v : V)
    (hb : t.lookup b = none) : Extends t (t.insert b v) := by
  intro k w hw
  by_cases hk : k = b
  · subst k
    rw [hb] at hw
    cases hw
  · rwa [Managed.Table.lookup_insert_ne t b k v hk]

theorem table_covered (t : Table Challenge) : t.Covered := by
  induction t with
  | empty => exact Managed.Table.covered_empty
  | entry t b v ih => exact ih.insert b v

theorem table_injective_of_nodup (t : Table Challenge) (h : t.values.Nodup) :
    t.AnswerInjective := by
  induction t with
  | empty => exact Managed.Table.injective_empty
  | entry t b v ih =>
    have hh := List.nodup_cons.mp h
    exact (ih hh.2).insert (table_covered t) b v hh.1

structure CacheExtends (s t : State) : Prop where
  first : Extends s.first t.first
  second : Extends s.second t.second
  combine : Extends s.combine t.combine

theorem CacheExtends.refl (s : State) : CacheExtends s s :=
  ⟨Extends.refl _, Extends.refl _, Extends.refl _⟩

theorem CacheExtends.trans {s t u : State} (h : CacheExtends s t) (g : CacheExtends t u) :
    CacheExtends s u := ⟨h.first.trans g.first, h.second.trans g.second, h.combine.trans g.combine⟩

end DualCurveSecurity.Strong
