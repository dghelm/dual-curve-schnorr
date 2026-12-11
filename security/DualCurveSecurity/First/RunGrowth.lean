module

public import DualCurveSecurity.First.ManagedOracle
public import VCVio.OracleComp.QueryTracking.QueryBound.Counter

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec

/-- Sizes count actual surviving-inner definitions and distinct combiner
targets. Repeated evaluations do not consume a fresh-definition slot. -/
def SizeBounds (s t : State) (a b : Nat) : Prop :=
  s.first.values.length ≤ t.first.values.length ∧
  t.first.values.length ≤ s.first.values.length + a ∧
  s.combineFields.length ≤ t.combineFields.length ∧
  t.combineFields.length ≤ s.combineFields.length + b

theorem SizeBounds.refl (s : State) (a b : Nat) : SizeBounds s s a b := by
  unfold SizeBounds
  omega

theorem SizeBounds.trans {s t u : State} {a b c d k l : Nat}
    (h : SizeBounds s t a b) (g : SizeBounds t u c d)
    (hk : a + c ≤ k) (hl : b + d ≤ l) : SizeBounds s u k l := by
  unfold SizeBounds at *
  omega

def Grow {V : Type} (p : Run V) (a b : Nat) : Prop :=
  ∀ s z, z ∈ support (p.run s) → SizeBounds s z.2 a b

theorem Grow.pure {V : Type} (v : V) (a b : Nat) : Grow (pure v) a b := by
  intro s z hz
  simp only [StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  exact SizeBounds.refl s a b

theorem Grow.get : Grow get 0 0 := by
  intro s z hz
  simp only [StateT.run_get, mem_support_pure_iff] at hz
  subst z
  exact SizeBounds.refl s 0 0

theorem Grow.modify (f : State → State) (a b : Nat)
    (hf : ∀ s, SizeBounds s (f s) a b) : Grow (modify f) a b := by
  intro s z hz
  simp only [StateT.run_modify, mem_support_pure_iff] at hz
  subst z
  exact hf s

theorem Grow.bind {V W : Type} {p : Run V} {f : V → Run W} {a b c d k l : Nat}
    (hp : Grow p a b) (hf : ∀ v, Grow (f v) c d)
    (hk : a + c ≤ k) (hl : b + d ≤ l) : Grow (p >>= f) k l := by
  intro s z hz
  rw [StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨v, hv, hz⟩ := hz
  exact (hp s v hv).trans (hf v.1 v.2 z hz) hk hl

theorem Grow.then {V W : Type} {p : Run V} {f : V → Run W} {a b k l : Nat}
    (hp : Grow p a b) (hk : a ≤ k) (hl : b ≤ l)
    (hf : ∀ v, Grow (f v) (k-a) (l-b)) : Grow (p >>= f) k l :=
  hp.bind hf (by omega) (by omega)

theorem Grow.lift {V : Type} (p : OracleComp FocusSpec V) : Grow (liftM p) 0 0 := by
  intro s z hz
  have hr : (liftM p : Run V).run s = (fun v => (v, s)) <$> p := by simp
  rw [hr, support_map] at hz
  obtain ⟨v, _, hz⟩ := hz
  subst z
  exact SizeBounds.refl s 0 0

theorem privateSample_grow {V : Type} (p : ProbComp V) : Grow (privateSample p) 0 0 :=
  Grow.lift _

theorem observe_grow (e : Spy) : Grow (observe e) 0 0 := Grow.lift _

theorem size_recordFirst (s : State) (b : Bytes) (h : Challenge) (fresh : Bool) :
    SizeBounds s (recordFirst s b h fresh) 1 0 := by
  cases fresh <;> simp [SizeBounds, recordFirst, DualCurveSecurity.Managed.Table.insert]

theorem size_recordCombine (s : State) (b : Bytes) : SizeBounds s (recordCombine s b) 0 1 := by
  by_cases hb : firstField b ∈ s.combineFields
  · simp [SizeBounds, recordCombine, List.insert, hb]
  · simp [SizeBounds, recordCombine, List.insert, hb]

theorem second_grow (b : Bytes) : Grow (answerSecond b) 0 0 := by
  unfold answerSecond
  apply Grow.then Grow.get (by omega) (by omega)
  intro s
  split
  · exact Grow.pure _ _ _
  · apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro h
    refine Grow.then (a := 0) (b := 0) ?_ (by omega) (by omega) ?_
    · apply Grow.modify
      intro t
      exact SizeBounds.refl t _ _
    intro _
    exact Grow.pure _ _ _

theorem first_grow (b : Bytes) : Grow (answerFirst b) 1 0 := by
  unfold answerFirst
  apply Grow.then Grow.get (by omega) (by omega)
  intro s
  split
  · apply Grow.then (Grow.modify _ 1 0 (fun t => size_recordFirst t b _ false)) (by omega) (by omega)
    intro _
    exact Grow.then (observe_grow _) (by omega) (by omega) (fun _ => Grow.pure _ _ _)
  · apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro h
    apply Grow.then (Grow.modify _ 1 0 (fun t => size_recordFirst t b h true)) (by omega) (by omega)
    intro _
    exact Grow.then (observe_grow _) (by omega) (by omega) (fun _ => Grow.pure _ _ _)

theorem combine_grow (adv : Bool) (b : Bytes) : Grow (answerCombine adv b) 0 1 := by
  unfold answerCombine
  apply Grow.then Grow.get (by omega) (by omega)
  intro s
  split
  · refine Grow.then (a := 0) (b := 1) ?_ (by omega) (by omega) ?_
    · apply Grow.modify
      intro t
      exact size_recordCombine t b
    intro _
    exact Grow.then (observe_grow _) (by omega) (by omega) (fun _ => Grow.pure _ _ _)
  · split
    · apply Grow.then (Grow.modify _ 0 1 (fun t => size_recordCombine t b)) (by omega) (by omega)
      intro _
      apply Grow.then (observe_grow _) (by omega) (by omega)
      intro _
      apply Grow.then (Grow.lift _) (by omega) (by omega)
      intro h
      exact Grow.then (Grow.modify _ 0 0 (fun _ => SizeBounds.refl _ _ _))
        (by omega) (by omega) (fun _ => Grow.pure _ _ _)
    · apply Grow.then (Grow.modify _ 0 1 (fun t => size_recordCombine t b)) (by omega) (by omega)
      intro _
      apply Grow.then (observe_grow _) (by omega) (by omega)
      intro _
      apply Grow.then (privateSample_grow _) (by omega) (by omega)
      intro h
      exact Grow.then (Grow.modify _ 0 0 (fun _ => SizeBounds.refl _ _ _))
        (by omega) (by omega) (fun _ => Grow.pure _ _ _)

theorem program_grow (b : Bytes) (h : Challenge) (m : Message) : Grow (program b h m) 0 1 := by
  unfold program
  apply Grow.then Grow.get (by omega) (by omega)
  intro s
  split
  · exact Grow.then (Grow.modify _ 0 0 (fun _ => SizeBounds.refl _ _ _))
      (by omega) (by omega) (fun _ => Grow.pure _ _ _)
  · refine Grow.then (a := 0) (b := 1) ?_ (by omega) (by omega) ?_
    · apply Grow.modify
      intro t
      exact size_recordCombine t b
    intro _
    exact Grow.then (observe_grow _) (by omega) (by omega) (fun _ => Grow.pure _ _ _)

end DualCurveSecurity.FirstManaged
