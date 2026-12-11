module

public import DualCurveSecurity.Strong.Tables
public import DualCurveSecurity.SecondCorollaries

@[expose] public section
namespace DualCurveSecurity.Strong
open DCS OracleComp OracleSpec Managed

/-- A structural frame for a selected finite oracle table. -/
def TableFrame (tab : State → Table Challenge) {V : Type} (p : Run V) : Prop :=
  ∀ s z, z ∈ support (p.run s) → tab z.2 = tab s

variable (tab : State → Table Challenge)

theorem TableFrame.pure {V : Type} (v : V) : TableFrame tab (pure v) := by
  intro s z hz
  simp only [StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  rfl

theorem TableFrame.get : TableFrame tab get := by
  intro s z hz
  simp only [StateT.run_get, mem_support_pure_iff] at hz
  subst z
  rfl

theorem TableFrame.modify (f : State → State) (hf : ∀ s, tab (f s) = tab s) :
    TableFrame tab (modify f) := by
  intro s z hz
  simp only [StateT.run_modify, mem_support_pure_iff] at hz
  subst z
  exact hf s

theorem TableFrame.lift {V : Type} (p : OracleComp FocusSpec V) : TableFrame tab (liftM p) := by
  intro s z hz
  have he : (liftM p : Run V).run s = (fun v => (v, s)) <$> p := by simp
  rw [he, support_map] at hz
  obtain ⟨_, _, rfl⟩ := hz
  rfl

variable {tab} in
theorem TableFrame.bind {V W : Type} {p : Run V} {f : V → Run W}
    (hp : TableFrame tab p) (hf : ∀ v, TableFrame tab (f v)) : TableFrame tab (p >>= f) := by
  intro s z hz
  rw [StateT.run_bind] at hz
  obtain ⟨v, hv, hz⟩ := mem_support_bind_peel _ _ hz
  exact (hf v.1 v.2 z hz).trans (hp s v hv)

variable {tab} in
theorem TableFrame.event_zero {V : Type} {p : Run V} (hp : TableFrame tab p)
    (s : State) (hs : (tab s).values.Nodup) :
    Pr{let z ← simulateQ SecondReduction.primitiveImpl (p.run s)}[¬ (tab z.2).values.Nodup] = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz hb
  exact hb (by rw [hp s z (support_simulateQ_subset _ _ hz)]; exact hs)

/-- Structural table growth, independent of oracle replies and sticky flags. -/
def TableGrow {V : Type} (p : Run V) (n : Nat) : Prop :=
  ∀ s z, z ∈ support (p.run s) →
    (tab s).values.length ≤ (tab z.2).values.length ∧
      (tab z.2).values.length ≤ (tab s).values.length + n

variable {tab} in
theorem TableFrame.grow {V : Type} {p : Run V} (hp : TableFrame tab p) (n : Nat) : TableGrow tab p n := by
  intro s z hz
  rw [hp s z hz]
  omega

theorem TableGrow.pure {V : Type} (v : V) (n : Nat) : TableGrow tab (pure v) n :=
  (TableFrame.pure tab v).grow n

theorem TableGrow.get : TableGrow tab get 0 := (TableFrame.get tab).grow 0

theorem TableGrow.lift {V : Type} (p : OracleComp FocusSpec V) : TableGrow tab (liftM p) 0 :=
  (TableFrame.lift tab p).grow 0

theorem TableGrow.modify (f : State → State) (n : Nat)
    (hf : ∀ s, (tab s).values.length ≤ (tab (f s)).values.length ∧
      (tab (f s)).values.length ≤ (tab s).values.length + n) : TableGrow tab (modify f) n := by
  intro s z hz
  simp only [StateT.run_modify, mem_support_pure_iff] at hz
  subst z
  exact hf s

variable {tab} in
theorem TableGrow.then {V W : Type} {p : Run V} {f : V → Run W} {a n : Nat}
    (hp : TableGrow tab p a) (hn : a ≤ n) (hf : ∀ v, TableGrow tab (f v) (n-a)) :
    TableGrow tab (p >>= f) n := by
  intro s z hz
  rw [StateT.run_bind] at hz
  obtain ⟨v, hv, hz⟩ := mem_support_bind_peel _ _ hz
  have ha := hp s v hv
  have hb := hf v.1 v.2 z hz
  omega

end DualCurveSecurity.Strong
