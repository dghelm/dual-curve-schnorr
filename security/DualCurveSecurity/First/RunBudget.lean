module

public import DualCurveSecurity.First.Reduction
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstManaged
open OracleComp OracleSpec

/-- A structural primitive-query budget, uniformly over the incoming state. -/
def RunBudget {V : Type} (p : Run V) (n : Nat) : Prop :=
  ∀ s, IsQueryBoundP (p.run s) (fun _ => True) n

theorem RunBudget.pure {V : Type} (v : V) (n : Nat) : RunBudget (pure v) n := by
  intro s
  simp

theorem RunBudget.get : RunBudget get 0 := by intro s; simp

theorem RunBudget.modify (f : State → State) : RunBudget (modify f) 0 := by
  intro s
  simp

theorem RunBudget.mono {V : Type} {p : Run V} {n k : Nat}
    (h : RunBudget p n) (hk : n ≤ k) : RunBudget p k :=
  fun s => (h s).mono hk

theorem RunBudget.bind {V W : Type} {p : Run V} {f : V → Run W} {n m k : Nat}
    (hp : RunBudget p n) (hf : ∀ v, RunBudget (f v) m) (hk : n + m ≤ k) :
    RunBudget (p >>= f) k := by
  intro s
  simp only [StateT.run_bind]
  exact (isQueryBoundP_bind (hp s) (fun z _ => hf z.1 z.2)).mono hk

theorem RunBudget.then {V W : Type} {p : Run V} {f : V → Run W} {n k : Nat}
    (hp : RunBudget p n) (hn : n ≤ k) (hf : ∀ v, RunBudget (f v) (k - n)) :
    RunBudget (p >>= f) k := hp.bind hf (by omega)

theorem lifted_fin_budget (n : Nat) [NeZero n] :
    IsQueryBoundP (liftM ($ᵗ (Fin n)) : OracleComp FocusSpec _) (fun _ => True) 1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    change IsQueryBoundP (liftM (FocusSpec.query (.inl k))) (fun _ => True) 1
    simp

theorem RunBudget.privateDraw {V : Type} (p : ProbComp V) (n : Nat)
    (hp : IsQueryBoundP (liftM p : OracleComp FocusSpec V) (fun _ => True) n) :
    RunBudget (privateSample p) n := by
  intro s
  simpa [privateSample] using hp

theorem challenge_budget : RunBudget (privateSample ($ᵗ DCS.Challenge)) 1 := by
  apply RunBudget.privateDraw
  change IsQueryBoundP (challengeEquiv.symm <$>
    (liftM ($ᵗ (Fin (256^32))) : OracleComp FocusSpec _)) (fun _ => True) 1
  simpa only [isQueryBoundP_map_iff] using lifted_fin_budget (256^32)

theorem nonzero_budget (n : Nat) [NeZero n] (hn : 1 < n) :
    RunBudget (privateSample (Sampling.directNonzero n hn)) 1 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  apply RunBudget.privateDraw
  unfold Sampling.directNonzero
  rw [liftM_map]
  simpa only [isQueryBoundP_map_iff] using lifted_fin_budget (n-1)

theorem field_budget [Fact (Nat.Prime DCS.RealEnvelope.n₁)] :
    RunBudget (privateSample ($ᵗ F₁)) 1 := by
  apply RunBudget.privateDraw
  change IsQueryBoundP (FinEnum.equiv.symm <$>
    (liftM ($ᵗ (Fin (FinEnum.card F₁))) : OracleComp FocusSpec _)) (fun _ => True) 1
  simpa only [isQueryBoundP_map_iff] using lifted_fin_budget (FinEnum.card F₁)

theorem observe_budget (e : Spy) : RunBudget (observe e) 1 := by
  intro s
  change IsQueryBoundP ((fun _ => ((), s)) <$>
    (liftM (FocusSpec.query (.inr (.inl e))) : OracleComp FocusSpec _)) (fun _ => True) 1
  simp

theorem focus_budget : RunBudget
    (liftM (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) :
      OracleComp FocusSpec DCS.Challenge)) 1 := by
  intro s
  change IsQueryBoundP ((fun e => (e, s)) <$>
    (liftM (FocusSpec.query (.inr (.inr ()))) : OracleComp FocusSpec _)) (fun _ => True) 1
  simp

theorem second_budget (b : DCS.Bytes) : RunBudget (answerSecond b) 1 := by
  unfold answerSecond
  apply RunBudget.then RunBudget.get (by omega)
  intro s
  split
  · exact RunBudget.pure _ _
  · apply RunBudget.then challenge_budget (by omega)
    intro h
    exact RunBudget.then (RunBudget.modify _) (by omega) (fun _ => RunBudget.pure _ _)

theorem first_budget (b : DCS.Bytes) : RunBudget (answerFirst b) 2 := by
  unfold answerFirst
  apply RunBudget.then RunBudget.get (by omega)
  intro s
  split
  · apply RunBudget.then (RunBudget.modify _) (by omega)
    intro _
    exact RunBudget.then (observe_budget _) (by omega) (fun _ => RunBudget.pure _ _)
  · apply RunBudget.then challenge_budget (by omega)
    intro h
    apply RunBudget.then (RunBudget.modify _) (by omega)
    intro _
    exact RunBudget.then (observe_budget _) (by omega) (fun _ => RunBudget.pure _ _)

theorem combine_budget (adv : Bool) (b : DCS.Bytes) : RunBudget (answerCombine adv b) 2 := by
  unfold answerCombine
  apply RunBudget.then RunBudget.get (by omega)
  intro s
  split
  · apply RunBudget.then (RunBudget.modify _) (by omega)
    intro _
    exact RunBudget.then (observe_budget _) (by omega) (fun _ => RunBudget.pure _ _)
  · split
    · apply RunBudget.then (RunBudget.modify _) (by omega)
      intro _
      apply RunBudget.then (observe_budget _) (by omega)
      intro _
      apply RunBudget.then focus_budget (by omega)
      intro h
      exact RunBudget.then (RunBudget.modify _) (by omega) (fun _ => RunBudget.pure _ _)
    · apply RunBudget.then (RunBudget.modify _) (by omega)
      intro _
      apply RunBudget.then (observe_budget _) (by omega)
      intro _
      apply RunBudget.then challenge_budget (by omega)
      intro h
      exact RunBudget.then (RunBudget.modify _) (by omega) (fun _ => RunBudget.pure _ _)

theorem program_budget (b : DCS.Bytes) (h : DCS.Challenge) (m : Message) :
    RunBudget (program b h m) 1 := by
  unfold program
  apply RunBudget.then RunBudget.get (by omega)
  intro s
  split
  · exact RunBudget.then (RunBudget.modify _) (by omega) (fun _ => RunBudget.pure _ _)
  · apply RunBudget.then (RunBudget.modify _) (by omega)
    intro _
    exact RunBudget.then (observe_budget _) (by omega) (fun _ => RunBudget.pure _ _)

end DualCurveSecurity.FirstManaged
