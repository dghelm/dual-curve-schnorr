module

public import DualCurveSecurity.Source.Reduction.Equations
public import DualCurveSecurity.DirectSampling
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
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

theorem field₂_budget [Fact (Nat.Prime DCS.RealEnvelope.n₂)] :
    RunBudget (privateSample ($ᵗ F₂)) 1 := by
  apply RunBudget.privateDraw
  change IsQueryBoundP (FinEnum.equiv.symm <$>
    (liftM ($ᵗ (Fin (FinEnum.card F₂))) : OracleComp FocusSpec _)) (fun _ => True) 1
  simpa only [isQueryBoundP_map_iff] using lifted_fin_budget (FinEnum.card F₂)

theorem field₁_budget [Fact (Nat.Prime DCS.RealEnvelope.n₁)] :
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

theorem spy_query_budget (e : Spy) : IsQueryBoundP (spyQuery e) (fun _ => True) 1 := by
  simp [spyQuery, HasQuery.query]

theorem hash_budget (side : Survivor) (adv : Bool) (b : DCS.Bytes) : RunBudget (answerHash side adv b) 2 := by
  intro s
  by_cases hb : b.length = 64
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [answerHash_64_hit side adv b s cell.1 cell.2 hb hc, isQueryBoundP_map_iff]
      exact (spy_query_budget _).mono (by omega)
    | none =>
      rw [answerHash_64_miss side adv b s hb hc]
      apply isQueryBoundP_bind (n := 1) (m := 1) (spy_query_budget _)
      intro u _
      cases adv
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_pure_comp, isQueryBoundP_map_iff]
        change IsQueryBoundP (challengeEquiv.symm <$> (liftM ($ᵗ (Fin (256^32))) : OracleComp FocusSpec _)) (fun _ => True) 1
        simpa only [isQueryBoundP_map_iff] using lifted_fin_budget (256^32)
      · simp [HasQuery.query]
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [answerHash_inner_hit side adv b s cell.1 cell.2 hb hc, isQueryBoundP_map_iff]
      exact (spy_query_budget _).mono (by omega)
    | none =>
      rw [answerHash_inner_miss side adv b s hb hc]
      apply isQueryBoundP_bind (n := 1) (m := 1)
      · change IsQueryBoundP (liftM ($ᵗ DCS.Challenge) : OracleComp FocusSpec _) (fun _ => True) 1
        change IsQueryBoundP (challengeEquiv.symm <$> (liftM ($ᵗ (Fin (256^32))) : OracleComp FocusSpec _)) (fun _ => True) 1
        simpa only [isQueryBoundP_map_iff] using lifted_fin_budget (256^32)
      · intro h _
        rw [isQueryBoundP_map_iff]
        exact spy_query_budget _

theorem returnReply_budget (m : Message) (bs : Envelope) : RunBudget (returnReply m bs) 0 := by
  intro s
  rw [returnReply_run]
  exact isQueryBoundP_pure _ _ _

theorem fail_budget (m : Message) : RunBudget (fail m) 0 := by
  intro s
  rw [fail_run]
  exact isQueryBoundP_pure _ _ _

theorem program_budget (side : Survivor) (w : StoredReply) : RunBudget (program side w) 1 := by
  intro s
  cases hc : s.cache.lookup w.input with
  | some cell => rw [program_hit side s w (by simp [hc])]; exact (fail_budget _).mono (by omega) s
  | none => rw [program_miss side s w hc, isQueryBoundP_map_iff]; exact spy_query_budget _

theorem base_budget (side : Survivor) (adv : Bool) (q : Source.Base.Domain) : RunBudget (baseImpl side adv q) 2 := by
  rcases q with n | b
  · intro s
    change IsQueryBoundP ((fun u => (u, s)) <$> (HasQuery.query (spec := FocusSpec) (.inl n))) (fun _ => True) 2
    simp [HasQuery.query]
  · exact hash_budget side adv b

theorem finite_draw_budget (n : Nat) [NeZero n] :
    IsQueryBoundP ($ᵗ (Fin n)) (fun _ => True) 1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change IsQueryBoundP (liftM (unifSpec.query n)) (fun _ => True) 1
    simp

theorem primitive_budget (q : FocusSpec.Domain) :
    IsQueryBoundP (primitiveImpl q) (fun _ => True) 1 := by
  rcases q with n | (spy | _u)
  · change IsQueryBoundP (liftM (unifSpec.query n)) (fun _ => True) 1
    simp
  · exact isQueryBoundP_pure _ _ _
  · change IsQueryBoundP (challengeEquiv.symm <$> ($ᵗ (Fin (256^32)))) (fun _ => True) 1
    simpa only [isQueryBoundP_map_iff] using finite_draw_budget (256^32)


end DualCurveSecurity.Source.Reduction
