module

public import DualCurveSecurity.First.RunBudget
public import DualCurveSecurity.First.Trace
public import DualCurveSecurity.First.VerificationWitness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem sign_budget (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) :
    RunBudget (sign P x₂ y m) 7 := by
  unfold sign
  split
  · exact RunBudget.pure _ _
  · apply RunBudget.then challenge_budget (by omega)
    intro e
    apply RunBudget.then field_budget (by omega)
    intro s₁
    dsimp only
    split
    · exact RunBudget.then (RunBudget.modify _) (by omega) (fun _ => RunBudget.pure _ _)
    · apply RunBudget.then (nonzero_budget _ _) (by omega)
      intro k₂
      apply RunBudget.then RunBudget.get (by omega)
      intro before
      apply RunBudget.then (second_budget _) (by omega)
      intro h₂
      apply RunBudget.then (first_budget _) (by omega)
      intro h₁
      split
      · exact RunBudget.then (RunBudget.modify _) (by omega) (fun _ => RunBudget.pure _ _)
      · apply RunBudget.then (program_budget _ _ _) (by omega)
        intro ok
        split <;> exact RunBudget.pure _ _

omit [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)] in
theorem base_budget (a : Bool) (q : Base.Domain) : RunBudget (baseImpl a q) 2 := by
  rcases q with q | (b | (b | b))
  · intro s
    change IsQueryBoundP ((fun u => (u, s)) <$>
      (liftM (FocusSpec.query (.inl q)) : OracleComp FocusSpec _)) (fun _ => True) 2
    simp
  · exact first_budget b
  · exact (second_budget b).mono (by omega)
  · exact combine_budget a b

omit [DecidableEq A₂] in
theorem handler_budget (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SigningBase.Domain) : RunBudget (handler P x₂ y q) 7 := by
  rcases q with q | m
  · exact (base_budget true q).mono (by omega)
  · exact sign_budget P x₂ y m

theorem verify_budget (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    RunBudget (simulateQ (baseImpl false) (P.verify pk m bs)) 5 := by
  cases bs with
  | none => simp only [Suite.verify, simulateQ_pure]; exact RunBudget.pure _ _
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp only [Suite.verify, hd, simulateQ_pure]; exact RunBudget.pure _ _
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig
      · simp only [Suite.verify, hd, ite_eq_left hv, Suite.oracleTranscript,
          simulateQ_bind, simulateQ_pure, simulate_querySecond,
          simulate_queryFirst, simulate_queryCombine, bind_assoc]
        apply RunBudget.then (first_budget _) (by omega)
        intro h₂
        apply RunBudget.then (second_budget _) (by omega)
        intro h₁
        exact RunBudget.then (combine_budget false _) (by omega) (fun _ => RunBudget.pure _ _)
      · simp only [Suite.verify, hd, ite_eq_right hv, simulateQ_pure]
        exact RunBudget.pure _ _

/-- A total adversary-query budget includes its private randomness queries.
The bound includes the independent companion key and final verifier, and is
valid on every structural response path. -/
theorem mainRun_budget (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    RunBudget (mainRun P adv y) (7 * N + 6) := by
  unfold mainRun
  apply RunBudget.then (nonzero_budget _ _) (by omega)
  intro x₂
  have ha : RunBudget (simulateQ (handler P x₂ y)
      (adv.main (y, x₂.val • P.second.generator) x₂.val)) (7 * N) := by
    intro s
    simpa only [Nat.mul_comm] using IsQueryBoundP.simulateQ_run_of_step_le
      (hN _ _) (fun q _ t => handler_budget P x₂ y q t)
      (fun _ h => False.elim (h trivial)) s
  apply RunBudget.then ha (by omega)
  rintro ⟨m, bs⟩
  apply RunBudget.then (verify_budget P _ m bs) (by omega)
  intro verified
  exact RunBudget.then RunBudget.get (by omega) (fun _ => RunBudget.pure _ _)

theorem main_budget (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (main P adv y) (fun _ => True) (7 * N + 6) := by
  rw [main_eq_run, isQueryBoundP_map_iff]
  exact mainRun_budget P adv y N hN {}

/-- Counts both branches of actual replay, including the failure branches. -/
theorem fork_budget (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (fork P adv qb y) (fun _ => True) (2 * (7 * N + 6)) := by
  simpa only [two_mul] using fork_query_bound P adv qb y (fun _ => True)
    (7 * N + 6) (main_budget P adv y N hN)

omit [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)] in
theorem finite_draw_budget (n : Nat) [NeZero n] :
    IsQueryBoundP ($ᵗ (Fin n)) (fun _ => True) 1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change IsQueryBoundP (liftM (unifSpec.query n)) (fun _ => True) 1
    simp

omit [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)] in
theorem primitive_budget (q : FocusSpec.Domain) :
    IsQueryBoundP (primitiveImpl q) (fun _ => True) 1 := by
  rcases q with n | (spy | _u)
  · change IsQueryBoundP (liftM (unifSpec.query n)) (fun _ => True) 1
    simp
  · exact isQueryBoundP_pure _ _ _
  · change IsQueryBoundP (challengeEquiv.symm <$> ($ᵗ (Fin (256^32)))) (fun _ => True) 1
    simpa only [isQueryBoundP_map_iff] using finite_draw_budget (256^32)

/-- The executable solver's bounded integer draws obey the same conservative
budget; deterministic spy answers introduce no integer draw. -/
theorem solver_budget (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (solver P adv qb y) (fun _ => True) (2 * (7 * N + 6)) := by
  rw [solver, isQueryBoundP_map_iff]
  exact (fork_budget P adv y qb N hN).simulateQ_of_step
    (fun q _ => primitive_budget q) (fun _ h => (h trivial).elim)

end DualCurveSecurity.FirstReduction
