module

public import DualCurveSecurity.Companion.Second.Certified

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.RunBudget
public import DualCurveSecurity.Strong.Second.Trace
public import DualCurveSecurity.VerificationWitness
public import DualCurveSecurity.Strong.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed


theorem mainRun_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    RunBudget (mainRun P adv y) (7 * N + 6) := by
  unfold mainRun
  apply RunBudget.then (nonzero_budget _ _) (by omega)
  intro x₁
  have ha : RunBudget (simulateQ (handler P x₁ y)
      (adv.main (x₁.val • P.first.generator, y) x₁.val)) (7 * N) := by
    intro s
    simpa only [Nat.mul_comm] using IsQueryBoundP.simulateQ_run_of_step_le
      (hN _ _) (fun q _ t => handler_budget P x₁ y q t)
      (fun _ h => False.elim (h trivial)) s
  apply RunBudget.then ha (by omega)
  rintro ⟨other, m, bs⟩
  apply RunBudget.then (verify_budget P _ m bs) (by omega)
  intro verified
  exact RunBudget.then RunBudget.get (by omega) (fun _ => RunBudget.pure _ _)

theorem main_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (main P adv y) (fun _ => True) (7 * N + 6) := by
  rw [main_eq_run, isQueryBoundP_map_iff]
  exact mainRun_budget P adv y N hN {}

/-- Counts both branches of actual replay, including the failure branches. -/
theorem fork_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (fork P adv qb y) (fun _ => True) (2 * (7 * N + 6)) := by
  simpa only [two_mul] using fork_query_bound P adv qb y (fun _ => True)
    (7 * N + 6) (main_budget P adv y N hN)

theorem solver_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (solver P adv qb y) (fun _ => True) (2 * (7 * N + 6)) := by
  rw [solver, isQueryBoundP_map_iff]
  exact (fork_budget P adv y qb N hN).simulateQ_of_step
    (fun q _ => primitive_budget q) (fun _ h => (h trivial).elim)


end DualCurveSecurity.Strong.Second
