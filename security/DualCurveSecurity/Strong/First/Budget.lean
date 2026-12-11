module

public import DualCurveSecurity.Companion.First.Certified

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Strong.First.Trace
public import DualCurveSecurity.Strong.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem mainRun_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (N : Nat)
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
  rintro ⟨other, m, bs⟩
  apply RunBudget.then (verify_budget P _ m bs) (by omega)
  intro verified
  exact RunBudget.then RunBudget.get (by omega) (fun _ => RunBudget.pure _ _)


theorem main_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (main P adv y) (fun _ => True) (7 * N + 6) := by
  rw [main_eq_run, isQueryBoundP_map_iff]
  exact mainRun_budget P adv y N hN {}

/-- Counts both branches of actual replay, including the failure branches. -/

theorem fork_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (fork P adv qb y) (fun _ => True) (2 * (7 * N + 6)) := by
  simpa only [two_mul] using fork_query_bound P adv qb y (fun _ => True)
    (7 * N + 6) (main_budget P adv y N hN)


theorem solver_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (solver P adv qb y) (fun _ => True) (2 * (7 * N + 6)) := by
  rw [solver, isQueryBoundP_map_iff]
  exact (fork_budget P adv y qb N hN).simulateQ_of_step
    (fun q _ => primitive_budget q) (fun _ h => (h trivial).elim)


end DualCurveSecurity.Strong.First
