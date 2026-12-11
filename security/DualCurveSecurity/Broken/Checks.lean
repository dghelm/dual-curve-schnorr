/- Legacy import mode loads the private bodies traversed by the central audit. -/
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import DualCurveSecurity.Broken.All

open Lean Elab Command

/- Root every declaration from the forwarding and reduction modules, including private helpers. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := env.checked.get.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    guard ((`DualCurveSecurity.Broken).isPrefixOf env.header.moduleNames[idx.toNat]!)
    return n
  if roots.isEmpty then throwError "No broken-group declarations found"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut used : Array Name := #[]
  for root in roots do
    for ax in ← Lean.collectAxioms root do
      unless allowed.contains ax do throwError "Disallowed axiom {ax} reachable from {root}"
      unless used.contains ax do used := used.push ax
  logInfo m!"Broken-group audit: {roots.length} roots; axioms {used}."

section CheckSecond
set_option linter.concreteInstances false
open DCS DualCurveSecurity OracleComp ENNReal
open DualCurveSecurity.Broken DualCurveSecurity.SecondReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)

example (qa₂ qaC qs N qO : Nat) (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Suite.advantage (P.brokenExperiment .second adv) - error₂ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (Broken.Second.solver P adv (qaC - 1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Broken.Second.solver P adv (qaC - 1) y) (ordinary fun _ => True) (2 * (7 * N + 6)) ∧
        IsQueryBoundP (Broken.Second.solver P adv (qaC - 1) y) serviceQuery (2 * qO) :=
  Broken.Second.theorem_C₂_with_budget P adv _ _ _ _ _ hpos ha₂ haC hs hN hO

end CheckSecond

section CheckFirst
set_option linter.concreteInstances false
open DCS DualCurveSecurity OracleComp ENNReal
open DualCurveSecurity.Broken DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)

example (qa₁ qaC qs N qO : Nat) (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary firstQuery) qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Suite.advantage (P.brokenExperiment .first adv) - error₁ qa₁ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - 2 / (2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.relativeDLExperiment .first (Broken.First.solver P adv (qaC - 1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Broken.First.solver P adv (qaC - 1) y) (ordinary fun _ => True) (2 * (7 * N + 6)) ∧
        IsQueryBoundP (Broken.First.solver P adv (qaC - 1) y) serviceQuery (2 * qO) :=
  Broken.First.theorem_C₁_with_budget P adv _ _ _ _ _ hpos ha₁ haC hs hN hO

end CheckFirst

section BrokenGroups
open DualCurveSecurity.OrderPrimality

example : type_of% (@DualCurveSecurity.Broken.Second.theorem_C₂_queries factPrimeN₁ factPrimeN₂) :=
  @DualCurveSecurity.Broken.Second.theorem_C₂_queries_certified

example : type_of% (@DualCurveSecurity.Broken.Second.theorem_C₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @DualCurveSecurity.Broken.Second.theorem_C₂_zero_queries_certified

example : type_of% (@DualCurveSecurity.Broken.Second.theorem_C₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @DualCurveSecurity.Broken.Second.theorem_C₂_with_budget_certified

example : type_of% (@DualCurveSecurity.Broken.First.theorem_C₁_queries factPrimeN₁ factPrimeN₂) :=
  @DualCurveSecurity.Broken.First.theorem_C₁_queries_certified

example : type_of% (@DualCurveSecurity.Broken.First.theorem_C₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @DualCurveSecurity.Broken.First.theorem_C₁_zero_queries_certified

example : type_of% (@DualCurveSecurity.Broken.First.theorem_C₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @DualCurveSecurity.Broken.First.theorem_C₁_with_budget_certified

end BrokenGroups

#print axioms DualCurveSecurity.Broken.resolve_forkOutputs
#print axioms DualCurveSecurity.Broken.Second.resolve_solver
#print axioms DualCurveSecurity.Broken.Second.broken_le_selection
#print axioms DualCurveSecurity.Broken.Second.solver_bound
#print axioms DualCurveSecurity.Broken.Second.theorem_C₂
#print axioms DualCurveSecurity.Broken.Second.theorem_C₂_queries_certified
#print axioms DualCurveSecurity.Broken.Second.theorem_C₂_zero_queries_certified
#print axioms DualCurveSecurity.Broken.Second.theorem_C₂_with_budget_certified
#print axioms DualCurveSecurity.Broken.First.resolve_solver
#print axioms DualCurveSecurity.Broken.First.broken_le_selection
#print axioms DualCurveSecurity.Broken.First.solver_bound
#print axioms DualCurveSecurity.Broken.First.theorem_C₁
#print axioms DualCurveSecurity.Broken.First.theorem_C₁_queries_certified
#print axioms DualCurveSecurity.Broken.First.theorem_C₁_zero_queries_certified
#print axioms DualCurveSecurity.Broken.First.theorem_C₁_with_budget_certified
