module

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Companion.First.Corollaries
public import DualCurveSecurity.Companion.First.Reduction
public import DualCurveSecurity.OrderPrimality

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]
open scoped DualCurveSecurity.OrderPrimality

theorem theorem_B₁_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (qa₁ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (P.companionExperiment .first adv) - error₁ qa₁ qaC qs
    a * (a / (qaC : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qaC - 1))}[b = true] :=
  theorem_B₁_queries P adv qa₁ qaC qs hpos ha₁ haC hs

/-- B₁ for zero combiner queries with the real scalar orders. -/

theorem theorem_B₁_zero_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (qa₁ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (P.companionExperiment .first adv) ≤ error₁ qa₁ 0 qs :=
  theorem_B₁_zero_queries P adv qa₁ qs ha₁ haC hs

/-- B₁ and its solver draw bound with the real scalar orders. -/

theorem theorem_B₁_with_budget_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (qa₁ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (P.companionExperiment .first adv) - error₁ qa₁ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) :=
  theorem_B₁_with_budget P adv qa₁ qaC qs N hpos ha₁ haC hs hN


end DualCurveSecurity.Companion.First
