module

public import DualCurveSecurity.SecondCorollariesCertified
public import DualCurveSecurity.OrderPrimality
public import DualCurveSecurity.Companion.Second.Corollaries
public import DualCurveSecurity.Companion.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
open scoped DualCurveSecurity.OrderPrimality


open DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal
open scoped DualCurveSecurity.OrderPrimality


/-- B₂ for a positive combiner-query budget with the real scalar orders. -/
theorem theorem_B₂_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (P.companionExperiment .second adv) - error₂ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true] :=
  theorem_B₂_queries P adv qa₂ qaC qs hpos ha₂ haC hs

/-- B₂ for zero combiner queries with the real scalar orders. -/
theorem theorem_B₂_zero_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (P.companionExperiment .second adv) ≤ error₂ qa₂ 0 qs :=
  theorem_B₂_zero_queries P adv qa₂ qs ha₂ haC hs

/-- B₂ and its solver draw bound with the real scalar orders. -/
theorem theorem_B₂_with_budget_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (P.companionExperiment .second adv) - error₂ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) :=
  theorem_B₂_with_budget P adv qa₂ qaC qs N hpos ha₂ haC hs hN


end DualCurveSecurity.Companion.Second
