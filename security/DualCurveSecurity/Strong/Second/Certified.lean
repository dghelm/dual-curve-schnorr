module

public import DualCurveSecurity.SecondCorollariesCertified
public import DualCurveSecurity.OrderPrimality
public import DualCurveSecurity.Strong.Second.Corollaries
public import DualCurveSecurity.Strong.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
open scoped DualCurveSecurity.OrderPrimality


open DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal
open scoped DualCurveSecurity.OrderPrimality


/-- SUF-K₂ for a positive combiner-query budget with the real scalar orders. -/
theorem theorem_suf_K₂_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (Strong.companionExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true] :=
  theorem_suf_K₂_queries P adv qa₁ qa₂ qaC qs hpos ha₁ ha₂ haC hs

/-- SUF-K₂ for zero combiner queries with the real scalar orders. -/
theorem theorem_suf_K₂_zero_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (Strong.companionExperiment P .second adv) ≤ errorStrong₂ qa₁ qa₂ 0 qs :=
  theorem_suf_K₂_zero_queries P adv qa₁ qa₂ qs ha₁ ha₂ haC hs

/-- SUF-K₂ and its solver draw bound with the real scalar orders. -/
theorem theorem_suf_K₂_with_budget_certified (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (Strong.companionExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) :=
  theorem_suf_K₂_with_budget P adv qa₁ qa₂ qaC qs N hpos ha₁ ha₂ haC hs hN


end DualCurveSecurity.Strong.Second
