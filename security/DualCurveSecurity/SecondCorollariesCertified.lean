module

public import DualCurveSecurity.OrderPrimality
public import DualCurveSecurity.SecondCorollaries

/-! # Theorem A₂ with certified scalar orders

These are the Stage 7.2 bounds for the same suite, adversary and solver. The scoped
instances supply the two scalar-order proofs throughout the statements and proofs.
-/

public section

namespace DualCurveSecurity.SecondReduction

open DCS OracleComp OracleSpec Managed ENNReal
open scoped DualCurveSecurity.OrderPrimality

variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- A₂ for a positive combiner-query budget with the real scalar orders. -/
theorem theorem_A₂_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (P.leakedExperiment .second adv) - error₂ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true] :=
  theorem_A₂_queries P adv qa₂ qaC qs hpos ha₂ haC hs

/-- A₂ for zero combiner queries with the real scalar orders. -/
theorem theorem_A₂_zero_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (P.leakedExperiment .second adv) ≤ error₂ qa₂ 0 qs :=
  theorem_A₂_zero_queries P adv qa₂ qs ha₂ haC hs

/-- A₂ and its solver draw bound with the real scalar orders. -/
theorem theorem_A₂_with_budget_certified (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (P.leakedExperiment .second adv) - error₂ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) :=
  theorem_A₂_with_budget P adv qa₂ qaC qs N hpos ha₂ haC hs hN

end DualCurveSecurity.SecondReduction
