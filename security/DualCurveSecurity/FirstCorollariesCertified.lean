module

public import DualCurveSecurity.OrderPrimality
public import DualCurveSecurity.First.Corollaries

/-! # Theorem A₁ with certified scalar orders

These are the Stage 7.2 bounds for the same suite, adversary and solver. The scoped
instances supply the two scalar-order proofs throughout the statements and proofs.
-/

public section

namespace DualCurveSecurity.FirstReduction

open DCS OracleComp OracleSpec FirstManaged ENNReal
open scoped DualCurveSecurity.OrderPrimality

variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

/-- A₁ for a positive combiner-query budget with the real scalar orders. -/
theorem theorem_A₁_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (qa₁ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (P.leakedExperiment .first adv) - error₁ qa₁ qaC qs
    a * (a / (qaC : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qaC - 1))}[b = true] :=
  theorem_A₁_queries P adv qa₁ qaC qs hpos ha₁ haC hs

/-- A₁ for zero combiner queries with the real scalar orders. -/
theorem theorem_A₁_zero_queries_certified (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (qa₁ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (P.leakedExperiment .first adv) ≤ error₁ qa₁ 0 qs :=
  theorem_A₁_zero_queries P adv qa₁ qs ha₁ haC hs

/-- A₁ and its solver draw bound with the real scalar orders. -/
theorem theorem_A₁_with_budget_certified (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (qa₁ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (P.leakedExperiment .first adv) - error₁ qa₁ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) :=
  theorem_A₁_with_budget P adv qa₁ qaC qs N hpos ha₁ haC hs hN

end DualCurveSecurity.FirstReduction
