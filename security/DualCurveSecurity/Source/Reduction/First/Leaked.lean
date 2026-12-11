module

public import DualCurveSecurity.Source.Reduction.First.Corollaries
public import DualCurveSecurity.Source.Reduction.Leaked

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The L reduction is literally the K solver on the honest-companion output. -/
def leakedSolver (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) : A₁ → ProbComp F₁ :=
  solver P (Source.Strong.honestAdversary .first adv) qb

/-- VSRC A₁, with the same global shared-oracle error as K. -/
theorem theorem_A₁ (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    let a := Source.advantage (Source.leakedExperiment P .first adv) - error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv qb)}[b = true] := by
  have h := theorem_B₁ P (Source.Strong.honestAdversary .first adv) qa qs qb
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x) hslots
  simpa only [leaked_eq_companion, leakedSolver] using h


theorem theorem_A₁_queries (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    let a := Source.advantage (Source.leakedExperiment P .first adv) - error₁ qa qs
    a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv (qa-1))}[b = true] := by
  have h := theorem_B₁_queries P (Source.Strong.honestAdversary .first adv) qa qs hpos
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

theorem theorem_A₁_zero_queries (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    Source.advantage (Source.leakedExperiment P .first adv) ≤ error₁ 0 qs := by
  have h := theorem_B₁_zero_queries P (Source.Strong.honestAdversary .first adv) qs
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

theorem theorem_A₁_with_budget (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Source.advantage (Source.leakedExperiment P .first adv) - error₁ qa qs
    (a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (leakedSolver P adv (qa-1) y) (fun _ => True) (2*(8*N+7)) := by
  have h := theorem_B₁_with_budget P (Source.Strong.honestAdversary .first adv) qa qs N hpos
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hN pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

end DualCurveSecurity.Source.Reduction.First
