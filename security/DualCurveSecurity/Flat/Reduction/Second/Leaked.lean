module

public import DualCurveSecurity.Flat.Reduction.Second.Corollaries
public import DualCurveSecurity.Flat.Reduction.Leaked

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The L reduction is literally the K solver on the honest-companion output. -/
def leakedSolver (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) : A₂ → ProbComp F₂ :=
  solver P (honestCompanionAdversary .second adv) qb

/-- VFLAT A₂, with the same flat simulation error as K. -/
theorem theorem_A₂ (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) (hslots : qa ≤ qb+1) :
    let a := Flat.advantage (Flat.leakedExperiment P .second adv) - error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv qb)}[b = true] := by
  have h := theorem_B₂ P (honestCompanionAdversary .second adv) qa qs qb
    (fun pk x => by simpa [honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x) hslots
  simpa only [leaked_eq_companion, leakedSolver] using h


theorem theorem_A₂_queries (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    let a := Flat.advantage (Flat.leakedExperiment P .second adv) - error₂ qa qs
    a*(a/(qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv (qa-1))}[b = true] := by
  have h := theorem_B₂_queries P (honestCompanionAdversary .second adv) qa qs hpos
    (fun pk x => by simpa [honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

theorem theorem_A₂_zero_queries (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    Flat.advantage (Flat.leakedExperiment P .second adv) ≤ error₂ 0 qs := by
  have h := theorem_B₂_zero_queries P (honestCompanionAdversary .second adv) qs
    (fun pk x => by simpa [honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

theorem theorem_A₂_with_budget (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.leakedExperiment P .second adv) - error₂ qa qs
    (a*(a/(qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (leakedSolver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) := by
  have h := theorem_B₂_with_budget P (honestCompanionAdversary .second adv) qa qs N hpos
    (fun pk x => by simpa [honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using hN pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

end DualCurveSecurity.Flat.Reduction.Second
