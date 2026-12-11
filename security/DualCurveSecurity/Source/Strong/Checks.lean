/- The umbrella must export every certified family without local primality hypotheses.
These budget signatures pin the game, solver interface, fork penalty and resource predicates. -/
import DualCurveSecurity

open DCS DualCurveSecurity OracleComp OracleSpec ENNReal
open DualCurveSecurity.Source
open DualCurveSecurity.Broken (ordinary serviceQuery)
open scoped DualCurveSecurity.OrderPrimality

section
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable (P : Source.Parameters A₁ A₂)

example (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Source.advantage (Source.strongLeakedExperiment P .second adv) - Source.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (Source.Reduction.Second.leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Reduction.Second.leakedSolver P adv (qa-1) y) (fun _ => True) (2*(8*N+7)) :=
  Source.Strong.Second.theorem_suf_L₂_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Source.advantage (Source.strongCompanionExperiment P .second adv) - Source.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (Source.Reduction.Second.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Reduction.Second.solver P adv (qa-1) y) (fun _ => True) (2*(8*N+7)) :=
  Source.Strong.Second.theorem_suf_K₂_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Source.advantage (Source.brokenExperiment P .second adv) - Source.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (Source.Broken.Second.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Broken.Second.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(8*N+7)) ∧
        IsQueryBoundP (Source.Broken.Second.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Source.Broken.Second.theorem_C₂_with_budget_certified P adv qa qs N qO hp ha hs hn ho

example (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Source.advantage (Source.strongBrokenExperiment P .second adv) - Source.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (Source.Broken.Second.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Broken.Second.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(8*N+7)) ∧
        IsQueryBoundP (Source.Broken.Second.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Source.Broken.Second.theorem_suf_B₂_with_budget_certified P adv qa qs N qO hp ha hs hn ho

example (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Source.advantage (Source.strongLeakedExperiment P .first adv) - Source.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (Source.Reduction.First.leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Reduction.First.leakedSolver P adv (qa-1) y) (fun _ => True) (2*(8*N+7)) :=
  Source.Strong.First.theorem_suf_L₁_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Source.advantage (Source.strongCompanionExperiment P .first adv) - Source.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (Source.Reduction.First.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Reduction.First.solver P adv (qa-1) y) (fun _ => True) (2*(8*N+7)) :=
  Source.Strong.First.theorem_suf_K₁_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Source.advantage (Source.brokenExperiment P .first adv) - Source.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← Source.relativeDLExperiment P .first (Source.Broken.First.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Broken.First.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(8*N+7)) ∧
        IsQueryBoundP (Source.Broken.First.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Source.Broken.First.theorem_C₁_with_budget_certified P adv qa qs N qO hp ha hs hn ho

example (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Source.advantage (Source.strongBrokenExperiment P .first adv) - Source.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← Source.relativeDLExperiment P .first (Source.Broken.First.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Source.Broken.First.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(8*N+7)) ∧
        IsQueryBoundP (Source.Broken.First.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Source.Broken.First.theorem_suf_B₁_with_budget_certified P adv qa qs N qO hp ha hs hn ho

end
