/- The umbrella must export every certified family without local primality hypotheses.
These budget signatures pin the game, solver interface, fork penalty and resource predicates. -/
import DualCurveSecurity

open DCS DualCurveSecurity OracleComp OracleSpec ENNReal
open DualCurveSecurity.Flat
open DualCurveSecurity.Broken (ordinary serviceQuery)
open scoped DualCurveSecurity.OrderPrimality

-- Pin the simulation loss independently of the shorthand used by the theorems.
example (qa qs : Nat) : Flat.Reduction.error₁ qa qs =
    (qs : ℝ≥0∞) * ((RealEnvelope.n₁ : ℝ≥0∞)⁻¹ +
      ((qa + qs + 1 : Nat) : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞)) +
      (2^256 : ℝ≥0∞)⁻¹ := rfl

example (qa qs : Nat) : Flat.Reduction.error₂ qa qs =
    (qs : ℝ≥0∞) * ((RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
      ((qa + qs + 1 : Nat) : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞)) +
      (2^256 : ℝ≥0∞)⁻¹ := rfl

section
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable (P : Flat.Parameters A₁ A₂)

example (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.strongLeakedExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (Flat.Reduction.Second.leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Reduction.Second.leakedSolver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) :=
  Flat.Strong.Second.theorem_suf_L₂_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.strongCompanionExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (Flat.Reduction.Second.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Reduction.Second.solver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) :=
  Flat.Strong.Second.theorem_suf_K₂_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Flat.advantage (Flat.brokenExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Flat.relativeDLExperiment P .second (Flat.Broken.Second.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Broken.Second.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(4*N+3)) ∧
        IsQueryBoundP (Flat.Broken.Second.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Flat.Broken.Second.theorem_C₂_with_budget_certified P adv qa qs N qO hp ha hs hn ho

example (adv : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Flat.advantage (Flat.strongBrokenExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Flat.relativeDLExperiment P .second (Flat.Broken.Second.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Broken.Second.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(4*N+3)) ∧
        IsQueryBoundP (Flat.Broken.Second.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Flat.Broken.Second.theorem_suf_B₂_with_budget_certified P adv qa qs N qO hp ha hs hn ho

example (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.strongLeakedExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (Flat.Reduction.First.leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Reduction.First.leakedSolver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) :=
  Flat.Strong.First.theorem_suf_L₁_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.strongCompanionExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (Flat.Reduction.First.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Reduction.First.solver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) :=
  Flat.Strong.First.theorem_suf_K₁_with_budget_certified P adv qa qs N hp ha hs hn

example (adv : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Flat.advantage (Flat.brokenExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← Flat.relativeDLExperiment P .first (Flat.Broken.First.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Broken.First.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(4*N+3)) ∧
        IsQueryBoundP (Flat.Broken.First.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Flat.Broken.First.theorem_C₁_with_budget_certified P adv qa qs N qO hp ha hs hn ho

example (adv : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N qO : Nat) (hp : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Flat.signQuery) qs)
    (hn : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (ho : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Flat.advantage (Flat.strongBrokenExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    (a * (a / (qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← Flat.relativeDLExperiment P .first (Flat.Broken.First.solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (Flat.Broken.First.solver P adv (qa-1) y) (ordinary fun _ => True) (2*(4*N+3)) ∧
        IsQueryBoundP (Flat.Broken.First.solver P adv (qa-1) y) serviceQuery (2*qO) :=
  Flat.Broken.First.theorem_suf_B₁_with_budget_certified P adv qa qs N qO hp ha hs hn ho

end
