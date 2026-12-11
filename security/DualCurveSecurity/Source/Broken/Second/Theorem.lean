module

public import DualCurveSecurity.Source.Broken.Second.Solver
public import DualCurveSecurity.Source.Strong.Second.Theorem

/-! EUF and SUF in the VSRC broken-companion game. Both statements reduce to
DL of the surviving group relative to the companion-DL oracle (O-7). -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Broken.Second
open DCS OracleSpec OracleComp ENNReal Reduction
open DualCurveSecurity.Broken (ordinary serviceQuery resolve_bound)
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

variable (P : Parameters A₁ A₂) (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)

theorem theorem_C₂ (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs) (hslots : qa ≤ qb+1) :
    let a := Source.advantage (Source.brokenExperiment P .second adv) - error₂ qa qs
    a * (a / (qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (solver P adv qb)}[b = true] := by
  rw [broken_eq_companion, relative_eq]
  exact Reduction.Second.theorem_B₂ P _ qa qs qb
    (fun pk x => resolve_bound _ _ (ha pk x)) (fun pk x => resolve_bound _ _ (hs pk x)) hslots

theorem theorem_C₂_queries (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs) :
    let a := Source.advantage (Source.brokenExperiment P .second adv) - error₂ qa qs
    a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (solver P adv (qa-1))}[b = true] := by
  rw [broken_eq_companion, relative_eq]
  exact Reduction.Second.theorem_B₂_queries P _ qa qs hpos
    (fun pk x => resolve_bound _ _ (ha pk x)) (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_C₂_zero_queries (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs) :
    Source.advantage (Source.brokenExperiment P .second adv) ≤ error₂ 0 qs := by
  rw [broken_eq_companion]
  exact Reduction.Second.theorem_B₂_zero_queries P _ qs
    (fun pk x => resolve_bound _ _ (ha pk x)) (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_C₂_with_budget (qa qs N qO : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Source.advantage (Source.brokenExperiment P .second adv) - error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (solver P adv (qa-1) y) (ordinary fun _ => True) (2*(8*N+7)) ∧
        IsQueryBoundP (solver P adv (qa-1) y) serviceQuery (2*qO) :=
  ⟨theorem_C₂_queries P adv qa qs hpos ha hs, fun y =>
    ⟨draw_budget P adv (qa-1) N hN y, service_budget P adv (qa-1) qO hO y⟩⟩

theorem theorem_suf_B₂ (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs) (hslots : qa ≤ qb+1) :
    let a := Source.advantage (Source.strongBrokenExperiment P .second adv) - error₂ qa qs
    a * (a / (qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (solver P adv qb)}[b = true] := by
  rw [strongBroken_eq_companion, relative_eq]
  exact Strong.Second.theorem_suf_K₂ P _ qa qs qb
    (fun pk x => resolve_bound _ _ (ha pk x)) (fun pk x => resolve_bound _ _ (hs pk x)) hslots

theorem theorem_suf_B₂_queries (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs) :
    let a := Source.advantage (Source.strongBrokenExperiment P .second adv) - error₂ qa qs
    a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (solver P adv (qa-1))}[b = true] := by
  rw [strongBroken_eq_companion, relative_eq]
  exact Strong.Second.theorem_suf_K₂_queries P _ qa qs hpos
    (fun pk x => resolve_bound _ _ (ha pk x)) (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_suf_B₂_zero_queries (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs) :
    Source.advantage (Source.strongBrokenExperiment P .second adv) ≤ error₂ 0 qs := by
  rw [strongBroken_eq_companion]
  exact Strong.Second.theorem_suf_K₂_zero_queries P _ qs
    (fun pk x => resolve_bound _ _ (ha pk x)) (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_suf_B₂_with_budget (qa qs N qO : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary Source.signQuery) qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Source.advantage (Source.strongBrokenExperiment P .second adv) - error₂ qa qs
    (a * (a / (qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Source.relativeDLExperiment P .second (solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (solver P adv (qa-1) y) (ordinary fun _ => True) (2*(8*N+7)) ∧
        IsQueryBoundP (solver P adv (qa-1) y) serviceQuery (2*qO) :=
  ⟨theorem_suf_B₂_queries P adv qa qs hpos ha hs, fun y =>
    ⟨draw_budget P adv (qa-1) N hN y, service_budget P adv (qa-1) qO hO y⟩⟩

end DualCurveSecurity.Source.Broken.Second
