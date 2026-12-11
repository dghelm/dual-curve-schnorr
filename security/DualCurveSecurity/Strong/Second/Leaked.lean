module

public import DualCurveSecurity.Strong.Second.Certified

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed ENNReal
open DualCurveSecurity.SecondReduction
section
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The honest companion restriction uses the same explicit K solver. -/
noncomputable def leakedSolver (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) : A₂ → ProbComp F₂ :=
  solver P (honestCompanionAdversary .second adv) qb

/-- SUF-L₂ is the honest-companion restriction of SUF-K₂. -/
theorem theorem_suf_L₂ (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    let a := Suite.advantage (Strong.leakedExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    a * (a / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv qb)}[b = true] := by
  have h := theorem_suf_K₂ P (honestCompanionAdversary .second adv) qa₁ qa₂ qaC qs qb
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x) hslots
  simpa only [leaked_eq_companion, leakedSolver] using h

/-- SUF-L₂ is the honest-companion restriction of SUF-K₂. -/
theorem theorem_suf_L₂_queries (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (Strong.leakedExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv (qaC - 1))}[b = true] := by
  have h := theorem_suf_K₂_queries P (honestCompanionAdversary .second adv) qa₁ qa₂ qaC qs hpos
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

/-- SUF-L₂ is the honest-companion restriction of SUF-K₂. -/
theorem theorem_suf_L₂_zero_queries (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (Strong.leakedExperiment P .second adv) ≤ errorStrong₂ qa₁ qa₂ 0 qs := by
  have h := theorem_suf_K₂_zero_queries P (honestCompanionAdversary .second adv) qa₁ qa₂ qs
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

/-- SUF-L₂ is the honest-companion restriction of SUF-K₂. -/
theorem theorem_suf_L₂_with_budget (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (Strong.leakedExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (leakedSolver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) := by
  have h := theorem_suf_K₂_with_budget P (honestCompanionAdversary .second adv) qa₁ qa₂ qaC qs N hpos
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using hN pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

end

open OrderPrimality

theorem theorem_suf_L₂_certified :
    type_of% (@theorem_suf_L₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂ factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_queries_certified :
    type_of% (@theorem_suf_L₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_zero_queries_certified :
    type_of% (@theorem_suf_L₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_with_budget_certified :
    type_of% (@theorem_suf_L₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Strong.Second
