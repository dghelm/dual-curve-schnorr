module

public import DualCurveSecurity.Strong.First.Certified

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal
open DualCurveSecurity.FirstReduction
section
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The honest companion restriction uses the same explicit K solver. -/
noncomputable def leakedSolver (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) : A₁ → ProbComp F₁ :=
  solver P (honestCompanionAdversary .first adv) qb

/-- SUF-L₁ is the honest-companion restriction of SUF-K₁. -/
theorem theorem_suf_L₁ (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa₁ qa₂ qaC qs qb : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) SecondReduction.secondQuery qa₂)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    let a := Suite.advantage (Strong.leakedExperiment P .first adv) - errorStrong₁ qa₁ qa₂ qaC qs
    a * (a / (qb + 1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv qb)}[b = true] := by
  have h := theorem_suf_K₁ P (honestCompanionAdversary .first adv) qa₁ qa₂ qaC qs qb
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x) hslots
  simpa only [leaked_eq_companion, leakedSolver] using h

/-- SUF-L₁ is the honest-companion restriction of SUF-K₁. -/
theorem theorem_suf_L₁_queries (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa₁ qa₂ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) SecondReduction.secondQuery qa₂)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (Strong.leakedExperiment P .first adv) - errorStrong₁ qa₁ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv (qaC - 1))}[b = true] := by
  have h := theorem_suf_K₁_queries P (honestCompanionAdversary .first adv) qa₁ qa₂ qaC qs hpos
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

/-- SUF-L₁ is the honest-companion restriction of SUF-K₁. -/
theorem theorem_suf_L₁_zero_queries (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa₁ qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) SecondReduction.secondQuery qa₂)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (Strong.leakedExperiment P .first adv) ≤ errorStrong₁ qa₁ qa₂ 0 qs := by
  have h := theorem_suf_K₁_zero_queries P (honestCompanionAdversary .first adv) qa₁ qa₂ qs
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

/-- SUF-L₁ is the honest-companion restriction of SUF-K₁. -/
theorem theorem_suf_L₁_with_budget (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa₁ qa₂ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) SecondReduction.secondQuery qa₂)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (Strong.leakedExperiment P .first adv) - errorStrong₁ qa₁ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (leakedSolver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) := by
  have h := theorem_suf_K₁_with_budget P (honestCompanionAdversary .first adv) qa₁ qa₂ qaC qs N hpos
    (fun pk x => by simpa [honestCompanionAdversary] using ha₂ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using ha₁ pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using haC pk x)    (fun pk x => by simpa [honestCompanionAdversary] using hs pk x)
    (fun pk x => by simpa [honestCompanionAdversary] using hN pk x)
  simpa only [leaked_eq_companion, leakedSolver] using h

end

open OrderPrimality

theorem theorem_suf_L₁_certified :
    type_of% (@theorem_suf_L₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁ factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_queries_certified :
    type_of% (@theorem_suf_L₁_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_zero_queries_certified :
    type_of% (@theorem_suf_L₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_with_budget_certified :
    type_of% (@theorem_suf_L₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Strong.First
