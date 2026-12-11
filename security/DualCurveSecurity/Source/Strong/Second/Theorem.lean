module

public import DualCurveSecurity.Source.Strong.Second.Selection
public import DualCurveSecurity.Source.Reduction.Second.Leaked

/-! Strong K and L use the K selector from the VSRC reduction. The K game permits a
changed companion, and the L game fixes the honest companion. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Strong.Second
open DCS OracleSpec OracleComp ENNReal Reduction Reduction.Second
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem theorem_suf_K₂ (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    let ε := Source.advantage (Source.strongCompanionExperiment P .second adv)
    let δ := error₂ qa qs
    let a := ε - δ
    a * (a / (qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := by
  dsimp only
  have h := Strong.Second.companion_le_selection P adv qa qs qb ha hs hslots
  have ha : Source.advantage (Source.strongCompanionExperiment P .second adv) - error₂ qa qs ≤
      sourceAcceptance P adv qb := tsub_le_iff_right.mpr h
  refine le_trans ?_ (solver_bound P adv qb)
  exact mul_le_mul' ha (tsub_le_tsub_right (ENNReal.div_le_div_right ha _) _)

theorem theorem_suf_K₂_zero_queries (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    Source.advantage (Source.strongCompanionExperiment P .second adv) ≤ error₂ 0 qs := by
  have h := Strong.Second.companion_le_selection P adv 0 qs 0 ha hs (by omega)
  simpa only [zero_source_acceptance P adv 0 ha, zero_add] using h

/-- qa slots cover all adversarial focused misses, conservatively counting
all adversarial hash requests. -/
theorem theorem_suf_K₂_queries (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    let a := Source.advantage (Source.strongCompanionExperiment P .second adv) - error₂ qa qs
    a*(a/(qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qa-1))}[b = true] := by
  have h := theorem_suf_K₂ P adv qa qs (qa-1) ha hs (by omega)
  have hq : qa-1+1 = qa := by omega
  simpa only [hq] using h

/-- Worst-case primitive draws across both executions of the fork. -/
theorem theorem_suf_K₂_with_budget (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Source.advantage (Source.strongCompanionExperiment P .second adv) - error₂ qa qs
    (a*(a/(qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (solver P adv (qa-1) y) (fun _ => True) (2*(8*N+7)) :=
  ⟨theorem_suf_K₂_queries P adv qa qs hpos ha hs, fun y => solver_budget P adv y (qa-1) N hN⟩

theorem theorem_suf_L₂ (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    let a := Source.advantage (Source.strongLeakedExperiment P .second adv) - error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv qb)}[b = true] := by
  have h := theorem_suf_K₂ P (Source.Strong.honestAdversary .second adv) qa qs qb
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x) hslots
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h


theorem theorem_suf_L₂_queries (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    let a := Source.advantage (Source.strongLeakedExperiment P .second adv) - error₂ qa qs
    a*(a/(qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv (qa-1))}[b = true] := by
  have h := theorem_suf_K₂_queries P (Source.Strong.honestAdversary .second adv) qa qs hpos
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x)
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h

theorem theorem_suf_L₂_zero_queries (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    Source.advantage (Source.strongLeakedExperiment P .second adv) ≤ error₂ 0 qs := by
  have h := theorem_suf_K₂_zero_queries P (Source.Strong.honestAdversary .second adv) qs
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x)
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h

theorem theorem_suf_L₂_with_budget (P : Parameters A₁ A₂)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs N : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Source.advantage (Source.strongLeakedExperiment P .second adv) - error₂ qa qs
    (a*(a/(qa : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (leakedSolver P adv (qa-1) y) (fun _ => True) (2*(8*N+7)) := by
  have h := theorem_suf_K₂_with_budget P (Source.Strong.honestAdversary .second adv) qa qs N hpos
    (fun pk x => by simpa [Source.Strong.honestAdversary] using ha pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hs pk x)
    (fun pk x => by simpa [Source.Strong.honestAdversary] using hN pk x)
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h

end DualCurveSecurity.Source.Strong.Second
