module

public import DualCurveSecurity.Flat.Strong.Leaked
public import DualCurveSecurity.Flat.Strong.First.Selection
public import DualCurveSecurity.Flat.Reduction.First.Leaked

/-! Strong K and L use the K selector from the VFLAT reduction. The K game permits a
changed companion, and the L game fixes the honest companion. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Strong.First
open DCS OracleSpec OracleComp ENNReal Reduction Reduction.First
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem theorem_suf_K₁ (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) (hslots : qa ≤ qb+1) :
    let ε := Flat.advantage (Flat.strongCompanionExperiment P .first adv)
    let δ := error₁ qa qs
    let a := ε - δ
    a * (a / (qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv qb)}[b = true] := by
  dsimp only
  have h := Strong.First.companion_le_selection P adv qa qs qb ha hs hslots
  have ha : Flat.advantage (Flat.strongCompanionExperiment P .first adv) - error₁ qa qs ≤
      sourceAcceptance P adv qb := tsub_le_iff_right.mpr h
  refine le_trans ?_ (solver_bound P adv qb)
  exact mul_le_mul' ha (tsub_le_tsub_right (ENNReal.div_le_div_right ha _) _)

theorem theorem_suf_K₁_zero_queries (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    Flat.advantage (Flat.strongCompanionExperiment P .first adv) ≤ error₁ 0 qs := by
  have h := Strong.First.companion_le_selection P adv 0 qs 0 ha hs (by omega)
  simpa only [zero_source_acceptance P adv 0 ha, zero_add] using h

/-- qa slots cover all adversarial focused misses, conservatively counting
all adversarial hash requests. -/
theorem theorem_suf_K₁_queries (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    let a := Flat.advantage (Flat.strongCompanionExperiment P .first adv) - error₁ qa qs
    a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qa-1))}[b = true] := by
  have h := theorem_suf_K₁ P adv qa qs (qa-1) ha hs (by omega)
  have hq : qa-1+1 = qa := by omega
  simpa only [hq] using h

/-- Worst-case primitive draws across both executions of the fork. -/
theorem theorem_suf_K₁_with_budget (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.strongCompanionExperiment P .first adv) - error₁ qa qs
    (a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (solver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) :=
  ⟨theorem_suf_K₁_queries P adv qa qs hpos ha hs, fun y => solver_budget P adv y (qa-1) N hN⟩

theorem theorem_suf_L₁ (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) (hslots : qa ≤ qb+1) :
    let a := Flat.advantage (Flat.strongLeakedExperiment P .first adv) - error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv qb)}[b = true] := by
  have h := theorem_suf_K₁ P (Flat.Reduction.honestCompanionAdversary .first adv) qa qs qb
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using hs pk x) hslots
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h


theorem theorem_suf_L₁_queries (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    let a := Flat.advantage (Flat.strongLeakedExperiment P .first adv) - error₁ qa qs
    a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv (qa-1))}[b = true] := by
  have h := theorem_suf_K₁_queries P (Flat.Reduction.honestCompanionAdversary .first adv) qa qs hpos
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using hs pk x)
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h

theorem theorem_suf_L₁_zero_queries (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    Flat.advantage (Flat.strongLeakedExperiment P .first adv) ≤ error₁ 0 qs := by
  have h := theorem_suf_K₁_zero_queries P (Flat.Reduction.honestCompanionAdversary .first adv) qs
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using hs pk x)
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h

theorem theorem_suf_L₁_with_budget (P : Parameters A₁ A₂)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.strongLeakedExperiment P .first adv) - error₁ qa qs
    (a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (leakedSolver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) := by
  have h := theorem_suf_K₁_with_budget P (Flat.Reduction.honestCompanionAdversary .first adv) qa qs N hpos
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using ha pk x)
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using hs pk x)
    (fun pk x => by simpa [Flat.Reduction.honestCompanionAdversary] using hN pk x)
  simpa only [Strong.leaked_eq_companion, leakedSolver] using h

end DualCurveSecurity.Flat.Strong.First
