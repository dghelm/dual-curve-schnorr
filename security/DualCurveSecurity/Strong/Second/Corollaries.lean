module

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Strong.Second.Theorem
public import DualCurveSecurity.Strong.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal

theorem zero_source_acceptance (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0) :
    sourceAcceptance P adv qb = 0 := by
  unfold sourceAcceptance
  apply prEvent_eq_zero_of_forall_mem_support
  intro b hb htrue
  unfold selectionExperiment at hb
  obtain ⟨x₂, _, hb⟩ := mem_support_bind_peel _ _ hb
  obtain ⟨out, hout, hb⟩ := mem_support_bind_peel _ _ hb
  rw [mem_support_pure_iff] at hb
  subst b
  have hn := zero_query_no_selection P adv (x₂.val • P.second.generator) hq out
    (support_simulateQ_subset primitiveImpl _ hout)
  simp [selector, hn] at hb

/-- With no adversarial combiner query, every real win is covered by the
explicit error term. No division by a zero selector-slot count is needed. -/
theorem theorem_suf_K₂_zero_queries (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (Strong.companionExperiment P .second adv) ≤ errorStrong₂ qa₁ qa₂ 0 qs := by
  have h := companion_le_selection P adv qa₁ qa₂ 0 qs 0 ha₁ ha₂ haC hs (by omega)
  simpa only [zero_source_acceptance P adv 0 haC, zero_add] using h

/-- For a positive adversarial combiner-query budget, take exactly that many
selector slots, as in the written SUF-K₂. -/
theorem theorem_suf_K₂_queries (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (Strong.companionExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true] := by
  have h := theorem_suf_K₂ P adv qa₁ qa₂ qaC qs (qaC - 1) ha₁ ha₂ haC hs (by omega)
  have hq : qaC - 1 + 1 = qaC := by omega
  simpa only [hq] using h

/-- The same concrete solver witnessing SUF-K₂ uses a worst-case bounded number
of primitive integer draws, including its unsuccessful replay branches. -/
theorem theorem_suf_K₂_with_budget (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₁ qa₂ qaC qs N : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Suite.advantage (Strong.companionExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true]) ∧
    ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (fun _ => True) (2 * (7 * N + 6)) :=
  ⟨theorem_suf_K₂_queries P adv qa₁ qa₂ qaC qs hpos ha₁ ha₂ haC hs,
    fun y => solver_budget P adv y (qaC - 1) N hN⟩


end DualCurveSecurity.Strong.Second
