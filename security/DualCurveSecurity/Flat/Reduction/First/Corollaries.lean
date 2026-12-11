module

public import DualCurveSecurity.Flat.Reduction.First.Theorem
public import DualCurveSecurity.Flat.Reduction.First.Budget
public import DualCurveSecurity.Flat.Reduction.First.FocusCounting

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.First
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem zero_source_acceptance (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery 0) : sourceAcceptance P adv qb = 0 := by
  unfold sourceAcceptance
  apply prEvent_eq_zero_of_forall_mem_support
  intro b hb htrue
  unfold selectionExperiment at hb
  obtain ⟨target, _, hb⟩ := mem_support_bind_peel _ _ hb
  obtain ⟨out, hout, hb⟩ := mem_support_bind_peel _ _ hb
  rw [mem_support_pure_iff] at hb
  subst b
  have hn := zero_query_no_selection P adv (target.val • P.first.generator) hq out
    (support_simulateQ_subset primitiveImpl _ hout)
  simp [selector, hn] at hb

/-- Zero adversarial hash queries need no division by a zero slot budget. -/
theorem theorem_B₁_zero_queries (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    Flat.advantage (Flat.companionExperiment P .first adv) ≤ error₁ 0 qs := by
  have h := companion_le_selection P adv 0 qs 0 ha hs (by omega)
  simpa only [zero_source_acceptance P adv 0 ha, zero_add] using h

/-- qa slots cover all adversarial focused misses, conservatively counting
all adversarial hash requests. -/
theorem theorem_B₁_queries (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    let a := Flat.advantage (Flat.companionExperiment P .first adv) - error₁ qa qs
    a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qa-1))}[b = true] := by
  have h := theorem_B₁ P adv qa qs (qa-1) ha hs (by omega)
  have hq : qa-1+1 = qa := by omega
  simpa only [hq] using h

/-- Primitive draws only; running time remains argued. -/
theorem theorem_B₁_with_budget (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs N : Nat) (hpos : 0 < qa)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    let a := Flat.advantage (Flat.companionExperiment P .first adv) - error₁ qa qs
    (a*(a/(qa : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qa-1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (solver P adv (qa-1) y) (fun _ => True) (2*(4*N+3)) :=
  ⟨theorem_B₁_queries P adv qa qs hpos ha hs, fun y => solver_budget P adv y (qa-1) N hN⟩

end DualCurveSecurity.Flat.Reduction.First
