module

public import DualCurveSecurity.Companion.First.Certified

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Strong.First.Budget
public import DualCurveSecurity.Strong.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem source_inner_size {V : Type} (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp SigningBase V) (q : Nat)
    (hq : IsQueryBoundP oa innerCharged q) (s : State) (z : V × State)
    (hz : z ∈ support ((simulateQ (handler P x₂ y) oa).run s)) :
    z.2.first.values.length ≤ s.first.values.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.first.values.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.1
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.1


omit [DecidableEq A₂] in
theorem source_combine_size {V : Type} (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp SigningBase V) (q : Nat)
    (hq : IsQueryBoundP oa combineCharged q) (s : State) (z : V × State)
    (hz : z ∈ support ((simulateQ (handler P x₂ y) oa).run s)) :
    z.2.combineFields.length ≤ s.combineFields.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.combineFields.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.2.2
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.2.2


theorem main_sizes (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (qa₁ qaC qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) :
    out.state.first.values.length ≤ qa₁ + qs + 1 ∧
      out.state.combineFields.length ≤ qaC + qs + 1 := by
  rw [main] at hout
  obtain ⟨x₂, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨last, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  change last.2.first.values.length ≤ qa₁ + qs + 1 ∧
    last.2.combineFields.length ≤ qaC + qs + 1
  have hi := source_inner_size P x₂ y _ _ ((ha₁ _ _).or (hs _ _)) {} r hr
  have hc := source_combine_size P x₂ y _ _ ((haC _ _).or (hs _ _)) {} r hr
  have hg := verify_grow P (y, r.1.1) r.1.2.1 r.1.2.2 r.2 last hv
  change r.2.first.values.length ≤ 0 + (qa₁ + qs) at hi
  change r.2.combineFields.length ≤ 0 + (qaC + qs) at hc
  exact ⟨by have := hg.2.1; omega, by have := hg.2.2.2; omega⟩


end DualCurveSecurity.Strong.First
