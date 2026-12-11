module

public import DualCurveSecurity.Companion.Second.Certified

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.RunGrowth
public import DualCurveSecurity.Strong.Second.Budget
public import DualCurveSecurity.Strong.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

omit [DecidableEq A₁] in
theorem source_inner_size {V : Type} (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (oa : OracleComp SigningBase V) (q : Nat)
    (hq : IsQueryBoundP oa innerCharged q) (s : State) (z : V × State)
    (hz : z ∈ support ((simulateQ (handler P x₁ y) oa).run s)) :
    z.2.second.values.length ≤ s.second.values.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.second.values.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.1
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.1

omit [DecidableEq A₁] in
theorem source_combine_size {V : Type} (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (oa : OracleComp SigningBase V) (q : Nat)
    (hq : IsQueryBoundP oa combineCharged q) (s : State) (z : V × State)
    (hz : z ∈ support ((simulateQ (handler P x₁ y) oa).run s)) :
    z.2.combineFields.length ≤ s.combineFields.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.combineFields.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.2.2
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.2.2

theorem main_sizes (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (qa₂ qaC qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) :
    out.state.second.values.length ≤ qa₂ + qs + 1 ∧
      out.state.combineFields.length ≤ qaC + qs + 1 := by
  rw [main] at hout
  obtain ⟨x₁, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨last, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  change last.2.second.values.length ≤ qa₂ + qs + 1 ∧
    last.2.combineFields.length ≤ qaC + qs + 1
  have hi := source_inner_size P x₁ y _ _ ((ha₂ _ _).or (hs _ _)) {} r hr
  have hc := source_combine_size P x₁ y _ _ ((haC _ _).or (hs _ _)) {} r hr
  have hg := verify_grow P (r.1.1, y) r.1.2.1 r.1.2.2 r.2 last hv
  change r.2.second.values.length ≤ 0 + (qa₂ + qs) at hi
  change r.2.combineFields.length ≤ 0 + (qaC + qs) at hc
  exact ⟨by have := hg.2.1; omega, by have := hg.2.2.2; omega⟩


end DualCurveSecurity.Strong.Second
