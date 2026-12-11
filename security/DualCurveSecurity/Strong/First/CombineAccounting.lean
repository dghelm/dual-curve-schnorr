module

public import DualCurveSecurity.Companion.First.Certified

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Strong.First.Session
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
theorem source_combine_keys {V : Type} (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp SigningBase V) (q : Nat)
    (hq : IsQueryBoundP oa combineCharged q) (s : State) (z : V × State)
    (hz : z ∈ support ((simulateQ (handler P x₂ y) oa).run s)) :
    z.2.combine.keys.length ≤ s.combine.keys.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.combine.keys.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_keys P x₂ y t st w hw).2
  · simpa [ht] using (handler_keys P x₂ y t st w hw).2

/-- Full combiner-key count, rather than the deduplicated digest-field count.
The prefix form above is used at adaptive signing calls. -/

theorem main_combine_keys (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qaC qs : Nat)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) :
    out.state.combine.keys.length ≤ qaC + qs + 1 := by
  rw [main] at hout
  obtain ⟨x₂, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨last, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  change last.2.combine.keys.length ≤ qaC + qs + 1
  have hc := source_combine_keys P x₂ y _ _ ((haC _ _).or (hs _ _)) {} r hr
  have hg := verify_keys P (y, r.1.1) r.1.2.1 r.1.2.2 r.2 last hv
  change r.2.combine.keys.length ≤ 0 + (qaC + qs) at hc
  have := hg.2
  omega


end DualCurveSecurity.Strong.First
