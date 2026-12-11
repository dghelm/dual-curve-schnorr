module

public import DualCurveSecurity.Companion.First.Certified

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Strong.First.Growth
public import DualCurveSecurity.Strong.First.Focus
public import DualCurveSecurity.Strong.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem main_focus_count_le (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (q : Nat)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery q)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) : out.state.focusCount ≤ q := by
  rw [main] at hout
  obtain ⟨x₂, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨last, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  change last.2.focusCount ≤ q
  have hb := (hq _ _).cost_le_of_mem_support_run_simulateQ (fun s : State => s.focusCount)
    (impl := handler P x₂ y)
    (fun t ht st w hw => by simpa [ht] using handler_focus_cost P x₂ y t st w hw)
    (fun t ht st w hw => by simpa [ht] using handler_focus_cost P x₂ y t st w hw) {} r hr
  have he := (simulateQ_passive _ (baseImpl_verify_passive) _).focus_eq r.2 last hv
  simpa only [he, Nat.zero_add] using hb


theorem main_selected_ordinal_lt (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) (c : Candidate A₁)
    (hc : out.selected = some c) : c.ordinal < out.state.focusCount := by
  have he : Prod.fst <$> (main P adv y).withQueryLog = main P adv y :=
    loggingOracle.fst_map_run_simulateQ _
  have hlog := hout
  rw [← he, support_map] at hlog
  obtain ⟨w, hw, h⟩ := hlog
  have hw' : (out, w.2) ∈ support (main P adv y).withQueryLog := by
    simpa only [← h] using hw
  have hg := main_focus_good P adv y out w.2 hw'
  obtain ⟨input, hi⟩ := main_selected_origin P adv y out hout c hc
  rw [hg.2.1]
  exact (hg.2.2 input c.signature.challenge c.ordinal c.position hi).ordinal_lt

/-- Slot truncation loses no selected output once the structural adversarial
combiner-query budget fits in the supplied slot count. -/

theorem selector_complete (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (q qb : Nat)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery q) (hslots : q ≤ qb + 1)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) :
    (selector qb out).isSome = out.selected.isSome := by
  cases hc : out.selected with
  | none => simp [selector, hc]
  | some c =>
    have ho := main_selected_ordinal_lt P adv y out hout c hc
    have hn := main_focus_count_le P adv y q hq out hout
    have hl : c.ordinal ≤ qb := by omega
    simp [selector, hc, hl]


theorem zero_query_no_selection (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) : out.selected = none := by
  cases hc : out.selected with
  | none => rfl
  | some c =>
    have ho := main_selected_ordinal_lt P adv y out hout c hc
    have hn := main_focus_count_le P adv y 0 hq out hout
    omega


end DualCurveSecurity.Strong.First
