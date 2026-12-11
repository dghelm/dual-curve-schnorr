module

public import DualCurveSecurity.First.Growth
public import DualCurveSecurity.First.Focus

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstManaged
open DCS OracleSpec OracleComp
attribute [local implicit_reducible] PFunctor.Idx

theorem Passive.focus_eq {V : Type} {p : Run V} (hp : Passive p)
    (s : State) (z : V × State) (hz : z ∈ support (p.run s)) :
    z.2.focusCount = s.focusCount := by
  have he : Prod.fst <$> (p.run s).withQueryLog = p.run s :=
    loggingOracle.fst_map_run_simulateQ _
  rw [← he, support_map] at hz
  obtain ⟨w, hw, h⟩ := hz
  cases h
  exact (hp s w hw).1

theorem LocatedFocus.ordinal_lt {log : QueryLog FocusSpec} {input : Bytes}
    {answer : Challenge} {ordinal position : Nat} (h : LocatedFocus log input answer ordinal position) :
    ordinal < countFocus log := by
  obtain ⟨before, after, rfl, hn, _⟩ := h
  have hc : countFocus [spyEntry (.combine input (some (.adversary ordinal position))),
      focusEntry answer] = 1 := by
    simp [countFocus, spyEntry, focusEntry, isFocus]
  rw [countFocus_append, countFocus_append, hc, hn]
  omega

theorem adversarial_combine_focus (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerCombine true b).run s)) :
    z.2.focusCount ≤ s.focusCount + 1 := by
  cases hc : s.combine.lookup b with
  | some pair =>
    rw [answerCombine_hit true s b pair.1 pair.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact Nat.le_add_right _ _
  | none =>
    simp [answerCombine, StateT.run_bind, hc, observe] at hz
    obtain ⟨_, _, _, _, rfl⟩ := hz
    exact le_rfl

end DualCurveSecurity.FirstManaged

namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem handler_focus_cost (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SigningBase.Domain) (s : State) (z : SigningBase.Range q × State)
    (hz : z ∈ support ((handler P x₂ y q).run s)) :
    z.2.focusCount ≤ s.focusCount + if combineQuery q then 1 else 0 := by
  rcases q with (q | (b | (b | b))) | m
  · exact le_of_eq ((privateSample_passive (ProbComp.uniformFin q)).focus_eq s z hz)
  · exact le_of_eq ((answerFirst_passive b).focus_eq s z hz)
  · exact le_of_eq ((answerSecond_passive b).focus_eq s z hz)
  · exact adversarial_combine_focus b s z hz
  · exact le_of_eq ((sign_passive P x₂ y m).focus_eq s z hz)

theorem main_focus_count_le (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (q : Nat)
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
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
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
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (q qb : Nat)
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
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) : out.selected = none := by
  cases hc : out.selected with
  | none => rfl
  | some c =>
    have ho := main_selected_ordinal_lt P adv y out hout c hc
    have hn := main_focus_count_le P adv y 0 hq out hout
    omega

end DualCurveSecurity.FirstReduction
