module

public import DualCurveSecurity.Source.Reduction.Second.Reachability
public import DualCurveSecurity.Source.Reduction.FocusCounting
public import DualCurveSecurity.Source.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_passive (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) (e : Challenge) (r : A₂) (hr : r ≠ 0) (response : F₂) :
    Passive (signTail P x y m e r response) := by
  unfold signTail
  apply (privateSample_passive _).bind
  intro k
  apply Passive.get.bind
  intro before
  split
  · exact fail_passive m
  · apply (answerHash_inner_passive _ _ _ (inner_length_ne64 _ (by decide) _ _ _
      (P.first.smul_ne_zero k.property) (P.first.smul_ne_zero x.property))).bind
    intro h
    apply (answerHash_inner_passive _ _ _ (inner_length_ne64 _ (by decide) _ _ _ hr hy)).bind
    intro h'
    exact program_passive _ _

omit [DecidableEq A₁] in
theorem sign_passive (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message) :
    Passive (sign P x y m) := by
  unfold sign
  split
  · exact returnReply_passive m none
  · split
    · exact fail_passive m
    next hy =>
      apply (privateSample_passive _).bind
      intro e
      apply (privateSample_passive _).bind
      intro response
      dsimp only
      split
      · exact fail_passive m
      next hr => exact signTail_passive P x y hy m e _ hr response

omit [DecidableEq A₁] in
theorem handler_focus_cost (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (q : Source.SigningBase.Domain) (s : State) (z : Source.SigningBase.Range q × State)
    (hz : z ∈ support ((handler P x y q).run s)) :
    z.2.focusCount ≤ s.focusCount + if Source.hashQuery q then 1 else 0 := by
  rcases q with (n | b) | m
  · exact le_of_eq ((query_passive (.inl n) (by intro h; cases h)).focus_eq s z hz)
  · exact hash_focus_cost _ b s z hz
  · exact le_of_eq ((sign_passive P x y m).focus_eq s z hz)

theorem main_focus_count_le (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (q : Nat)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery q)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) : out.state.focusCount ≤ q := by
  rw [main] at hout
  obtain ⟨x, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  rw [finish] at hout
  obtain ⟨v, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  have hb := (hq _ _).cost_le_of_mem_support_run_simulateQ (fun s : State => s.focusCount)
    (impl := handler P x y)
    (fun t ht st w hw => by simpa only [ht, ↓reduceIte] using handler_focus_cost P x y t st w hw)
    (fun t ht st w hw => by simpa only [ht, ↓reduceIte, Nat.add_zero] using handler_focus_cost P x y t st w hw) {} r hr
  have he := (simulateQ_passive _ (base_verify_passive .second) _).focus_eq r.2 v hv
  simpa only [he, Nat.zero_add] using hb

theorem main_selected_ordinal_lt (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) (c : Candidate A₂)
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
theorem selector_complete (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (q qb : Nat)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery q) (hslots : q ≤ qb + 1)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) :
    (selector qb out).isSome = out.selected.isSome := by
  cases hc : out.selected with
  | none => simp [selector, hc]
  | some c =>
    have ho := main_selected_ordinal_lt P adv y out hout c hc
    have hn := main_focus_count_le P adv y q hq out hout
    have hl : c.ordinal ≤ qb := by omega
    simp [selector, hc, hl]

theorem zero_query_no_selection (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (hq : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery 0)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) : out.selected = none := by
  cases hc : out.selected with
  | none => rfl
  | some c =>
    have ho := main_selected_ordinal_lt P adv y out hout c hc
    have hn := main_focus_count_le P adv y 0 hq out hout
    omega



end DualCurveSecurity.Source.Reduction.Second
