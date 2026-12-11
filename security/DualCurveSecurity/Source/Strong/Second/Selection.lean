module

public import DualCurveSecurity.Source.Strong.Accepted
public import DualCurveSecurity.Source.Reduction.Second.Corollaries

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Strong.Second
open DCS OracleSpec OracleComp ENNReal MeasureTheory Reduction Reduction.Second
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Project the full honest run onto the actual ROM cache and signing replies. -/
private theorem fixed_game_honest (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x : Nonzero F₁) (target : Nonzero F₂) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x target))
      (session P adv (P.publicKey (x, target)) x.val)).run {}}[
        success (x.val • P.first.generator) z] =
    Pr{let b ← (simulateQ Source.HashSpec.romImpl (Strong.fixedGame P .second adv (x, target))).run' ∅}[b = true] := by
  have he := EvalDistEq.prEvent_eq
    (honest_session_projection P x target
      (session P adv (P.publicKey (x, target)) x.val) {})
    (fun z : SessionResult A₁ × LogState => z.1.2 = true ∧
      (z.1.1.1 ≠ x.val • P.first.generator ∨ SignatureAlg.signingLogContains z.2.2 z.1.1.2.1 z.1.1.2.2 = false))
  simp only [prEvent_map, Prod.map, logCache] at he
  change Pr{let z ← _}[success _ z] = _ at he
  rw [he]
  simp only [session, simulateQ_bind, logged_adversary_embed, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]
  rw [signing_log_projection]
  simp only [bind_map_left, HasQuery.query, simulateQ_spec_query, logged_verify, romCache_empty,
    logBase_run, bind_pure_comp, prEvent_norm, List.nil_append, Strong.fixedGame,
    honestCompanion, withCompanion, companionSecret,
    simulateQ_bind, StateT.run_bind, StateT.run'_eq]
  apply congrArg prEvent
  apply bind_congr
  intro z
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Suite.publicKey]
  congr 1
  funext v
  apply propext
  exact @k_gate _ (@instDecidableNot _ (Classical.propDecidable _)) _ _

/-- A programmed-cell replay fixes the companion key and the returned byte pair,
so neither way to win strong K can hold on that branch. -/
private theorem classify_success (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (hy : y ≠ 0)
    (r : Nonzero F₁ × (SessionResult A₁ × State)) (hr : r ∈ support (fullRaw P adv y))
    (hs : success (r.1.val • P.first.generator) r.2 ∨ r.2.2.badSim) :
    (projectRaw P y r).selected.isSome ∨ r.2.2.badSim ∨ oracleBad r.2.2 ∨
      (r.2.1.2 = true ∧ VerifierCell r.2.2) := by
  by_cases hb : r.2.2.badSim = true
  · exact Or.inr (Or.inl hb)
  by_cases hc : r.2.2.collision = true
  · exact Or.inr (Or.inr (Or.inl (by simp [oracleBad, hc])))
  by_cases hl : r.2.2.late = true
  · exact Or.inr (Or.inr (Or.inl (by simp [oracleBad, hl])))
  have hw : success (r.1.val • P.first.generator) r.2 := hs.resolve_right hb
  have hout : projectRaw P y r ∈ support (main P adv y) := by
    apply support_simulateQ_subset primitiveImpl
    rw [← raw_main_projection, support_map]
    exact ⟨r, hr, rfl⟩
  have hi := main_no_collision P adv y (projectRaw P y r) hout (Bool.eq_false_iff.mpr hc)
  have hn := main_noInner64 P adv y (projectRaw P y r) hout
  rw [fullRaw] at hr
  obtain ⟨x, _, hr⟩ := mem_support_bind_peel _ _ hr
  obtain ⟨z, hz, hr⟩ := mem_support_bind_peel _ _ hr
  rw [mem_support_pure_iff] at hr
  subst r
  obtain ⟨before, hv⟩ := full_session_verify_support P adv x y z hz hw.1
  have hg := full_session_returned P adv x y hy z hz
  have hclass := verified_selected_or_replay_or_guess P (x.val • P.first.generator) z.1.1.1 y
    z.1.1.2.1 z.1.1.2.2 before z.2 hv hg hi hn (Bool.eq_false_iff.mpr hb)
    (Bool.eq_false_iff.mpr hc) (Bool.eq_false_iff.mpr hl)
  rcases hclass with hsel | hguess | hreplay
  · left
    change (select P (z.1.1.1, y) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2).isSome
    rw [hw.1]
    exact hsel
  · exact Or.inr (Or.inr (Or.inr ⟨hw.1, hguess⟩))
  · rcases hw.2 with hkey | hpair
    · exact (hkey hreplay.1).elim
    · exact (Bool.false_ne_true (hpair.symm.trans hreplay.2)).elim

private theorem full_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (target : Nonzero F₂) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    Pr{let r ← fullRaw P adv (target.val • P.second.generator)}[
      success (r.1.val • P.first.generator) r.2 ∨ r.2.2.badSim] ≤
      acceptance P adv qb (target.val • P.second.generator) + error₂ qa qs := by
  let y := target.val • P.second.generator
  have hm := (prEvent_mono_of_support (fullRaw P adv y) _ _
    (fun r hr => classify_success P adv y (P.second.smul_ne_zero target.property) r hr)).trans
      (union_four (fullRaw P adv y) (fun r => (projectRaw P y r).selected.isSome)
        (fun r => r.2.2.badSim) (fun r => oracleBad r.2.2)
        (fun r => r.2.1.2 = true ∧ VerifierCell r.2.2))
  rw [raw_selection_probability P adv y qa qb ha hslots,
    raw_state_probability P adv y (fun s => s.badSim),
    raw_state_probability P adv y (fun s => oracleBad s)] at hm
  refine hm.trans ?_
  have hb := main_failure_bound P adv target qa qs ha hs
  have hc := main_oracle_bad_bound P adv y qa qs ha hs
  have hu := full_raw_guess P adv y
  simpa only [error₂, error, hashBudget, add_assoc] using
    add_le_add (add_le_add (add_le_add le_rfl hb) hc) hu

private theorem fixed_target_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (target : Nonzero F₂) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    Pr{let x ← $ᵗ (Nonzero F₁)
       let b ← (simulateQ Source.HashSpec.romImpl (Strong.fixedGame P .second adv (x, target))).run' ∅}[b = true] ≤
      acceptance P adv qb (target.val • P.second.generator) + error₂ qa qs := by
  let fixed := (fun x => (simulateQ Source.HashSpec.romImpl (Strong.fixedGame P .second adv (x, target))).run' ∅)
  have he := EvalDistEq.prEvent_eq ((Sampling.directNonzero_uniform RealEnvelope.n₁
    (by decide)).bind_left fixed) (fun b => b = true)
  simp only [prEvent_norm] at he
  change Pr{let x ← $ᵗ (Nonzero F₁); let b ← fixed x}[b = true] ≤ _
  rw [← he]
  refine le_trans ?_ (full_bound P adv target qa qs qb ha hs hslots)
  unfold fullRaw
  simp only [bind_pure_comp, prEvent_norm]
  apply prEvent_bind_mono_of_support
  intro x _
  rw [show Pr{let b ← fixed x}[b = true] = _ from (fixed_game_honest P adv x target).symm]
  simpa only [prEvent_map, fullSession, Suite.publicKey] using
    honest_le_full_or_fault P x target (session P adv (P.publicKey (x, target)) x.val) {}
      (success (x.val • P.first.generator))

/-- Strong K uses the same selector and shared-table loss as ordinary K. -/
theorem companion_le_selection (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    Source.advantage (Source.strongCompanionExperiment P .second adv) ≤ sourceAcceptance P adv qb + error₂ qa qs := by
  rw [advantage_fixed]
  have hswap := EvalDistEq.prEvent_eq (OracleComp.EvalDistEq.bind_bind_swap
    ($ᵗ (Nonzero F₁)) ($ᵗ (Nonzero F₂)) (fun x₁ x₂ => (simulateQ Source.HashSpec.romImpl
      (Strong.fixedGame P .second adv (x₁, x₂))).run' ∅)) (fun b => b = true)
  simp only [prEvent_norm] at hswap
  rw [hswap]
  let : MeasurableSpace (Nonzero F₂) := ⊤
  simp only [sourceAcceptance, selectionExperiment, prEvent_norm, prEvent_bind_of_discrete]
  have hc : (∫⁻ _ : Nonzero F₂, error₂ qa qs ∂𝒟[$ᵗ (Nonzero F₂)]) = error₂ qa qs := by simp
  rw [← hc, ← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro target
  simpa only [acceptance, primitive_prEvent, prEvent_norm, prEvent_bind_of_discrete] using
    fixed_target_bound P adv target qa qs qb ha hs hslots

end DualCurveSecurity.Source.Strong.Second
