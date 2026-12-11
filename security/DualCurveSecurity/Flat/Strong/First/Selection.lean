module

public import DualCurveSecurity.Flat.Strong.Logged
public import DualCurveSecurity.Flat.Reduction.First.SelectionBound

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Strong.First
open DCS OracleSpec OracleComp ENNReal MeasureTheory Reduction Reduction.First
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Project the full honest run onto the actual ROM cache and signing replies. -/
private theorem fixed_game_honest (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x : Nonzero F₂) (target : Nonzero F₁) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x target))
      (session P adv (P.publicKey (target, x)) x.val)).run {}}[
        rawSuccess (x.val • P.second.generator) z] =
    Pr{let b ← (simulateQ Flat.HashSpec.romImpl (Strong.fixedGame P .first adv (target, x))).run' ∅}[b = true] := by
  have he := EvalDistEq.prEvent_eq
    (honest_session_projection P x target
      (session P adv (P.publicKey (target, x)) x.val) {})
    (fun z : SessionResult A₂ × LogState => z.1.2 = true ∧
      (z.1.1.1 ≠ x.val • P.second.generator ∨ SignatureAlg.signingLogContains z.2.2 z.1.1.2.1 z.1.1.2.2 = false))
  simp only [prEvent_map, Prod.map, logCache] at he
  change Pr{let z ← _}[rawSuccess _ z] = _ at he
  exact he.trans (logged_fixed P .first adv (target, x))

/-- A programmed-cell replay fixes the companion key and the returned byte pair,
so neither way to win strong K can hold on that branch. -/
private theorem classify_success (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) (hy : y ≠ 0)
    (r : Nonzero F₂ × (SessionResult A₂ × State)) (hr : r ∈ support (fullRaw P adv y))
    (hs : rawSuccess (r.1.val • P.second.generator) r.2 ∨ r.2.2.badSim) :
    (projectRaw P y r).selected.isSome ∨ r.2.2.badSim ∨
      (r.2.1.2 = true ∧ VerifierCell r.2.2) := by
  by_cases hb : r.2.2.badSim = true
  · exact Or.inr (Or.inl hb)
  have hw : rawSuccess (r.1.val • P.second.generator) r.2 := hs.resolve_right hb
  have hout : projectRaw P y r ∈ support (main P adv y) := by
    apply support_simulateQ_subset primitiveImpl
    rw [← raw_main_projection, support_map]
    exact ⟨r, hr, rfl⟩
  have hinner := main_noInner P adv y (projectRaw P y r) hout
  rw [fullRaw] at hr
  obtain ⟨x, _, hr⟩ := mem_support_bind_peel _ _ hr
  obtain ⟨z, hz, hr⟩ := mem_support_bind_peel _ _ hr
  rw [mem_support_pure_iff] at hr
  subst r
  obtain ⟨before, hv⟩ := full_session_verify_support P adv x y z hz hw.1
  have hg := full_session_returned P adv x y hy z hz
  have hclass := verified_selected_or_replay_or_guess P (x.val • P.second.generator) z.1.1.1 y
    z.1.1.2.1 z.1.1.2.2 before z.2 hv hg hinner (Bool.eq_false_iff.mpr hb)
  rcases hclass with hsel | hguess | hreplay
  · left
    change (select P (y, z.1.1.1) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2).isSome
    rw [hw.1]
    exact hsel
  · exact Or.inr (Or.inr ⟨hw.1, hguess⟩)
  · exact (not_success_of_replay hreplay.1 hreplay.2 hw).elim

private theorem full_bound (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (target : Nonzero F₁) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) (hslots : qa ≤ qb+1) :
    Pr{let r ← fullRaw P adv (target.val • P.first.generator)}[
      rawSuccess (r.1.val • P.second.generator) r.2 ∨ r.2.2.badSim] ≤
      acceptance P adv qb (target.val • P.first.generator) + error₁ qa qs := by
  let y := target.val • P.first.generator
  have hm := (prEvent_mono_of_support (fullRaw P adv y) _ _
    (fun r hr => classify_success P adv y (P.first.smul_ne_zero target.property) r hr)).trans
      (union_three (fullRaw P adv y) (fun r => (projectRaw P y r).selected.isSome)
        (fun r => r.2.2.badSim)
        (fun r => r.2.1.2 = true ∧ VerifierCell r.2.2))
  rw [raw_selection_probability P adv y qa qb ha hslots,
    raw_state_probability P adv y (fun s => s.badSim)] at hm
  refine hm.trans ?_
  have hb := main_failure_bound P adv target qa qs ha hs
  have hu := full_raw_guess P adv y
  simpa only [error₁, error, hashBudget, add_assoc] using
    add_le_add (add_le_add le_rfl hb) hu

private theorem fixed_target_bound (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (target : Nonzero F₁) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) (hslots : qa ≤ qb+1) :
    Pr{let x ← $ᵗ (Nonzero F₂)
       let b ← (simulateQ Flat.HashSpec.romImpl (Strong.fixedGame P .first adv (target, x))).run' ∅}[b = true] ≤
      acceptance P adv qb (target.val • P.first.generator) + error₁ qa qs := by
  let fixed := (fun x => (simulateQ Flat.HashSpec.romImpl (Strong.fixedGame P .first adv (target, x))).run' ∅)
  have he := EvalDistEq.prEvent_eq ((Sampling.directNonzero_uniform RealEnvelope.n₂
    (by decide)).bind_left fixed) (fun b => b = true)
  simp only [prEvent_norm] at he
  change Pr{let x ← $ᵗ (Nonzero F₂); let b ← fixed x}[b = true] ≤ _
  rw [← he]
  refine le_trans ?_ (full_bound P adv target qa qs qb ha hs hslots)
  unfold fullRaw
  simp only [bind_pure_comp, prEvent_norm]
  apply prEvent_bind_mono_of_support
  intro x _
  rw [show Pr{let b ← fixed x}[b = true] = _ from (fixed_game_honest P adv x target).symm]
  simpa only [prEvent_map, fullSession, Suite.publicKey] using
    honest_le_full_or_fault P x target (session P adv (P.publicKey (target, x)) x.val) {}
      (rawSuccess (x.val • P.second.generator))

/-- Strong K uses the same selector and shared-table loss as ordinary K. -/
theorem companion_le_selection (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) (hslots : qa ≤ qb+1) :
    Flat.advantage (Flat.strongCompanionExperiment P .first adv) ≤ sourceAcceptance P adv qb + error₁ qa qs := by
  rw [advantage_fixed]
  let : MeasurableSpace (Nonzero F₁) := ⊤
  simp only [sourceAcceptance, selectionExperiment, prEvent_norm, prEvent_bind_of_discrete]
  have hc : (∫⁻ _ : Nonzero F₁, error₁ qa qs ∂𝒟[$ᵗ (Nonzero F₁)]) = error₁ qa qs := by simp
  rw [← hc, ← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro target
  simpa only [acceptance, primitive_prEvent, prEvent_norm, prEvent_bind_of_discrete] using
    fixed_target_bound P adv target qa qs qb ha hs hslots

end DualCurveSecurity.Flat.Strong.First
