module

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Strong.Second.RawGame
public import DualCurveSecurity.Strong.Second.AcceptedGame
public import DualCurveSecurity.Strong.Second.FailureAccumulation
public import DualCurveSecurity.Strong.Second.CompanionAccumulation
public import DualCurveSecurity.Strong.Errors
public import DualCurveSecurity.Strong.Second.Probability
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

theorem raw_state_probability (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (event : State → Prop) :
    Pr{let r ← fullRaw P adv y}[event r.2.2] =
      Pr{let out ← simulateQ primitiveImpl (main P adv y)}[event out.state] := by
  rw [← raw_main_projection, prEvent_map]
  rfl

theorem raw_selection_probability (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qaC qb : Nat)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC) (hslots : qaC ≤ qb + 1) :
    Pr{let r ← fullRaw P adv y}[(projectRaw P y r).selected.isSome] = acceptance P adv qb y := by
  rw [acceptance, ← primitive_prEvent, ← raw_main_projection, prEvent_map]
  apply prEvent_congr_of_support
  intro r hr
  have hout : projectRaw P y r ∈ support (main P adv y) := by
    apply support_simulateQ_subset primitiveImpl
    rw [← raw_main_projection, support_map]
    exact ⟨r, hr, rfl⟩
  rw [selector_complete P adv y qaC qb haC hslots (projectRaw P y r) hout]

/-- Both K-win branches enter one selection event outside the already
named bad events. Combining branches introduces no quantitative loss. -/
theorem clean_K_le_selection (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (hy : y ≠ 0) (qaC qb : Nat)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hslots : qaC ≤ qb + 1) :
    Pr{let r ← fullRaw P adv y}[
      RawSuccess (r.1.val • P.first.generator) r.2 ∧
      r.2.2.badSim = false ∧ r.2.2.collision = false ∧ r.2.2.late = false ∧ r.2.2.first.values.Nodup ∧
      ¬ VerifierCell r.2.2] ≤ acceptance P adv qb y := by
  rw [← raw_selection_probability P adv y qaC qb haC hslots]
  apply prEvent_mono_of_support
  rintro r hr ⟨hw, hb, hc, hl, hn, hu⟩
  rcases raw_classification P adv y hy r hr (Or.inl hw) with hs | hs | hs | hs | hs | hs
  · exact hs
  · exact (Bool.false_ne_true (hb.symm.trans hs)).elim
  · exact (Bool.false_ne_true (hc.symm.trans hs)).elim
  · exact (Bool.false_ne_true (hl.symm.trans hs)).elim
  · exact (hs hn).elim
  · exact (hu hs.2).elim

/-- Quantitative branch combination: the one SUF-K event pays errorStrong₂,
including the companion birthday term, one final-verifier guess, and one
nonzero-sampling loss per Sign. -/
theorem raw_success_or_fault_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₂ : Nonzero F₂) (qa₁ qa₂ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Pr{let r ← fullRaw P adv (x₂.val • P.second.generator)}[RawSuccess (r.1.val • P.first.generator) r.2 ∨ r.2.2.badSim] ≤
      acceptance P adv qb (x₂.val • P.second.generator) + errorStrong₂ qa₁ qa₂ qaC qs := by
  let y := x₂.val • P.second.generator
  have hm := (prEvent_mono_of_support (fullRaw P adv y) _ _
    (fun r hr => raw_classification P adv y (P.second.smul_ne_zero x₂.property) r hr)).trans
      (union_five (fullRaw P adv y) (fun r => (projectRaw P y r).selected.isSome)
        (fun r => r.2.2.badSim) (fun r => r.2.2.collision) (fun r => r.2.2.late)
        (fun r => ¬ r.2.2.first.values.Nodup ∨ (r.2.1.2 = true ∧ VerifierCell r.2.2)))
  rw [raw_selection_probability P adv y qaC qb haC hslots,
    raw_state_probability P adv y (fun s => s.badSim),
    raw_state_probability P adv y (fun s => s.collision),
    raw_state_probability P adv y (fun s => s.late)] at hm
  refine hm.trans ?_
  have hb := main_failure_bound P adv x₂ qa₂ qaC qs ha₂ haC hs
  have hc := main_collision_bound P adv y qa₂ qs ha₂ hs
  have hl := main_late_bound P adv y qa₂ qaC qs ha₂ haC hs
  have hj := main_companion_collision_bound P adv y qa₁ qs ha₁ hs
  have hu := full_raw_guess P adv y
  have hlast : Pr{let r ← fullRaw P adv y}[
      ¬ r.2.2.first.values.Nodup ∨ (r.2.1.2 = true ∧ VerifierCell r.2.2)] ≤
      (2^256 : ℝ≥0∞)⁻¹ + companionError qa₁ qs := by
    rw [add_comm]
    refine (prEvent_or_le _ _ _).trans (add_le_add ?_ hu)
    rw [raw_state_probability P adv y (fun s => ¬ s.first.values.Nodup)]
    exact hj
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (le_rfl : acceptance P adv qb y ≤ acceptance P adv qb y) hb) hc) hl) hlast
  simpa only [errorStrong₂, error₂, companionError, add_assoc] using hsum

open scoped Classical in
noncomputable def honestSuccess (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₂ : F₂) : ProbComp Bool := do
  let x₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂))
    (loggedSession P adv (x₁.val • P.first.generator, x₂ • P.second.generator) x₁.val)).run {}
  pure (decide (RawSuccess (x₁.val • P.first.generator) z))

theorem honest_success_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₂ : Nonzero F₂) (qa₁ qa₂ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Pr{let b ← honestSuccess P adv x₂.val}[b = true] ≤
      acceptance P adv qb (x₂.val • P.second.generator) + errorStrong₂ qa₁ qa₂ qaC qs := by
  refine le_trans ?_ (raw_success_or_fault_bound P adv x₂ qa₁ qa₂ qaC qs qb ha₁ ha₂ haC hs hslots)
  unfold honestSuccess fullRaw
  simp only [bind_pure_comp]
  apply prEvent_bind_mono_of_forall_le
  intro x₁
  simpa only [prEvent_map, decide_eq_true_eq, fullSession] using
    honest_le_full_or_fault P x₁ x₂.val
      (loggedSession P adv (x₁.val • P.first.generator, x₂.val • P.second.generator) x₁.val) {} (RawSuccess (x₁.val • P.first.generator))


end DualCurveSecurity.Strong.Second
