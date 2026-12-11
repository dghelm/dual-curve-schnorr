module

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Companion.First.RawGame
public import DualCurveSecurity.Companion.First.Probability
public import DualCurveSecurity.Companion.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.First
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

open DualCurveSecurity.FirstReduction
open DualCurveSecurity.Companion.Second (HonestInput)
open DCS OracleComp OracleSpec FirstManaged ENNReal

theorem raw_state_probability (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (event : State → Prop) :
    Pr{let r ← fullRaw P adv y}[event r.2.2] =
      Pr{let out ← simulateQ primitiveImpl (main P adv y)}[event out.state] := by
  rw [← raw_main_projection, prEvent_map]
  rfl

theorem raw_selection_probability (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qaC qb : Nat)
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
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) (hy : y ≠ 0) (qaC qb : Nat)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hslots : qaC ≤ qb + 1) :
    Pr{let r ← fullRaw P adv y}[
      RawSuccess (r.1.val • P.second.generator) r.2 ∧
      r.2.2.badSim = false ∧ r.2.2.collision = false ∧ r.2.2.late = false ∧
      ¬ VerifierCell r.2.2] ≤ acceptance P adv qb y := by
  rw [← raw_selection_probability P adv y qaC qb haC hslots]
  apply prEvent_mono_of_support
  rintro r hr ⟨hw, hb, hc, hl, hu⟩
  rcases raw_classification P adv y hy r hr (Or.inl hw) with hs | hs | hs | hs | hs
  · exact hs
  · exact (Bool.false_ne_true (hb.symm.trans hs)).elim
  · exact (Bool.false_ne_true (hc.symm.trans hs)).elim
  · exact (Bool.false_ne_true (hl.symm.trans hs)).elim
  · exact (hu hs.2).elim

/-- Quantitative branch combination: the one K event pays exactly δ₁,
including one final-verifier guess and one nonzero-sampling loss per Sign. -/
theorem raw_success_or_fault_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (x₁ : Nonzero F₁) (qa₁ qaC qs qb : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Pr{let r ← fullRaw P adv (x₁.val • P.first.generator)}[RawSuccess (r.1.val • P.second.generator) r.2 ∨ r.2.2.badSim] ≤
      acceptance P adv qb (x₁.val • P.first.generator) + error₁ qa₁ qaC qs := by
  let y := x₁.val • P.first.generator
  have hm := (prEvent_mono_of_support (fullRaw P adv y) _ _
    (fun r hr => raw_classification P adv y (P.first.smul_ne_zero x₁.property) r hr)).trans
      (union_five (fullRaw P adv y) (fun r => (projectRaw P y r).selected.isSome)
        (fun r => r.2.2.badSim) (fun r => r.2.2.collision) (fun r => r.2.2.late)
        (fun r => r.2.1.2 = true ∧ VerifierCell r.2.2))
  rw [raw_selection_probability P adv y qaC qb haC hslots,
    raw_state_probability P adv y (fun s => s.badSim),
    raw_state_probability P adv y (fun s => s.collision),
    raw_state_probability P adv y (fun s => s.late)] at hm
  refine hm.trans ?_
  have hb := main_failure_bound P adv x₁ qa₁ qaC qs ha₂ haC hs
  have hc := main_collision_bound P adv y qa₁ qs ha₂ hs
  have hl := main_late_bound P adv y qa₁ qaC qs ha₂ haC hs
  have hu := full_raw_guess P adv y
  simpa only [error₁, add_assoc] using
    add_le_add (add_le_add (add_le_add (add_le_add le_rfl hb) hc) hl) hu

open scoped Classical in
noncomputable def honestSuccess (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₁ : F₁) : ProbComp Bool := do
  let x₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
  let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁))
    (session P adv (x₁ • P.first.generator, x₂.val • P.second.generator) x₂.val)).run {}
  pure (decide (RawSuccess (x₂.val • P.second.generator) z))

theorem honest_success_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (x₁ : Nonzero F₁) (qa₁ qaC qs qb : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Pr{let b ← honestSuccess P adv x₁.val}[b = true] ≤
      acceptance P adv qb (x₁.val • P.first.generator) + error₁ qa₁ qaC qs := by
  refine le_trans ?_ (raw_success_or_fault_bound P adv x₁ qa₁ qaC qs qb ha₂ haC hs hslots)
  unfold honestSuccess fullRaw
  simp only [bind_pure_comp]
  apply prEvent_bind_mono_of_forall_le
  intro x₂
  simpa only [prEvent_map, decide_eq_true_eq, fullSession] using
    honest_le_full_or_fault P x₂ x₁.val
      (session P adv (x₁.val • P.first.generator, x₂.val • P.second.generator) x₂.val) {} (RawSuccess (x₂.val • P.second.generator))


end DualCurveSecurity.Companion.First
