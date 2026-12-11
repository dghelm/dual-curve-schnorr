module

public import DualCurveSecurity.First.RawGame
public import DualCurveSecurity.First.Probability
public import DualCurveSecurity.SelectionBound

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged ENNReal

export SecondReduction (union_five)

noncomputable def error₁ (qa₁ qaC qs : Nat) : ℝ≥0∞ :=
  (qs : ℝ≥0∞) * ((RealEnvelope.n₁ : ℝ≥0∞)⁻¹ +
    ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞) +
    ((qaC + qs + 1 : Nat) : ℝ≥0∞) / (2^256 : ℝ≥0∞)) +
  ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) * ((qa₁ + qs : Nat) : ℝ≥0∞) / (2 * (2^256 : ℝ≥0∞)) +
  ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) * ((qaC + qs + 1 : Nat) : ℝ≥0∞) / (2^256 : ℝ≥0∞) +
  (2^256 : ℝ≥0∞)⁻¹

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem raw_state_probability (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (event : State → Prop) :
    Pr{let r ← fullRaw P adv y}[event r.2.2] =
      Pr{let out ← simulateQ primitiveImpl (main P adv y)}[event out.state] := by
  rw [← raw_main_projection, prEvent_map]
  rfl

theorem raw_selection_probability (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qaC qb : Nat)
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

theorem raw_success_or_fault_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (x₁ : Nonzero F₁) (qa₁ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Pr{let r ← fullRaw P adv (x₁.val • P.first.generator)}[RawSuccess r.2 ∨ r.2.2.badSim] ≤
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
  have hb := main_failure_bound P adv x₁ qa₁ qaC qs ha₁ haC hs
  have hc := main_collision_bound P adv y qa₁ qs ha₁ hs
  have hl := main_late_bound P adv y qa₁ qaC qs ha₁ haC hs
  have hu := full_raw_guess P adv y
  simpa only [error₁, add_assoc] using
    add_le_add (add_le_add (add_le_add (add_le_add le_rfl hb) hc) hl) hu

open scoped Classical in
noncomputable def honestSuccess (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₁ : F₁) : ProbComp Bool := do
  let x₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
  let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁))
    (session P adv (x₁ • P.first.generator, x₂.val • P.second.generator) x₂.val)).run {}
  pure (decide (RawSuccess z))

theorem honest_success_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (x₁ : Nonzero F₁) (qa₁ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Pr{let b ← honestSuccess P adv x₁.val}[b = true] ≤
      acceptance P adv qb (x₁.val • P.first.generator) + error₁ qa₁ qaC qs := by
  refine le_trans ?_ (raw_success_or_fault_bound P adv x₁ qa₁ qaC qs qb ha₁ haC hs hslots)
  unfold honestSuccess fullRaw
  simp only [bind_pure_comp]
  apply prEvent_bind_mono_of_forall_le
  intro x₂
  simpa only [prEvent_map, decide_eq_true_eq, fullSession] using
    honest_le_full_or_fault P x₂ x₁.val
      (session P adv (x₁.val • P.first.generator, x₂.val • P.second.generator) x₂.val) {} RawSuccess

end DualCurveSecurity.FirstReduction
