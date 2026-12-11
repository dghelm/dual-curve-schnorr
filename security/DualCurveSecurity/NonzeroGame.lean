module

public import DualCurveSecurity.Session
public import DualCurveSecurity.SecondProbability

@[expose] public section
set_option linter.concreteInstances false
set_option maxRecDepth 2000
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed ENNReal MeasureTheory

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- A common randomized continuation, including actual Verify and selection. -/
def finish (P : Suite A₁ A₂) (pk : A₁ × A₂) (r : (Message × Envelope) × State) :
    ProbComp (Output A₂) := do
  let v ← (simulateQ (erasedBase false) (P.verify pk r.1.1 r.1.2)).run r.2
  pure ⟨select P pk r.1.1 r.1.2 v.1 v.2, v.2⟩

noncomputable def nonzeroMain (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₂ : F₂) : ProbComp (Output A₂) := do
  let x₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  let pk := (x₁.val • P.first.generator, x₂ • P.second.generator)
  let r ← (simulateQ (nonzeroHandler P x₁ x₂) (adv.main pk x₁.val)).run {}
  finish P pk r

theorem main_erased (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    simulateQ primitiveImpl (main P adv y) = (do
      let x₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      let pk := (x₁.val • P.first.generator, y)
      let r ← (simulateQ (primitiveImpl.mapStateTBase (handler P x₁ y)) (adv.main pk x₁.val)).run {}
      finish P pk r) := by
  rw [main_sessions]
  apply bind_congr
  intro x₁
  simp_rw [sessionExperiment, ← QueryImpl.simulateQ_mapStateTBase_run, session_run]
  simp [finish, erasedBase, map_bind, QueryImpl.simulateQ_mapStateTBase_run]

/-- The sole nonzero-sampling loss survives the entire source program and its
randomized final verifier/selector. It need not be paid separately for filters. -/
theorem nonzero_main_tv (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₂ : F₂) (qs : Nat)
    (hqs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    letI : MeasurableSpace (Output A₂) := ⊤
    measureETVDist (nonzeroMain P adv x₂)
      (simulateQ primitiveImpl (main P adv (x₂ • P.second.generator))) ≤
      (qs : ℝ≥0∞) * (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Output A₂) := ⊤
  let : MeasurableSpace (Nonzero F₁) := ⊤
  let : MeasurableSpace ((Message × Envelope) × State) := ⊤
  rw [main_erased]
  unfold nonzeroMain
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => (qs : ℝ≥0∞) * (RealEnvelope.n₂ : ℝ≥0∞)⁻¹)
    (Filter.Eventually.of_forall (fun x₁ => ?_))).trans (le_of_eq ?_)
  · exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans
      (adaptive_nonzero_tv P x₁ x₂ _ qs (hqs _ _) {})
  · simp

noncomputable def nonzeroSelectionExperiment (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) : ProbComp Bool := do
  let x₂ ← $ᵗ (Nonzero F₂)
  let out ← nonzeroMain P adv x₂.val
  pure (selector qb out).isSome

/-- Averaging nonzero surviving keys introduces no extra statistical loss. -/
theorem nonzero_selected_le_source (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb qs : Nat)
    (hqs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let b ← nonzeroSelectionExperiment P adv qb}[b = true] ≤ sourceAcceptance P adv qb +
      (qs : ℝ≥0∞) * (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Nonzero F₂) := ⊤
  let : MeasurableSpace (Output A₂) := ⊤
  simp only [nonzeroSelectionExperiment, sourceAcceptance, selectionExperiment, prEvent_norm,
    prEvent_bind_of_discrete]
  have hc : (∫⁻ _ : Nonzero F₂, (qs : ℝ≥0∞) * (RealEnvelope.n₂ : ℝ≥0∞)⁻¹
      ∂𝒟[$ᵗ (Nonzero F₂)]) = (qs : ℝ≥0∞) * (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ := by simp
  rw [← hc]
  rw [← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro x₂
  exact (prEvent_le_prEvent_add_measureETVDist _ _ _ Measurable.of_discrete).trans
    (add_le_add le_rfl (nonzero_main_tv P adv x₂.val qs hqs))

end DualCurveSecurity.SecondReduction
