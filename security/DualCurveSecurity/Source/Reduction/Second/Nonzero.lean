module

public import DualCurveSecurity.Source.Reduction.Second.Sign
public import DualCurveSecurity.Source.Reduction.ROM
public import DualCurveSecurity.SamplingLoss
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.ProgramLogic.Relational.SimulateQ

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp MeasureTheory ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def signDispatch (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (z : Option (A₂ × F₂)) : Run Envelope :=
  match z with
  | none => fail m
  | some (r, response) => signTail P x y m e r response

/-- Proof-only nonzero-nonce hybrid. The concrete solver keeps its actual
full-response sampler. The full state and the actual reply log are retained. -/
noncomputable def nonzeroSign (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) : Run Envelope := do
  if ¬ Source.inDomain m then returnReply m none
  else
    let e ← privateSample ($ᵗ Challenge)
    let k ← privateSample ($ᵗ (Nonzero F₂))
    signDispatch P x (target.val • P.second.generator) m e
      (some (k.val • P.second.generator, k.val + RealEnvelope.reduce₂ e * target.val))

omit [DecidableEq A₁] in
theorem sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (hy : y ≠ 0) (m : Message) (s : State) :
    simulateQ primitiveImpl ((sign P x y m).run s) =
      (if ¬ Source.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let e ← $ᵗ Challenge
        let z ← Sampling.oneShotSimulator P.second y (RealEnvelope.reduce₂ e)
        simulateQ primitiveImpl ((signDispatch P x y m e z).run s)) := by
  by_cases hm : ¬ Source.inDomain m
  · simp [sign, hm]
  · simp only [sign, hm, ↓reduceIte, hy, StateT.run_bind, privateSample,
      simulateQ_bind, StateT.run_monadLift, bind_pure_comp,
      Sampling.oneShotSimulator, bind_map_left]
    congr 1
    funext e
    congr 1
    funext response
    by_cases hr : response • P.second.generator - RealEnvelope.reduce₂ e • y = 0
    · simp [Sampling.oneShotOutput, signDispatch, hr]
    · simp [Sampling.oneShotOutput, hr, signDispatch]

omit [DecidableEq A₁] in
/-- The one-field-atom loss holds through the COMPLETE stateful continuation,
without conditioning on successful signing, selection or replay. -/
theorem sign_nonzero_tv (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) :
    letI : MeasurableSpace (Envelope × State) := ⊤
    measureETVDist
      (simulateQ primitiveImpl ((nonzeroSign P x target m).run s))
      (simulateQ primitiveImpl ((sign P x (target.val • P.second.generator) m).run s)) ≤
      (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let : MeasurableSpace Challenge := ⊤
  let : MeasurableSpace (Option (A₂ × F₂)) := ⊤
  rw [sign_factor P x _ (P.second.smul_ne_zero target.property)]
  by_cases hm : ¬ Source.inDomain m
  · simp [nonzeroSign, hm]
  · rw [ite_eq_right hm]
    have he : simulateQ primitiveImpl ((nonzeroSign P x target m).run s) = (do
        let e ← $ᵗ Challenge
        let z ← (fun k : Nonzero F₂ => some
          (k.val • P.second.generator, k.val + RealEnvelope.reduce₂ e * target.val)) <$>
            ($ᵗ (Nonzero F₂))
        simulateQ primitiveImpl
          ((signDispatch P x (target.val • P.second.generator) m e z).run s)) := by
      simp [nonzeroSign, hm, StateT.run_bind, privateSample]
    rw [he]
    refine (measureETVDist_bind_bind_le_lintegral _ _ _
      Measurable.of_discrete Measurable.of_discrete (fun _ => (RealEnvelope.n₂ : ℝ≥0∞)⁻¹)
      (Filter.Eventually.of_forall (fun e => ?_))).trans (le_of_eq ?_)
    · refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
      simpa only [ZMod.card] using
        Sampling.oneShot_tv_le P.second target.val (RealEnvelope.reduce₂ e)
    · simp

noncomputable def nonzeroHandler (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) :
    QueryImpl Source.SigningBase (StateT State ProbComp) :=
  primitiveImpl.mapStateTBase (baseImpl .second true + nonzeroSign P x target)

omit [DecidableEq A₁] in
/-- Adaptive nonzero-sampling loss for arbitrary adversary outputs and the full
returned state. Every randomized final continuation inherits this TV bound. -/
theorem adaptive_nonzero_tv {V : Type} (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (oa : OracleComp Source.SigningBase V) (qs : Nat)
    (hqs : IsQueryBoundP oa Source.signQuery qs) (s : State) :
    letI : MeasurableSpace (V × State) := ⊤
    measureETVDist ((simulateQ (nonzeroHandler P x target) oa).run s)
      ((simulateQ (primitiveImpl.mapStateTBase
        (handler P x (target.val • P.second.generator))) oa).run s) ≤
      (qs : ℝ≥0∞) * (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (V × State) := ⊤
  apply OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    _ _ Source.signQuery (ε := (RealEnvelope.n₂ : ℝ≥0∞)⁻¹) _ _ oa hqs s
  · rintro (q | m) hq st
    · cases hq
    · exact sign_nonzero_tv P x target m st
  · rintro (q | m) hq st
    · rfl
    · exact (hq trivial).elim

end DualCurveSecurity.Source.Reduction.Second
