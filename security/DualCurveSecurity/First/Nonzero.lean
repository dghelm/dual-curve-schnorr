module

public import DualCurveSecurity.First.Reduction
public import DualCurveSecurity.First.ManagedROM
public import DualCurveSecurity.SamplingLoss
public import DualCurveSecurity.First.Growth
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.ProgramLogic.Relational.SimulateQ

@[expose] public section
set_option linter.concreteInstances false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged MeasureTheory ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

def afterFirst (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (s₁ : F₁) (old : Bool) (h₂ h₁ : Challenge) : Run Envelope := do
  if old then
    modify fun s => { s with badSim := true }
    return none
  let ok ← program (P.combineForFirst (x₂.val • P.second.generator) y h₂ h₁) e m
  if ok then return some (Suite.envelopeForFirst (k₂.val + RealEnvelope.reduce₂ e * x₂.val) (s₁) (e))
  else return none

/-- Shared continuation after the surviving commitment and response have been
chosen. This is the actual simulator's freshness check and programming step. -/
def signTail (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) : Run Envelope := do
  let k₂ ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let p₂ := x₂.val • P.second.generator
  let r₂ := k₂.val • P.second.generator
  let b₁ := innerInput P.encoding₁ r₁ y m
  let before ← get
  let old := (before.first.lookup b₁).isSome
  let h₂ ← answerSecond (innerInput P.encoding₂ r₂ p₂ m)
  let h₁ ← answerFirst b₁
  afterFirst P x₂ y m e k₂ s₁ old h₂ h₁

def signDispatch (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (z : Option (A₁ × F₁)) : Run Envelope :=
  match z with
  | none => do modify fun s => { s with badSim := true }; pure none
  | some (r, s) => signTail P x₂ y m e r s

/-- Proof-only normalized hybrid: its surviving nonce is sampled nonzero.
The reduction itself continues to use the full response sampler in `sign`. -/
noncomputable def nonzeroSign (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) : Run Envelope := do
  if ¬ inDomain m then return none
  let e ← privateSample ($ᵗ Challenge)
  let k₁ ← privateSample ($ᵗ (Nonzero F₁))
  signDispatch P x₂ (x₁ • P.first.generator) m e
    (some (k₁.val • P.first.generator, k₁.val + RealEnvelope.reduce₁ e * x₁))

omit [DecidableEq A₂] in
theorem sign_factor (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) (s : State) :
    simulateQ primitiveImpl ((sign P x₂ y m).run s) =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← $ᵗ Challenge
        let z ← Sampling.oneShotSimulator P.first y (RealEnvelope.reduce₁ e)
        simulateQ primitiveImpl ((signDispatch P x₂ y m e z).run s)) := by
  by_cases hm : ¬ inDomain m
  · simp [sign, hm]
  · simp only [sign, hm, ↓reduceIte, StateT.run_bind, privateSample,
      simulateQ_bind, StateT.run_monadLift, bind_pure_comp,
      Sampling.oneShotSimulator, bind_map_left]
    congr 1
    funext e
    congr 1
    funext response
    by_cases hr : response • P.first.generator - RealEnvelope.reduce₁ e • y = 0
    · simp [Sampling.oneShotOutput, signDispatch, hr]
    · simp [Sampling.oneShotOutput, hr, signDispatch, signTail, afterFirst, privateSample, Suite.combineForFirst, Suite.envelopeForFirst]

omit [DecidableEq A₂] in
/-- The `1/n₁` sampling loss is preserved through the complete stateful signing
continuation, including identity abort and freshness/programming failures. No
successful-signature or fork-success conditioning is used. -/
theorem sign_nonzero_tv (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (s : State) :
    letI : MeasurableSpace (Envelope × State) := ⊤
    measureETVDist
      (simulateQ primitiveImpl ((nonzeroSign P x₂ x₁ m).run s))
      (simulateQ primitiveImpl ((sign P x₂ (x₁ • P.first.generator) m).run s)) ≤
      (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let : MeasurableSpace Challenge := ⊤
  let : MeasurableSpace (Option (A₁ × F₁)) := ⊤
  rw [sign_factor]
  by_cases hm : ¬ inDomain m
  · simp [nonzeroSign, hm]
  · rw [ite_eq_right hm]
    have he : simulateQ primitiveImpl ((nonzeroSign P x₂ x₁ m).run s) = (do
        let e ← $ᵗ Challenge
        let z ← (fun k : Nonzero F₁ => some
          (k.val • P.first.generator, k.val + RealEnvelope.reduce₁ e * x₁)) <$>
            ($ᵗ (Nonzero F₁))
        simulateQ primitiveImpl
          ((signDispatch P x₂ (x₁ • P.first.generator) m e z).run s)) := by
      simp [nonzeroSign, hm, StateT.run_bind, privateSample]
    rw [he]
    refine (measureETVDist_bind_bind_le_lintegral _ _ _
      Measurable.of_discrete Measurable.of_discrete (fun _ => (RealEnvelope.n₁ : ℝ≥0∞)⁻¹)
      (Filter.Eventually.of_forall (fun e => ?_))).trans (le_of_eq ?_)
    · refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
      simpa only [ZMod.card] using
        Sampling.oneShot_tv_le P.first x₁ (RealEnvelope.reduce₁ e)
    · simp

noncomputable def nonzeroHandler (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) :
    QueryImpl SigningBase (StateT State ProbComp) :=
  primitiveImpl.mapStateTBase (baseImpl true + nonzeroSign P x₂ x₁)

omit [DecidableEq A₂] in
/-- The local sampling loss composes over the actual adaptive adversary.
This compares full returned states, so every randomized final continuation,
including verification and selection, inherits the same bound. -/
theorem adaptive_nonzero_tv (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (oa : OracleComp SigningBase (Message × Envelope)) (qs : Nat)
    (hqs : IsQueryBoundP oa signQuery qs) (s : State) :
    letI : MeasurableSpace ((Message × Envelope) × State) := ⊤
    measureETVDist ((simulateQ (nonzeroHandler P x₂ x₁) oa).run s)
      ((simulateQ (primitiveImpl.mapStateTBase
        (handler P x₂ (x₁ • P.first.generator))) oa).run s) ≤
      (qs : ℝ≥0∞) * (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace ((Message × Envelope) × State) := ⊤
  apply OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    _ _ signQuery (ε := (RealEnvelope.n₁ : ℝ≥0∞)⁻¹) _ _ oa hqs s
  · rintro (q | m) hq st
    · cases hq
    · exact sign_nonzero_tv P x₂ x₁ m st
  · rintro (q | m) hq st
    · rfl
    · exact (hq trivial).elim

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem nonzero_sign_factor (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message) (s : State) :
    simulateQ primitiveImpl ((nonzeroSign P x₂ x₁ m).run s) =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← $ᵗ Challenge
        let k ← $ᵗ (Nonzero F₁)
        simulateQ primitiveImpl ((signDispatch P x₂ (x₁ • P.first.generator) m e
          (some (k.val • P.first.generator, k.val + RealEnvelope.reduce₁ e * x₁))).run s)) := by
  by_cases hm : ¬ inDomain m <;> simp [nonzeroSign, hm, StateT.run_bind, privateSample]

end DualCurveSecurity.FirstReduction
