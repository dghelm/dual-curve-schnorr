module

public import DualCurveSecurity.SecondReduction
public import DualCurveSecurity.ManagedROM
public import DualCurveSecurity.SamplingLoss
public import DualCurveSecurity.SecondGrowth
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.ProgramLogic.Relational.SimulateQ

@[expose] public section
set_option linter.concreteInstances false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed MeasureTheory ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def afterSecond (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s₂ : F₂) (old : Bool) (h₁ h₂ : Challenge) : Run Envelope := do
  if old then
    modify fun s => { s with badSim := true }
    return none
  let ok ← program (combineInput P.encoding₁ P.encoding₂ (x₁.val • P.first.generator) y h₁ h₂) e m
  if ok then return some (Suite.envelope ⟨k₁.val + RealEnvelope.reduce₁ e * x₁.val, s₂, e⟩)
  else return none

/-- Shared continuation after the surviving commitment and response have been
chosen. This is the actual simulator's freshness check and programming step. -/
def signTail (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) : Run Envelope := do
  let k₁ ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  let p₁ := x₁.val • P.first.generator
  let r₁ := k₁.val • P.first.generator
  let b₂ := innerInput P.encoding₂ r₂ y m
  let before ← get
  let old := (before.second.lookup b₂).isSome
  let h₁ ← answerFirst (innerInput P.encoding₁ r₁ p₁ m)
  let h₂ ← answerSecond b₂
  afterSecond P x₁ y m e k₁ s₂ old h₁ h₂

def signDispatch (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (z : Option (A₂ × F₂)) : Run Envelope :=
  match z with
  | none => do modify fun s => { s with badSim := true }; pure none
  | some (r, s) => signTail P x₁ y m e r s

/-- Proof-only normalized hybrid: its surviving nonce is sampled nonzero.
The reduction itself continues to use the full response sampler in `sign`. -/
noncomputable def nonzeroSign (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) : Run Envelope := do
  if ¬ inDomain m then return none
  let e ← privateSample ($ᵗ Challenge)
  let k₂ ← privateSample ($ᵗ (Nonzero F₂))
  signDispatch P x₁ (x₂ • P.second.generator) m e
    (some (k₂.val • P.second.generator, k₂.val + RealEnvelope.reduce₂ e * x₂))

omit [DecidableEq A₁] in
theorem sign_factor (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) (s : State) :
    simulateQ primitiveImpl ((sign P x₁ y m).run s) =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← $ᵗ Challenge
        let z ← Sampling.oneShotSimulator P.second y (RealEnvelope.reduce₂ e)
        simulateQ primitiveImpl ((signDispatch P x₁ y m e z).run s)) := by
  by_cases hm : ¬ inDomain m
  · simp [sign, hm]
  · simp only [sign, hm, ↓reduceIte, StateT.run_bind, privateSample,
      simulateQ_bind, StateT.run_monadLift, bind_pure_comp,
      Sampling.oneShotSimulator, bind_map_left]
    congr 1
    funext e
    congr 1
    funext response
    by_cases hr : response • P.second.generator - RealEnvelope.reduce₂ e • y = 0
    · simp [Sampling.oneShotOutput, signDispatch, hr]
    · simp [Sampling.oneShotOutput, hr, signDispatch, signTail, afterSecond, privateSample]

omit [DecidableEq A₁] in
/-- The `1/n₂` sampling loss is preserved through the complete stateful signing
continuation, including identity abort and freshness/programming failures. No
successful-signature or fork-success conditioning is used. -/
theorem sign_nonzero_tv (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (s : State) :
    letI : MeasurableSpace (Envelope × State) := ⊤
    measureETVDist
      (simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s))
      (simulateQ primitiveImpl ((sign P x₁ (x₂ • P.second.generator) m).run s)) ≤
      (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let : MeasurableSpace Challenge := ⊤
  let : MeasurableSpace (Option (A₂ × F₂)) := ⊤
  rw [sign_factor]
  by_cases hm : ¬ inDomain m
  · simp [nonzeroSign, hm]
  · rw [ite_eq_right hm]
    have he : simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s) = (do
        let e ← $ᵗ Challenge
        let z ← (fun k : Nonzero F₂ => some
          (k.val • P.second.generator, k.val + RealEnvelope.reduce₂ e * x₂)) <$>
            ($ᵗ (Nonzero F₂))
        simulateQ primitiveImpl
          ((signDispatch P x₁ (x₂ • P.second.generator) m e z).run s)) := by
      simp [nonzeroSign, hm, StateT.run_bind, privateSample]
    rw [he]
    refine (measureETVDist_bind_bind_le_lintegral _ _ _
      Measurable.of_discrete Measurable.of_discrete (fun _ => (RealEnvelope.n₂ : ℝ≥0∞)⁻¹)
      (Filter.Eventually.of_forall (fun e => ?_))).trans (le_of_eq ?_)
    · refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
      simpa only [ZMod.card] using
        Sampling.oneShot_tv_le P.second x₂ (RealEnvelope.reduce₂ e)
    · simp

noncomputable def nonzeroHandler (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl SigningBase (StateT State ProbComp) :=
  primitiveImpl.mapStateTBase (baseImpl true + nonzeroSign P x₁ x₂)

omit [DecidableEq A₁] in
/-- The local sampling loss composes over the actual adaptive adversary.
This compares full returned states, so every randomized final continuation,
including verification and selection, inherits the same bound. -/
theorem adaptive_nonzero_tv (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (oa : OracleComp SigningBase (Message × Envelope)) (qs : Nat)
    (hqs : IsQueryBoundP oa signQuery qs) (s : State) :
    letI : MeasurableSpace ((Message × Envelope) × State) := ⊤
    measureETVDist ((simulateQ (nonzeroHandler P x₁ x₂) oa).run s)
      ((simulateQ (primitiveImpl.mapStateTBase
        (handler P x₁ (x₂ • P.second.generator))) oa).run s) ≤
      (qs : ℝ≥0∞) * (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace ((Message × Envelope) × State) := ⊤
  apply OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    _ _ signQuery (ε := (RealEnvelope.n₂ : ℝ≥0∞)⁻¹) _ _ oa hqs s
  · rintro (q | m) hq st
    · cases hq
    · exact sign_nonzero_tv P x₁ x₂ m st
  · rintro (q | m) hq st
    · rfl
    · exact (hq trivial).elim

end DualCurveSecurity.SecondReduction
