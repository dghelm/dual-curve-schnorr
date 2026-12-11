module

public import DualCurveSecurity.Flat.Reduction.Second.Domination
public import DualCurveSecurity.SamplingDomination

@[expose] public section
set_option linter.concreteInstances false
set_option maxRecDepth 2000
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₂]

theorem full_sign_off_fault_le_nonzero (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x (target.val • P.second.generator) m).run s)}[
      Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x target m).run s)}[Q z ∧ ¬ z.2.badSim] := by
  rw [sign_factor P x _ (P.second.smul_ne_zero target.property), nonzero_sign_factor]
  by_cases hm : ¬ Flat.inDomain m
  · simp only [ite_eq_left hm]
    exact le_rfl
  · simp only [ite_eq_right hm]
    apply prEvent_bind_mono_of_forall_le
    intro e
    let c := RealEnvelope.reduce₂ e
    let cont := fun response : F₂ => simulateQ primitiveImpl
      ((signDispatch P x (target.val • P.second.generator) m e
        (Sampling.oneShotOutput P.second (target.val • P.second.generator) c response)).run s)
    let event := fun z : Envelope × State => Q z ∧ ¬ z.2.badSim
    have ht : ((fun k : F₂ => k + c * target.val) <$> ($ᵗ F₂)) =ᵈ ($ᵗ F₂) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.addRight (c*target.val)).bijective
    have he := ht.bind_left cont
    have he' := EvalDistEq.prEvent_eq he event
    simp only [bind_map_left, prEvent_norm] at he'
    simp only [Sampling.oneShotSimulator, bind_map_left]
    change Pr{let response ← $ᵗ F₂; let z ← cont response}[event z] ≤ _
    rw [← he']
    refine (Sampling.full_nonzero_bind_le (fun k => cont (k + c*target.val)) event ?_).trans ?_
    · simp [cont, event, Sampling.oneShotOutput, mul_smul, signDispatch, Source.Reduction.fail_run]
    · apply le_of_eq
      simp only [prEvent_norm]
      apply prEvent_bind_congr_of_forall
      intro k
      simp only [cont, Sampling.oneShotOutput, Component.reconstruct,
        ite_eq_right (P.second.smul_ne_zero k.property)]
      rfl

theorem full_sign_domination (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x (target.val • P.second.generator) m).run s)}[
      Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((honestSign P x target m).run s)}[Q z] :=
  (full_sign_off_fault_le_nonzero P x target m s Q).trans (sign_domination P x target m s Q)


end DualCurveSecurity.Flat.Reduction.Second
