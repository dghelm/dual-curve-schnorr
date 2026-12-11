module

public import DualCurveSecurity.Domination
public import DualCurveSecurity.SamplingDomination

@[expose] public section
set_option linter.concreteInstances false
set_option maxRecDepth 2000
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₂]

/-- Uniform full responses put at most the normalized game's mass on every
complete off-failure outcome. The translated zero nonce immediately aborts,
so it contributes zero to this event. -/
theorem full_sign_off_fault_le_nonzero (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₁ (x₂ • P.second.generator) m).run s)}[
      Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s)}[Q z ∧ ¬ z.2.badSim] := by
  rw [sign_factor, nonzero_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp only [ite_eq_left hm]
    exact le_rfl
  · simp only [ite_eq_right hm]
    apply prEvent_bind_mono_of_forall_le
    intro e
    let c := RealEnvelope.reduce₂ e
    let cont := fun response : F₂ => simulateQ primitiveImpl
      ((signDispatch P x₁ (x₂ • P.second.generator) m e
        (Sampling.oneShotOutput P.second (x₂ • P.second.generator) c response)).run s)
    let event := fun z : Envelope × State => Q z ∧ ¬ z.2.badSim
    have ht : ((fun k : F₂ => k + c * x₂) <$> ($ᵗ F₂)) =ᵈ ($ᵗ F₂) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.addRight (c*x₂)).bijective
    have he := ht.bind_left cont
    have he' := EvalDistEq.prEvent_eq he event
    simp only [bind_map_left, prEvent_norm] at he'
    simp only [Sampling.oneShotSimulator, bind_map_left]
    change Pr{let response ← $ᵗ F₂; let z ← cont response}[event z] ≤ _
    rw [← he']
    refine (Sampling.full_nonzero_bind_le (fun k => cont (k + c*x₂)) event ?_).trans ?_
    · simp [cont, event, Sampling.oneShotOutput, mul_smul, signDispatch]
    · apply le_of_eq
      simp only [prEvent_norm]
      apply prEvent_bind_congr_of_forall
      intro k
      simp only [cont, Sampling.oneShotOutput, Component.reconstruct,
        ite_eq_right (P.second.smul_ne_zero k.property)]
      rfl

theorem full_sign_domination (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₁ (x₂ • P.second.generator) m).run s)}[
      Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((honestSign P x₁ x₂ m).run s)}[Q z] :=
  (full_sign_off_fault_le_nonzero P x₁ x₂ m s Q).trans (sign_domination P x₁ x₂ m s Q)

theorem full_session_domination (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl.DominatedUntilBad
      (primitiveImpl.mapStateTBase (sessionImpl P x₁ (x₂ • P.second.generator)))
      (primitiveImpl.mapStateTBase (honestSession P x₁ x₂)) id (fun _ => True)
      (fun s => s.badSim = true) := by
  rintro ((q | m) | q) s _ _ Q
  · change Pr{let z ← simulateQ primitiveImpl ((baseImpl true q).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((baseImpl true q).run s)}[Q z]
    exact prEvent_and_le_left _ _ _
  · exact full_sign_domination P x₁ x₂ m s Q
  · change Pr{let z ← simulateQ primitiveImpl ((baseImpl false q).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((baseImpl false q).run s)}[Q z]
    exact prEvent_and_le_left _ _ _

theorem full_session_fault_sticky (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (primitiveImpl.mapStateTBase (sessionImpl P x₁ y))
      (fun s => s.badSim = true) := by
  intro q s hs z hz
  have hraw : QueryImpl.PreservesInv (sessionImpl P x₁ y) (fun s => s.badSim = true) :=
    (full_handler_fault_sticky P x₁ y).add (base_fault false true)
  exact hraw q s hs z (support_simulateQ_subset primitiveImpl _ hz)

/-- Direct whole-interaction complement bound. The identity atom is charged
through full `badSim`, and no separate TV loss is added to this inequality. -/
theorem honest_le_full_or_fault {V : Type} (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (oa : OracleComp SessionSpec V) (s : State) (Q : V × State → Prop) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂)) oa).run s}[Q z] ≤
      Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase
        (sessionImpl P x₁ (x₂ • P.second.generator))) oa).run s}[Q z ∨ z.2.badSim] := by
  exact (full_session_domination P x₁ x₂).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (full_session_fault_sticky P x₁ _) oa s trivial Q

end DualCurveSecurity.SecondReduction
