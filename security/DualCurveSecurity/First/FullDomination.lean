module

public import DualCurveSecurity.First.Domination
public import DualCurveSecurity.SamplingDomination

@[expose] public section
set_option linter.concreteInstances false
set_option maxRecDepth 2000
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₁]

/-- Uniform full responses put at most the normalized game's mass on every
complete off-failure outcome. The translated zero nonce immediately aborts,
so it contributes zero to this event. -/
theorem full_sign_off_fault_le_nonzero (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₂ (x₁ • P.first.generator) m).run s)}[
      Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x₂ x₁ m).run s)}[Q z ∧ ¬ z.2.badSim] := by
  rw [sign_factor, nonzero_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp only [ite_eq_left hm]
    exact le_rfl
  · simp only [ite_eq_right hm]
    apply prEvent_bind_mono_of_forall_le
    intro e
    let c := RealEnvelope.reduce₁ e
    let cont := fun response : F₁ => simulateQ primitiveImpl
      ((signDispatch P x₂ (x₁ • P.first.generator) m e
        (Sampling.oneShotOutput P.first (x₁ • P.first.generator) c response)).run s)
    let event := fun z : Envelope × State => Q z ∧ ¬ z.2.badSim
    have ht : ((fun k : F₁ => k + c * x₁) <$> ($ᵗ F₁)) =ᵈ ($ᵗ F₁) :=
      SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.addRight (c*x₁)).bijective
    have he := ht.bind_left cont
    have he' := EvalDistEq.prEvent_eq he event
    simp only [bind_map_left, prEvent_norm] at he'
    simp only [Sampling.oneShotSimulator, bind_map_left]
    change Pr{let response ← $ᵗ F₁; let z ← cont response}[event z] ≤ _
    rw [← he']
    refine (Sampling.full_nonzero_bind_le (fun k => cont (k + c*x₁)) event ?_).trans ?_
    · simp [cont, event, Sampling.oneShotOutput, mul_smul, signDispatch]
    · apply le_of_eq
      simp only [prEvent_norm]
      apply prEvent_bind_congr_of_forall
      intro k
      simp only [cont, Sampling.oneShotOutput, Component.reconstruct,
        ite_eq_right (P.first.smul_ne_zero k.property)]
      rfl

theorem full_sign_domination (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x₂ (x₁ • P.first.generator) m).run s)}[
      Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((honestSign P x₂ x₁ m).run s)}[Q z] :=
  (full_sign_off_fault_le_nonzero P x₂ x₁ m s Q).trans (sign_domination P x₂ x₁ m s Q)

theorem full_session_domination (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) :
    QueryImpl.DominatedUntilBad
      (primitiveImpl.mapStateTBase (sessionImpl P x₂ (x₁ • P.first.generator)))
      (primitiveImpl.mapStateTBase (honestSession P x₂ x₁)) id (fun _ => True)
      (fun s => s.badSim = true) := by
  rintro ((q | m) | q) s _ _ Q
  · change Pr{let z ← simulateQ primitiveImpl ((baseImpl true q).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((baseImpl true q).run s)}[Q z]
    exact prEvent_and_le_left _ _ _
  · exact full_sign_domination P x₂ x₁ m s Q
  · change Pr{let z ← simulateQ primitiveImpl ((baseImpl false q).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((baseImpl false q).run s)}[Q z]
    exact prEvent_and_le_left _ _ _

theorem full_session_fault_sticky (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) :
    QueryImpl.PreservesInv (primitiveImpl.mapStateTBase (sessionImpl P x₂ y))
      (fun s => s.badSim = true) := by
  intro q s hs z hz
  have hraw : QueryImpl.PreservesInv (sessionImpl P x₂ y) (fun s => s.badSim = true) :=
    (full_handler_fault_sticky P x₂ y).add (base_fault false true)
  exact hraw q s hs z (support_simulateQ_subset primitiveImpl _ hz)

/-- Direct whole-interaction complement bound. The identity atom is charged
through full `badSim`, and no separate TV loss is added to this inequality. -/
theorem honest_le_full_or_fault {V : Type} (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (oa : OracleComp SessionSpec V) (s : State) (Q : V × State → Prop) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁)) oa).run s}[Q z] ≤
      Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase
        (sessionImpl P x₂ (x₁ • P.first.generator))) oa).run s}[Q z ∨ z.2.badSim] := by
  exact (full_session_domination P x₂ x₁).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (full_session_fault_sticky P x₂ _) oa s trivial Q

end DualCurveSecurity.FirstReduction
