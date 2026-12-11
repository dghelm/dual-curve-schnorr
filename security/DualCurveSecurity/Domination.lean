module

public import DualCurveSecurity.Faults
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

noncomputable def honestRawHandler (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl SigningBase Run := baseImpl true + honestSign P x₁ x₂

noncomputable def nonzeroSession (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl SessionSpec Run := nonzeroRawHandler P x₁ x₂ + baseImpl false

noncomputable def honestSession (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl SessionSpec Run := honestRawHandler P x₁ x₂ + baseImpl false

/-- Normalized signing is dominated off its sticky simulation-failure flag by
the honest hoisted-challenge hybrid, with exact full-state comparison. -/
theorem session_domination (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl.DominatedUntilBad (primitiveImpl.mapStateTBase (nonzeroSession P x₁ x₂))
      (primitiveImpl.mapStateTBase (honestSession P x₁ x₂)) id (fun _ => True)
      (fun s => s.badSim = true) := by
  rintro ((q | m) | q) s _ _ Q
  · change Pr{let z ← simulateQ primitiveImpl ((baseImpl true q).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((baseImpl true q).run s)}[Q z]
    exact prEvent_and_le_left _ _ _
  · exact sign_domination P x₁ x₂ m s Q
  · change Pr{let z ← simulateQ primitiveImpl ((baseImpl false q).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((baseImpl false q).run s)}[Q z]
    exact prEvent_and_le_left _ _ _

theorem nonzero_session_fault_sticky (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl.PreservesInv (primitiveImpl.mapStateTBase (nonzeroSession P x₁ x₂))
      (fun s => s.badSim = true) := by
  intro q s hs z hz
  have hraw : QueryImpl.PreservesInv (nonzeroSession P x₁ x₂) (fun s => s.badSim = true) :=
    (nonzero_handler_fault_sticky P x₁ x₂).add (base_fault false true)
  exact hraw q s hs z (support_simulateQ_subset primitiveImpl _ hz)

/-- The complement inequality has honest success on the left and normalized
success-or-failure on the right. The invariant is True and remains valid when
failure occurs; the honest hybrid need not raise the failure flag. -/
theorem honest_le_nonzero_or_fault {V : Type} (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (oa : OracleComp SessionSpec V) (s : State) (Q : V × State → Prop) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂)) oa).run s}[Q z] ≤
      Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (nonzeroSession P x₁ x₂)) oa).run s}[
        Q z ∨ z.2.badSim] := by
  exact (session_domination P x₁ x₂).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (nonzero_session_fault_sticky P x₁ x₂) oa s trivial Q

end DualCurveSecurity.SecondReduction
