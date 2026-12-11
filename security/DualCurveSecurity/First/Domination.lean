module

public import DualCurveSecurity.First.Faults
public import DualCurveSecurity.First.Session
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

noncomputable def honestRawHandler (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) :
    QueryImpl SigningBase Run := baseImpl true + honestSign P x₂ x₁
noncomputable def honestSession (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) :
    QueryImpl SessionSpec Run := honestRawHandler P x₂ x₁ + baseImpl false

end DualCurveSecurity.FirstReduction
