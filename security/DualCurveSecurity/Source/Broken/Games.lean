module

public import DualCurveSecurity.Source.Games
public import DualCurveSecurity.Broken.Forwarding

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Broken
open DCS OracleComp OracleSpec
open DualCurveSecurity.Broken (resolve)

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Interpretation by the experiment, shared by EUF and SUF. -/
noncomputable def resolvedAdversary (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side :=
  ⟨fun pk x => resolve (P.companionLog side) (adv.main pk x)⟩

theorem broken_eq_companion (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Source.brokenExperiment P side adv =
      Source.companionExperiment P side (resolvedAdversary P side adv) := rfl

theorem strongBroken_eq_companion (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Source.strongBrokenExperiment P side adv =
      Source.strongCompanionExperiment P side (resolvedAdversary P side adv) := rfl

end DualCurveSecurity.Source.Broken
