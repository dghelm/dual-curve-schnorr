module

public import DualCurveSecurity.Source.Strong.Leaked

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Output the honest companion without changing adversary queries or bytes. -/
abbrev honestCompanionAdversary := @Source.Strong.honestAdversary

/-- Ordinary VSRC L is the honest-companion restriction of K. -/
theorem leaked_eq_companion (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Source.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Source.leakedExperiment P side adv =
      Source.companionExperiment P side (Source.Strong.honestAdversary side adv) := by
  unfold Source.leakedExperiment Source.companionExperiment Source.Strong.honestAdversary
  simp [SignatureAlg.runWithSigningOracle, DualCurveSecurity.Strong.with_honestCompanion,
    WriterT.run_map, bind_map_left]

end DualCurveSecurity.Source.Reduction
