module

public import DualCurveSecurity.Flat.Games
public import DualCurveSecurity.Strong.Games

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Output the honest companion without changing adversary queries or bytes. -/
def honestCompanionAdversary (side : Survivor)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side where
  main pk x := (fun r => (honestCompanion side pk, r)) <$> adv.main pk x

/-- Ordinary VFLAT L is the honest-companion restriction of K. -/
theorem leaked_eq_companion (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.leakedExperiment P side adv =
      Flat.companionExperiment P side (honestCompanionAdversary side adv) := by
  unfold Flat.leakedExperiment Flat.companionExperiment honestCompanionAdversary
  simp [SignatureAlg.runWithSigningOracle, DualCurveSecurity.Strong.with_honestCompanion,
    WriterT.run_map, bind_map_left]

end DualCurveSecurity.Flat.Reduction
