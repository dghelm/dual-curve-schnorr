module

public import DualCurveSecurity.Flat.Games
public import DualCurveSecurity.Strong.Games

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Strong
open DCS OracleComp OracleSpec

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def honestAdversary (side : Survivor)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side where
  main pk x := (fun r => (honestCompanion side pk, r)) <$> adv.main pk x

/-- The full VFLAT strong L game is the strong K game restricted to the original
companion. The single shared hash and the actual signing replies are preserved. -/
theorem leaked_eq_companion (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.strongLeakedExperiment P side adv =
      Flat.strongCompanionExperiment P side (honestAdversary side adv) := by
  unfold Flat.strongLeakedExperiment Flat.strongCompanionExperiment honestAdversary
  simp [SignatureAlg.runWithSigningOracle, DualCurveSecurity.Strong.with_honestCompanion,
    WriterT.run_map, bind_map_left]

/-- A public-key-only adversary is a leaked-key adversary that ignores the
extra scalar. It makes the same queries and returns the same candidate. -/
def ignoreLeak (P : Parameters A₁ A₂) (side : Survivor) (adv : Flat.SUFAdversary P) :
    Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side :=
  ⟨fun pk _ => adv.main pk⟩

theorem suf_eq_leaked (P : Parameters A₁ A₂) (side : Survivor) (adv : Flat.SUFAdversary P) :
    Flat.sufExperiment P adv = Flat.strongLeakedExperiment P side (ignoreLeak P side adv) := by
  unfold Flat.sufExperiment SignatureAlg.strongUnforgeableExperiment Flat.strongLeakedExperiment
  simp only [ignoreLeak, Flat.signature, SignatureAlg.signingLogContains]
  congr! 8
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp

end DualCurveSecurity.Flat.Strong
