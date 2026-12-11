module

public import DualCurveSecurity.Flat.Games
public import DualCurveSecurity.Sampling

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Strong
open DCS OracleSpec OracleComp ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open scoped Classical in
noncomputable def fixedGame (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) (x : Secrets) :
    OracleComp Flat.Base Bool := do
  let pk := P.publicKey x
  let ((other, m, bs), log) ← (Flat.signature P).runWithSigningOracle pk x
    (adv.main pk (companionSecret side x))
  let v ← Flat.verify P (withCompanion side pk other) m bs
  pure ((decide (other ≠ honestCompanion side pk) || !SignatureAlg.signingLogContains log m bs) && v)

/-- Run the actual single-ROM strong K game with its two key samples exposed. -/
theorem advantage_fixed (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.advantage (Flat.strongCompanionExperiment P side adv) =
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let x₂ ← $ᵗ (Nonzero F₂)
         let b ← (simulateQ Flat.HashSpec.romImpl (fixedGame P side adv (x₁, x₂))).run' ∅}[b = true] := by
  have h : Flat.strongCompanionExperiment P side adv =
      (do let x ← (liftM Suite.sampleSecrets : OracleComp Flat.Base Secrets)
          fixedGame P side adv x) := by
    simp only [Flat.strongCompanionExperiment, Flat.signature, fixedGame, bind_assoc, pure_bind]
  rw [Flat.advantage, Flat.runtime, ProbCompRuntime.rom_evalDist]
  change 𝒟[(simulateQ Flat.HashSpec.romImpl _).run' ∅] {b | b = true} = _
  rw [← prEvent_eq_evalDist_of_discrete, h, simulateQ_bind, roSim.run'_liftM_bind]
  simp [Suite.sampleSecrets, prEvent_norm]

end DualCurveSecurity.Flat.Strong
