module

public import DualCurveSecurity.Source.Reduction.LoggedSession
public import DualCurveSecurity.Source.Reduction.Error
public import DualCurveSecurity.Sampling

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Strong
open DCS OracleSpec OracleComp Reduction ENNReal MeasureTheory

/-- A strong win under the actual key and returned signing log. -/
def success {A : Type} (honest : A) (z : SessionResult A × State) : Prop :=
  z.1.2 = true ∧ (z.1.1.1 ≠ honest ∨
    SignatureAlg.signingLogContains z.2.replyLog z.1.1.2.1 z.1.1.2.2 = false)

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open scoped Classical in
noncomputable def fixedGame (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) (x : Secrets) :
    OracleComp Source.Base Bool := do
  let pk := P.publicKey x
  let ((other, m, bs), log) ← (Source.signature P).runWithSigningOracle pk x
    (adv.main pk (companionSecret side x))
  let v ← Source.verify P (withCompanion side pk other) m bs
  pure ((decide (other ≠ honestCompanion side pk) || !SignatureAlg.signingLogContains log m bs) && v)

/-- Run the actual single-ROM strong K game with its two key samples exposed. -/
theorem advantage_fixed (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Source.advantage (Source.strongCompanionExperiment P side adv) =
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let x₂ ← $ᵗ (Nonzero F₂)
         let b ← (simulateQ Source.HashSpec.romImpl (fixedGame P side adv (x₁, x₂))).run' ∅}[b = true] := by
  have h : Source.strongCompanionExperiment P side adv =
      (do let x ← (liftM Suite.sampleSecrets : OracleComp Source.Base Secrets)
          fixedGame P side adv x) := by
    simp only [Source.strongCompanionExperiment, Source.signature, fixedGame, bind_assoc, pure_bind]
  rw [Source.advantage, Source.runtime, ProbCompRuntime.rom_evalDist]
  change 𝒟[(simulateQ Source.HashSpec.romImpl _).run' ∅] {b | b = true} = _
  rw [← prEvent_eq_evalDist_of_discrete, h, simulateQ_bind, roSim.run'_liftM_bind]
  simp [Suite.sampleSecrets, prEvent_norm]

end DualCurveSecurity.Source.Strong
