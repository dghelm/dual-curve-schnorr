module

public import DualCurveSecurity.Games
public import DualCurveSecurity.GameAdapter

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong
open DCS OracleComp OracleSpec

@[simp] theorem with_honestCompanion {A₁ A₂ : Type} (side : Survivor) (pk : A₁ × A₂) :
    withCompanion side pk (honestCompanion side pk) = pk := by
  cases side <;> rfl


variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- SUF-L: the exact message/context and returned-envelope pair must be new.
The log includes all signing replies, including failed `none` replies. -/
noncomputable def leakedExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← P.signature.keygen
  let ((msg, sig), log) ← P.signature.runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← P.verify pk msg sig
  return !SignatureAlg.signingLogContains log msg sig && verified

open scoped Classical in
/-- SUF-K retains the changed-key branch even for a previously returned pair.
Sign always uses the honest pair; Verify uses the returned companion. -/
noncomputable def companionExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← P.signature.keygen
  let ((other, msg, sig), log) ← P.signature.runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← P.verify (withCompanion side pk other) msg sig
  return (decide (other ≠ honestCompanion side pk) ||
    !SignatureAlg.signingLogContains log msg sig) && verified

/-- SUF-B has the same explicit companion-DL interface and ideal game handler
as B. Reductions for this game must target relativeDLExperiment. -/
noncomputable def brokenExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool :=
  companionExperiment P side ⟨fun pk x =>
    simulateQ (SigningBase.passthrough + (fun p => pure (P.companionLog side p)))
      (adv.main pk x)⟩

/-- Restricting SUF-K to the honest returned companion gives SUF-L. -/
def honestCompanionAdversary (side : Survivor)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side where
  main pk x := (fun r => (honestCompanion side pk, r)) <$> adv.main pk x


theorem leaked_eq_companion (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    leakedExperiment P side adv = companionExperiment P side (honestCompanionAdversary side adv) := by
  unfold leakedExperiment companionExperiment honestCompanionAdversary
  simp [SignatureAlg.runWithSigningOracle, with_honestCompanion, WriterT.run_map,
    bind_map_left]

end DualCurveSecurity.Strong
