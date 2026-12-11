module

public import DualCurveSecurity.FlatSource.Scheme

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp ENNReal

abbrev hashQuery : SigningBase.Domain → Prop
  | .inl (.inr _) => True
  | _ => False
abbrev signQuery : SigningBase.Domain → Prop
  | .inr _ => True
  | _ => False
instance : DecidablePred hashQuery := fun q => by
  rcases q with (n | b) | m <;> dsimp [hashQuery] <;> infer_instance
instance : DecidablePred signQuery := fun q => by
  rcases q with q | m <;> dsimp [signQuery] <;> infer_instance

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

abbrev EUFAdversary (P : Parameters A₁ A₂) := SignatureAlg.UnforgeableAdversary (signature P)

noncomputable def eufExperiment (P : Parameters A₁ A₂) (adv : EUFAdversary P) : OracleComp Base Bool :=
  SignatureAlg.unforgeableExperiment adv

structure LeakedAdversary (side : Survivor) where
  main : (A₁ × A₂) → CompanionScalar side → OracleComp SigningBase (Message × Envelope)

noncomputable def leakedExperiment (P : Parameters A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← (signature P).keygen
  let ((msg, sig), log) ← (signature P).runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← verify P pk msg sig
  return !log.wasQueried msg && verified

structure CompanionAdversary (side : Survivor) where
  main : (A₁ × A₂) → CompanionScalar side →
    OracleComp SigningBase (CompanionPoint A₁ A₂ side × Message × Envelope)

open scoped Classical in
noncomputable def companionExperiment (P : Parameters A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← (signature P).keygen
  let ((other, msg, sig), log) ← (signature P).runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← verify P (withCompanion side pk other) msg sig
  return (decide (other ≠ honestCompanion side pk) || !log.wasQueried msg) && verified

structure BrokenAdversary (side : Survivor) where
  main : (A₁ × A₂) → CompanionScalar side →
    OracleComp (SigningBase + DLSpec A₁ A₂ side)
      (CompanionPoint A₁ A₂ side × Message × Envelope)

noncomputable def brokenExperiment (P : Parameters A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool :=
  companionExperiment P side ⟨fun pk x =>
    simulateQ (SigningBase.passthrough + (fun p => pure (P.companionLog side p)))
      (adv.main pk x)⟩

noncomputable def advantage (experiment : OracleComp Base Bool) : ℝ≥0∞ :=
  runtime.evalDist experiment {true}


/-- Ordinary/relative DL experiments retain their existing nonzero-instance
semantics; they do not use the signature hash interface. -/
noncomputable abbrev dlExperiment (P : Parameters A₁ A₂) := P.dlExperiment
noncomputable abbrev relativeDLExperiment (P : Parameters A₁ A₂) := P.relativeDLExperiment

/-- Strong EUF uses the exact log of all returned byte-envelope pairs. -/
abbrev SUFAdversary (P : Parameters A₁ A₂) := SignatureAlg.StrongUnforgeableAdversary (signature P)
noncomputable def sufExperiment (P : Parameters A₁ A₂) (adv : SUFAdversary P) : OracleComp Base Bool :=
  SignatureAlg.strongUnforgeableExperiment adv

noncomputable def strongLeakedExperiment (P : Parameters A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← (signature P).keygen
  let ((msg, sig), log) ← (signature P).runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← verify P pk msg sig
  return !SignatureAlg.signingLogContains log msg sig && verified

open scoped Classical in
noncomputable def strongCompanionExperiment (P : Parameters A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← (signature P).keygen
  let ((other, msg, sig), log) ← (signature P).runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← verify P (withCompanion side pk other) msg sig
  return (decide (other ≠ honestCompanion side pk) ||
    !SignatureAlg.signingLogContains log msg sig) && verified

/-- The game interprets the companion service. A reduction forwards these requests
to its own service in the relative DL experiment. -/
noncomputable def strongBrokenExperiment (P : Parameters A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool :=
  strongCompanionExperiment P side ⟨fun pk x =>
    simulateQ (SigningBase.passthrough + (fun p => pure (P.companionLog side p))) (adv.main pk x)⟩

end DualCurveSecurity.FlatSource
