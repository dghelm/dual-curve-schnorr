module

public import DualCurveSecurity.Scheme

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity
open DCS OracleSpec OracleComp ENNReal

/-- The name is the surviving component; leaked/oracle material is its partner. -/
inductive Survivor where | first | second deriving DecidableEq
abbrev SurvivingScalar : Survivor → Type | .first => F₁ | .second => F₂
abbrev CompanionScalar : Survivor → Type | .first => F₂ | .second => F₁
abbrev SurvivingPoint (A₁ A₂ : Type) : Survivor → Type | .first => A₁ | .second => A₂
abbrev CompanionPoint (A₁ A₂ : Type) : Survivor → Type | .first => A₂ | .second => A₁

def companionSecret (side : Survivor) (x : Secrets) : CompanionScalar side :=
  match side with | .first => x.2.val | .second => x.1.val

def honestCompanion {A₁ A₂ : Type} (side : Survivor) (pk : A₁ × A₂) : CompanionPoint A₁ A₂ side :=
  match side with | .first => pk.2 | .second => pk.1

def withCompanion {A₁ A₂ : Type} (side : Survivor) (pk : A₁ × A₂)
    (p : CompanionPoint A₁ A₂ side) : A₁ × A₂ :=
  match side with | .first => (pk.1, p) | .second => (p, pk.2)

abbrev SignSpec := Message →ₒ Envelope
abbrev SigningBase := Base + SignSpec
abbrev DLSpec (A₁ A₂ : Type) (side : Survivor) :=
  CompanionPoint A₁ A₂ side →ₒ CompanionScalar side

section Games
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

namespace Suite

abbrev EUFAdversary (P : Suite A₁ A₂) := SignatureAlg.UnforgeableAdversary P.signature

noncomputable def eufExperiment (P : Suite A₁ A₂) (adv : P.EUFAdversary) : OracleComp Base Bool :=
  SignatureAlg.unforgeableExperiment adv

structure LeakedAdversary (side : Survivor) where
  main : (A₁ × A₂) → CompanionScalar side → OracleComp SigningBase (Message × Envelope)

noncomputable def leakedExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← P.signature.keygen
  let ((msg, sig), log) ← P.signature.runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← P.verify pk msg sig
  return !log.wasQueried msg && verified

structure CompanionAdversary (side : Survivor) where
  main : (A₁ × A₂) → CompanionScalar side →
    OracleComp SigningBase (CompanionPoint A₁ A₂ side × Message × Envelope)

open scoped Classical in
noncomputable def companionExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← P.signature.keygen
  let ((other, msg, sig), log) ← P.signature.runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← P.verify (withCompanion side pk other) msg sig
  return (decide (other ≠ honestCompanion side pk) || !log.wasQueried msg) && verified

/-- Ideal companion logarithm, defined on every group point, including identity.
It is an oracle capability, not an efficient discrete-log algorithm. -/
noncomputable def companionLog (P : Suite A₁ A₂) (side : Survivor) :
    CompanionPoint A₁ A₂ side → CompanionScalar side :=
  match side with
  | .first => (Equiv.ofBijective _ P.cyclic₂).symm
  | .second => (Equiv.ofBijective _ P.cyclic₁).symm

structure BrokenAdversary (side : Survivor) where
  main : (A₁ × A₂) → CompanionScalar side →
    OracleComp (SigningBase + DLSpec A₁ A₂ side)
      (CompanionPoint A₁ A₂ side × Message × Envelope)

noncomputable def brokenExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool :=
  P.companionExperiment side ⟨fun pk x =>
    simulateQ (SigningBase.passthrough + (fun p => pure (P.companionLog side p)))
      (adv.main pk x)⟩

noncomputable def advantage (experiment : OracleComp Base Bool) : ℝ≥0∞ :=
  runtime.evalDist experiment {true}

noncomputable def survivingKey (P : Suite A₁ A₂) (side : Survivor) :
    SurvivingScalar side → SurvivingPoint A₁ A₂ side :=
  match side with
  | .first => fun x => x • P.first.generator
  | .second => fun x => x • P.second.generator

noncomputable def dlExperiment (P : Suite A₁ A₂) (side : Survivor)
    (solve : SurvivingPoint A₁ A₂ side → ProbComp (SurvivingScalar side)) : ProbComp Bool :=
  match side, solve with
  | .first, solve => do
      let x ← $ᵗ (Nonzero F₁)
      let y ← solve (x.val • P.first.generator)
      pure (decide (y = x.val))
  | .second, solve => do
      let x ← $ᵗ (Nonzero F₂)
      let y ← solve (x.val • P.second.generator)
      pure (decide (y = x.val))

/-- The relativized solver really has a companion-DL query interface. The
experiment handles it using the same total ideal logarithm as game B_j. -/
noncomputable def relativeDLExperiment (P : Suite A₁ A₂) (side : Survivor)
    (solve : SurvivingPoint A₁ A₂ side →
      OracleComp (unifSpec + DLSpec A₁ A₂ side) (SurvivingScalar side)) : ProbComp Bool :=
  P.dlExperiment side (fun p =>
    simulateQ (unifSpec.passthrough + (fun q => pure (P.companionLog side q))) (solve p))

end Suite
end Games
end DualCurveSecurity
