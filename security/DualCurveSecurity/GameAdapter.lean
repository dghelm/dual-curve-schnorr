module

public import DualCurveSecurity.Completeness
public import DualCurveSecurity.Accounting
public import DualCurveSecurity.Encoding

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Suite
open DCS OracleSpec OracleComp ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def coreEUFExperiment (P : Suite A₁ A₂) (adv : P.EUFAdversary) : OracleComp Base Bool :=
  SignatureAlg.unforgeableExperiment (sigAlg := P.coreLiftSignature) ⟨adv.main⟩

theorem euf_adapter (P : Suite A₁ A₂) (adv : P.EUFAdversary) :
    P.coreEUFExperiment adv = P.eufExperiment adv := by
  unfold coreEUFExperiment
  rw [P.coreLiftSignature_eq]
  rfl

noncomputable def coreLeakedExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← P.coreLiftSignature.keygen
  let ((msg, sig), log) ← P.coreLiftSignature.runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← P.coreLiftSignature.verify pk msg sig
  return !log.wasQueried msg && verified

theorem leaked_adapter (P : Suite A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    P.coreLeakedExperiment side adv = P.leakedExperiment side adv := by
  unfold coreLeakedExperiment
  rw [P.coreLiftSignature_eq]
  rfl

open scoped Classical in
noncomputable def coreCompanionExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool := do
  let (pk, sk) ← P.coreLiftSignature.keygen
  let ((other, msg, sig), log) ← P.coreLiftSignature.runWithSigningOracle pk sk
    (adv.main pk (companionSecret side sk))
  let verified ← P.coreLiftSignature.verify (withCompanion side pk other) msg sig
  return (decide (other ≠ honestCompanion side pk) || !log.wasQueried msg) && verified

theorem companion_adapter (P : Suite A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    P.coreCompanionExperiment side adv = P.companionExperiment side adv := by
  unfold coreCompanionExperiment
  rw [P.coreLiftSignature_eq]
  rfl

noncomputable def coreBrokenExperiment (P : Suite A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) : OracleComp Base Bool :=
  P.coreCompanionExperiment side ⟨fun pk x =>
    simulateQ (SigningBase.passthrough + (fun p => pure (P.companionLog side p)))
      (adv.main pk x)⟩

theorem broken_adapter (P : Suite A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    P.coreBrokenExperiment side adv = P.brokenExperiment side adv := by
  exact P.companion_adapter side _

/-- Explicit probability preservation in all four games, under the actual
empty-cache three-oracle runtime, including adaptive queries and final Verify. -/
theorem all_games_probability (P : Suite A₁ A₂) (side : Survivor)
    (e : P.EUFAdversary)
    (l : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side)
    (k : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side)
    (b : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    runtime.evalDist (P.coreEUFExperiment e) {true} = runtime.evalDist (P.eufExperiment e) {true} ∧
    runtime.evalDist (P.coreLeakedExperiment side l) {true} = runtime.evalDist (P.leakedExperiment side l) {true} ∧
    runtime.evalDist (P.coreCompanionExperiment side k) {true} = runtime.evalDist (P.companionExperiment side k) {true} ∧
    runtime.evalDist (P.coreBrokenExperiment side b) {true} = runtime.evalDist (P.brokenExperiment side b) {true} := by
  rw [P.euf_adapter, P.leaked_adapter, P.companion_adapter, P.broken_adapter]
  exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem companionLog_first_sound (P : Suite A₁ A₂) (p : A₂) :
    P.companionLog .first p • P.second.generator = p :=
  (Equiv.ofBijective _ P.cyclic₂).apply_symm_apply p

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem companionLog_second_sound (P : Suite A₁ A₂) (p : A₁) :
    P.companionLog .second p • P.first.generator = p :=
  (Equiv.ofBijective _ P.cyclic₁).apply_symm_apply p

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem companionLog_zero (P : Suite A₁ A₂) :
    P.companionLog .first (0 : A₂) = 0 ∧ P.companionLog .second (0 : A₁) = 0 :=
  ⟨P.second.faithful _ (P.companionLog_first_sound 0),
   P.first.faithful _ (P.companionLog_second_sound 0)⟩

end DualCurveSecurity.Suite
