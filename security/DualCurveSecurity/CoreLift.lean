module

public import DualCurveSecurity.Adapter

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity
open DCS OracleSpec OracleComp ENNReal

/-- A total completion for the three observed cells of one protocol operation.
Its arbitrary off-trace value has no effect: `signature_fixedWorld` independently
checks interpretation against every total oracle assignment. This completion is
used only to lift the core's pure algorithms after their exact queries, never
as the runtime's random-oracle implementation. -/
def observedWorld (a b c : Bytes) (u v e : Challenge) : HashWorld where
  inner₁ := Function.update (fun _ => challengeEquiv.symm 0) a u
  inner₂ := Function.update (fun _ => challengeEquiv.symm 0) b v
  combine := Function.update (fun _ => challengeEquiv.symm 0) c e

namespace Suite
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def coreLiftSignWithNonces (P : Suite A₁ A₂) (x : Secrets) (k : Nonces)
    (m : Message) : OracleComp Base Bytes := do
  let pk := P.publicKey x
  let r := P.publicKey k
  let a := innerInput P.encoding₁ r.1 pk.1 m
  let b := innerInput P.encoding₂ r.2 pk.2 m
  let u ← query₁ a
  let v ← query₂ b
  let c := combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 u v
  let e ← queryC c
  pure (envelope ((P.core (observedWorld a b c u v e)).sign
    x.1.val k.1.val x.2.val k.2.val m.1 m.2))

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem coreLiftSignWithNonces_eq (P : Suite A₁ A₂) (x : Secrets) (k : Nonces) (m : Message) :
    P.coreLiftSignWithNonces x k m = P.signWithNonces x k m := by
  simp only [coreLiftSignWithNonces, signWithNonces, oracleTranscript, bind_assoc]
  apply bind_congr
  intro u
  apply bind_congr
  intro v
  apply bind_congr
  intro e
  simp [envelope, core, Construction.sign, functionalTranscript,
    observedWorld, publicKey, response]

def coreLiftVerify (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    OracleComp Base Bool :=
  match bs with
  | none => pure false
  | some bytes => match decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | .error _ => pure false
    | .ok sig => if P.earlyValid pk m sig then do
        let r := P.reconstructed pk sig
        let a := innerInput P.encoding₁ r.1 pk.1 m
        let b := innerInput P.encoding₂ r.2 pk.2 m
        let u ← query₁ a
        let v ← query₂ b
        let c := combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 u v
        let e ← queryC c
        pure (decide (verifyBytes (P.core (observedWorld a b c u v e))
          RealEnvelope.codec₁ RealEnvelope.codec₂ pk.1 pk.2 m.1 m.2 bytes = .ok ()))
      else pure false

theorem coreLiftVerify_eq (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    P.coreLiftVerify pk m bs = P.verify pk m bs := by
  cases bs with
  | none => rfl
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error er => simp [coreLiftVerify, verify, hd]
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig
      · simp only [coreLiftVerify, verify, hd, hv, ↓reduceIte, oracleTranscript, bind_assoc]
        apply bind_congr
        intro u
        apply bind_congr
        intro v
        apply bind_congr
        intro e
        rw [P.core_verify_accept]
        simp [hd, hv, functionalTranscript, observedWorld]
      · simp [coreLiftVerify, verify, hd, hv]

noncomputable def coreLiftSignature (P : Suite A₁ A₂) :
    SignatureAlg (OracleComp Base) Message (A₁ × A₂) Secrets Envelope where
  keygen := P.signature.keygen
  sign _pk x m := if inDomain m then do
    let k ← (liftM sampleSecrets : OracleComp Base Nonces)
    some <$> P.coreLiftSignWithNonces x k m
    else pure none
  verify := P.coreLiftVerify

/-- Effect-level equality: the same sampling, the same actual oracle queries
and outputs, for every adversary and runtime. It is stronger than merely
matching a fixed-world success probability. -/
theorem coreLiftSignature_eq (P : Suite A₁ A₂) : P.coreLiftSignature = P.signature := by
  apply SignatureAlg.ext
  · rfl
  · funext pk x m
    simp [coreLiftSignature, signature, sign, coreLiftSignWithNonces_eq]
  · funext pk m bs
    exact P.coreLiftVerify_eq pk m bs

theorem coreLift_game_eq (P : Suite A₁ A₂)
    (game : SignatureAlg (OracleComp Base) Message (A₁ × A₂) Secrets Envelope → OracleComp Base Bool) :
    game P.coreLiftSignature = game P.signature := congrArg game P.coreLiftSignature_eq

theorem coreLift_game_probability (P : Suite A₁ A₂)
    (game : SignatureAlg (OracleComp Base) Message (A₁ × A₂) Secrets Envelope → OracleComp Base Bool) :
    runtime.evalDist (game P.coreLiftSignature) {true} =
      runtime.evalDist (game P.signature) {true} := by rw [P.coreLiftSignature_eq]

end Suite
end DualCurveSecurity
