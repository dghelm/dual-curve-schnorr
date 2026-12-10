module

public import DualCurveSecurity.Games

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity
open DCS OracleSpec OracleComp ENNReal

def evalWorld (H : HashWorld) : QueryImpl Base ProbComp := unifFwdAnswerImpl H.queryImpl

@[simp] theorem evalWorld_query₁ (H : HashWorld) (b : Bytes) :
    simulateQ (evalWorld H) (query₁ b) = pure (H.inner₁ b) := by
  simp [evalWorld, query₁, unifFwdAnswerImpl, HashWorld.queryImpl, HasQuery.query]
  rfl
@[simp] theorem evalWorld_query₂ (H : HashWorld) (b : Bytes) :
    simulateQ (evalWorld H) (query₂ b) = pure (H.inner₂ b) := by
  simp [evalWorld, query₂, unifFwdAnswerImpl, HashWorld.queryImpl, HasQuery.query]
  rfl
@[simp] theorem evalWorld_queryC (H : HashWorld) (b : Bytes) :
    simulateQ (evalWorld H) (queryC b) = pure (H.combine b) := by
  simp [evalWorld, queryC, unifFwdAnswerImpl, HashWorld.queryImpl, HasQuery.query]
  rfl

@[simp] theorem evalWorld_sample (H : HashWorld) {α : Type} (p : ProbComp α) :
    simulateQ (evalWorld H) (liftM p : OracleComp Base α) = p := by
  simp [evalWorld, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_left]

namespace Suite
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

theorem publicKey_nonzero (P : Suite A₁ A₂) (x : Secrets) :
    (P.publicKey x).1 ≠ 0 ∧ (P.publicKey x).2 ≠ 0 :=
  ⟨P.first.smul_ne_zero x.1.property, P.second.smul_ne_zero x.2.property⟩

theorem keygen_first_marginal [DecidableEq A₁] [DecidableEq A₂]
    (P : Suite A₁ A₂) (H : HashWorld) (event : A₁ → Prop) :
    Pr{let (pk, _) ← (P.functionalSignature H).keygen}[event pk.1] =
      Pr{let x ← $ᵗ (Nonzero F₁)}[event (x.val • P.first.generator)] := by
  simp only [functionalSignature, sampleSecrets, publicKey, prEvent_norm]
  rw [OracleComp.prEvent_bind_map_swap]
  exact OracleComp.prEvent_bind_const _ _

theorem keygen_second_marginal [DecidableEq A₁] [DecidableEq A₂]
    (P : Suite A₁ A₂) (H : HashWorld) (event : A₂ → Prop) :
    Pr{let (pk, _) ← (P.functionalSignature H).keygen}[event pk.2] =
      Pr{let x ← $ᵗ (Nonzero F₂)}[event (x.val • P.second.generator)] := by
  simp [functionalSignature, sampleSecrets, publicKey, prEvent_norm]

@[simp] theorem evalWorld_transcript (P : Suite A₁ A₂) (H : HashWorld)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (m : Message) :
    simulateQ (evalWorld H) (P.oracleTranscript r₁ r₂ p₁ p₂ m) =
      pure (P.functionalTranscript H r₁ r₂ p₁ p₂ m.1 m.2) := by
  simp [oracleTranscript, functionalTranscript]

@[simp] theorem evalWorld_signWithNonces (P : Suite A₁ A₂) (H : HashWorld)
    (x : Secrets) (k : Nonces) (m : Message) :
    simulateQ (evalWorld H) (P.signWithNonces x k m) =
      pure (envelope ((P.core H).sign x.1.val k.1.val x.2.val k.2.val m.1 m.2)) := by
  simp [signWithNonces, Construction.sign, core, publicKey, response]

theorem core_verify_accept [DecidableEq A₁] [DecidableEq A₂]
    (P : Suite A₁ A₂) (H : HashWorld) (pk : A₁ × A₂) (m : Message)
    (bytes : Bytes) :
    decide (verifyBytes (P.core H) RealEnvelope.codec₁ RealEnvelope.codec₂
      pk.1 pk.2 m.1 m.2 bytes = .ok ()) =
    match decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | .error _ => false
    | .ok sig => if P.earlyValid pk m sig then
        decide (P.functionalTranscript H (P.reconstructed pk sig).1
          (P.reconstructed pk sig).2 pk.1 pk.2 m.1 m.2 = sig.challenge)
      else false := by
  cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
  | error er => simp [verifyBytes, hd]
  | ok sig =>
    by_cases hp₁ : pk.1 = 0 <;> by_cases hp₂ : pk.2 = 0 <;>
      by_cases hm : inDomain m <;>
      by_cases hr₁ : (P.reconstructed pk sig).1 = 0 <;>
      by_cases hr₂ : (P.reconstructed pk sig).2 = 0 <;>
      by_cases he : P.functionalTranscript H (P.reconstructed pk sig).1
        (P.reconstructed pk sig).2 pk.1 pk.2 m.1 m.2 = sig.challenge <;>
      simp_all [verifyBytes, Construction.verifyAlgebraic, Construction.commitments,
        core, earlyValid, reconstructed, inDomain, InputLengthsValid]

@[simp] theorem evalWorld_verify [DecidableEq A₁] [DecidableEq A₂]
    (P : Suite A₁ A₂) (H : HashWorld) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    simulateQ (evalWorld H) (P.verify pk m bs) = (P.functionalSignature H).verify pk m bs := by
  cases bs with
  | none => simp [verify, functionalSignature]
  | some bytes =>
    simp only [functionalSignature, core_verify_accept]
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error er => simp [verify, hd]
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig <;> simp [verify, hd, hv]

/-- Kernel equality of the core-based fixed-table scheme and interpretation of
the effectful scheme, including signing distributions and byte verification. -/
theorem signature_fixedWorld [DecidableEq A₁] [DecidableEq A₂]
    (P : Suite A₁ A₂) (H : HashWorld) :
    P.signature.map (simulateQ' (evalWorld H)) = P.functionalSignature H := by
  apply SignatureAlg.ext
  · simp [signature, functionalSignature]
  · funext pk x m
    by_cases hm : inDomain m <;>
      simp [signature, functionalSignature, sign, hm]
  · funext pk m bs
    exact P.evalWorld_verify H pk m bs

theorem functional_complete [DecidableEq A₁] [DecidableEq A₂]
    (P : Suite A₁ A₂) (H : HashWorld) (m : Message) (hm : inDomain m) :
    Pr{let result ← (do
      let (pk, sk) ← (P.functionalSignature H).keygen
      let sig ← (P.functionalSignature H).sign pk sk m
      (P.functionalSignature H).verify pk m sig)}[result = true] = 1 := by
  have hv (x : Secrets) (k : Nonces) :
      verifyBytes (P.core H) RealEnvelope.codec₁ RealEnvelope.codec₂
        (P.publicKey x).1 (P.publicKey x).2 m.1 m.2
        (envelope ((P.core H).sign x.1.val k.1.val x.2.val k.2.val m.1 m.2)) = .ok () :=
    (honest_byte_correctness (P.core H) RealEnvelope.codec₁ RealEnvelope.codec₂
      x.1.val k.1.val x.2.val k.2.val m.1 m.2 x.1.property k.1.property
      x.2.property k.2.property hm).2
  simp only [functionalSignature, hm, ↓reduceIte, bind_assoc, pure_bind, hv]
  simp [prEvent_norm]

end Suite
end DualCurveSecurity
