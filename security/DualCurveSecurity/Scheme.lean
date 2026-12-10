module

public import DualCurveSecurity.Transcript

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity
open DCS OracleComp OracleSpec

abbrev Secrets := Nonzero F₁ × Nonzero F₂
abbrev Nonces := Secrets
abbrev Envelope := Option Bytes

def HashWorld.queryImpl (H : HashWorld) : QueryImpl HashSpec Id
  | .inl b => H.inner₁ b
  | .inr (.inl b) => H.inner₂ b
  | .inr (.inr b) => H.combine b

def HashWorld.ofQueryImpl (f : QueryImpl HashSpec Id) : HashWorld where
  inner₁ b := f (.inl b)
  inner₂ b := f (.inr (.inl b))
  combine b := f (.inr (.inr b))

theorem HashWorld.queryImpl_ofQueryImpl (f : QueryImpl HashSpec Id) :
    (HashWorld.ofQueryImpl f).queryImpl = f := by
  funext q
  rcases q with b | (b | b) <;> rfl

namespace Suite
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

def publicKey (P : Suite A₁ A₂) (x : Secrets) : A₁ × A₂ :=
  (x.1.val • P.first.generator, x.2.val • P.second.generator)

noncomputable def sampleSecrets : ProbComp Secrets := do
  let x ← $ᵗ (Nonzero F₁)
  let y ← $ᵗ (Nonzero F₂)
  pure (x, y)

def response (k : Nonces) (x : Secrets) (e : Challenge) : Signature F₁ F₂ :=
  ⟨k.1.val + RealEnvelope.reduce₁ e * x.1.val,
   k.2.val + RealEnvelope.reduce₂ e * x.2.val, e⟩

def envelope (sig : Signature F₁ F₂) : Bytes :=
  encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ sig

def signWithNonces (P : Suite A₁ A₂) (x : Secrets) (k : Nonces)
    (m : Message) : OracleComp Base Bytes := do
  let e ← P.oracleTranscript (P.publicKey k).1 (P.publicKey k).2
    (P.publicKey x).1 (P.publicKey x).2 m
  pure (envelope (response k x e))

noncomputable def sign (P : Suite A₁ A₂) (x : Secrets) (m : Message) : OracleComp Base Envelope :=
  if inDomain m then do
    let k ← (liftM sampleSecrets : OracleComp Base Nonces)
    some <$> P.signWithNonces x k m
  else pure none

def reconstructed (P : Suite A₁ A₂) (pk : A₁ × A₂) (sig : Signature F₁ F₂) : A₁ × A₂ :=
  (sig.s₁ • P.first.generator - RealEnvelope.reduce₁ sig.challenge • pk.1,
   sig.s₂ • P.second.generator - RealEnvelope.reduce₂ sig.challenge • pk.2)

def earlyValid [DecidableEq A₁] [DecidableEq A₂] (P : Suite A₁ A₂)
    (pk : A₁ × A₂) (m : Message) (sig : Signature F₁ F₂) : Prop :=
  pk.1 ≠ 0 ∧ pk.2 ≠ 0 ∧ inDomain m ∧
    (P.reconstructed pk sig).1 ≠ 0 ∧ (P.reconstructed pk sig).2 ≠ 0

instance [DecidableEq A₁] [DecidableEq A₂] (P : Suite A₁ A₂)
    (pk : A₁ × A₂) (m : Message) (sig : Signature F₁ F₂) :
    Decidable (P.earlyValid pk m sig) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def verify [DecidableEq A₁] [DecidableEq A₂] (P : Suite A₁ A₂)
    (pk : A₁ × A₂) (m : Message) (bs : Envelope) : OracleComp Base Bool :=
  match bs with
  | none => pure false
  | some bytes => match decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | .error _ => pure false
    | .ok sig => if P.earlyValid pk m sig then do
        let r := P.reconstructed pk sig
        let e ← P.oracleTranscript r.1 r.2 pk.1 pk.2 m
        pure (decide (e = sig.challenge))
      else pure false

noncomputable def signature [DecidableEq A₁] [DecidableEq A₂] (P : Suite A₁ A₂) :
    SignatureAlg (OracleComp Base) Message (A₁ × A₂) Secrets Envelope where
  keygen := do
    let x ← (liftM sampleSecrets : OracleComp Base Secrets)
    pure (P.publicKey x, x)
  sign _pk x m := P.sign x m
  verify := P.verify

/-- The independently expressed core-based scheme under a fixed total oracle
assignment. It uses the actual core signer/byte verifier, not an unspecified
Construction. Random-oracle games below retain effectful oracle queries. -/
noncomputable def functionalSignature [DecidableEq A₁] [DecidableEq A₂]
    (P : Suite A₁ A₂) (H : HashWorld) :
    SignatureAlg ProbComp Message (A₁ × A₂) Secrets Envelope where
  keygen := do
    let x ← sampleSecrets
    pure (P.publicKey x, x)
  sign _pk x m := if inDomain m then do
    let k ← sampleSecrets
    pure (some (envelope ((P.core H).sign x.1.val k.1.val x.2.val k.2.val m.1 m.2)))
    else pure none
  verify pk m bs := pure (match bs with
    | none => false
    | some bytes => decide (verifyBytes (P.core H) RealEnvelope.codec₁ RealEnvelope.codec₂
        pk.1 pk.2 m.1 m.2 bytes = .ok ()))

end Suite
end DualCurveSecurity
