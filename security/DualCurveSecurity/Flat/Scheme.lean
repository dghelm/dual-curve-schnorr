module

public import DualCurveSecurity.GameAdapter

/-! The real-width tagged flat challenge of attacks-and-variants §2.
The single ROM role evaluates the payload of the real suite's tagged hash. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat
open DCS OracleComp OracleSpec

abbrev Parameters (A₁ A₂ : Type)
    [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
    [AddCommGroup A₁] [AddCommGroup A₂] [Module F₁ A₁] [Module F₂ A₂] := Suite A₁ A₂

def tag : Bytes := ascii "DCS/v0/secp256k1+P-521/SHA-256" ++ ascii "/flat"

/-- Concrete interpretation of the dedicated role, for any underlying hash. -/
def hashOfRaw (hash : Hash) : Hash := taggedHash hash tag

abbrev HashSpec := Bytes →ₒ Challenge
abbrev Base := unifSpec + HashSpec
abbrev SigningBase := Base + SignSpec

noncomputable def runtime : ProbCompRuntime (OracleComp Base) := ProbCompRuntime.rom HashSpec ∅

def queryHash (b : Bytes) : OracleComp Base Challenge := HasQuery.query (spec := Base) (.inr b)

/-- Tag prefix, four encoded points and the two message length fields. -/
def hashOverhead : Nat := 64 + 2 * (33 + 67) + 12

def inDomain (m : Message) : Prop := InputLengthsValid hashOverhead m.1.length m.2.length
instance (m : Message) : Decidable (inDomain m) := inferInstanceAs (Decidable (InputLengthsValid _ _ _))

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂] [Module F₁ A₁] [Module F₂ A₂]

def flatInput (P : Parameters A₁ A₂) (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (m : Message) :
    Bytes :=
  P.encoding₁.encode r₁ ++ P.encoding₂.encode r₂ ++ P.encoding₁.encode p₁ ++
    P.encoding₂.encode p₂ ++ messageBlock m.1 m.2

def functionalTranscript (P : Parameters A₁ A₂) (h : Hash)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (ctx msg : Bytes) : Challenge :=
  h (flatInput P r₁ r₂ p₁ p₂ (ctx, msg))

def oracleTranscript (P : Parameters A₁ A₂)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (m : Message) : OracleComp Base Challenge :=
  queryHash (flatInput P r₁ r₂ p₁ p₂ m)

def core (P : Parameters A₁ A₂) (h : Hash) : Construction F₁ F₂ A₁ A₂ where
  first := P.first
  second := P.second
  hashOverhead := Flat.hashOverhead
  reduce₁ := RealEnvelope.reduce₁
  reduce₂ := RealEnvelope.reduce₂
  transcript := functionalTranscript P h

theorem core_residues (P : Parameters A₁ A₂) (h : Hash) (e : Challenge) :
    (core P h).reduce₁ e = (e.value : F₁) ∧ (core P h).reduce₂ e = (e.value : F₂) := ⟨rfl, rfl⟩

def signWithNonces (P : Parameters A₁ A₂) (x : Secrets) (k : Nonces)
    (m : Message) : OracleComp Base Bytes := do
  let e ← oracleTranscript P (P.publicKey k).1 (P.publicKey k).2
    (P.publicKey x).1 (P.publicKey x).2 m
  pure (Suite.envelope (Suite.response k x e))

noncomputable def sign (P : Parameters A₁ A₂) (x : Secrets) (m : Message) : OracleComp Base Envelope :=
  if inDomain m then do
    let k ← (liftM Suite.sampleSecrets : OracleComp Base Nonces)
    some <$> signWithNonces P x k m
  else pure none

def earlyValid [DecidableEq A₁] [DecidableEq A₂] (P : Parameters A₁ A₂)
    (pk : A₁ × A₂) (m : Message) (sig : Signature F₁ F₂) : Prop :=
  pk.1 ≠ 0 ∧ pk.2 ≠ 0 ∧ inDomain m ∧
    (P.reconstructed pk sig).1 ≠ 0 ∧ (P.reconstructed pk sig).2 ≠ 0
instance [DecidableEq A₁] [DecidableEq A₂] (P : Parameters A₁ A₂)
    (pk : A₁ × A₂) (m : Message) (sig : Signature F₁ F₂) :
    Decidable (earlyValid P pk m sig) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def verify [DecidableEq A₁] [DecidableEq A₂] (P : Parameters A₁ A₂)
    (pk : A₁ × A₂) (m : Message) (bs : Envelope) : OracleComp Base Bool :=
  match bs with
  | none => pure false
  | some bytes => match decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | .error _ => pure false
    | .ok sig => if earlyValid P pk m sig then do
        let r := P.reconstructed pk sig
        let e ← oracleTranscript P r.1 r.2 pk.1 pk.2 m
        pure (decide (e = sig.challenge))
      else pure false

noncomputable def signature [DecidableEq A₁] [DecidableEq A₂] (P : Parameters A₁ A₂) :
    SignatureAlg (OracleComp Base) Message (A₁ × A₂) Secrets Envelope where
  keygen := do
    let x ← (liftM Suite.sampleSecrets : OracleComp Base Secrets)
    pure (P.publicKey x, x)
  sign _pk x m := sign P x m
  verify := verify P

/-- Pure core verifier with the flat construction and the real signature codecs. -/
def verifyBytes [DecidableEq A₁] [DecidableEq A₂] (P : Parameters A₁ A₂) (h : Hash)
    (pk : A₁ × A₂) (m : Message) (bytes : Bytes) : Verdict :=
  DCS.verifyBytes (core P h) RealEnvelope.codec₁ RealEnvelope.codec₂ pk.1 pk.2 m.1 m.2 bytes

noncomputable def functionalSignature [DecidableEq A₁] [DecidableEq A₂]
    (P : Parameters A₁ A₂) (h : Hash) : SignatureAlg ProbComp Message (A₁ × A₂) Secrets Envelope where
  keygen := do
    let x ← Suite.sampleSecrets
    pure (P.publicKey x, x)
  sign _pk x m := if inDomain m then do
    let k ← Suite.sampleSecrets
    pure (some (Suite.envelope ((core P h).sign x.1.val k.1.val x.2.val k.2.val m.1 m.2)))
    else pure none
  verify pk m bs := pure (match bs with
    | none => false
    | some bytes => decide (verifyBytes P h pk m bytes = .ok ()))

end DualCurveSecurity.Flat
