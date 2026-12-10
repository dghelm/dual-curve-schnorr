module

public import DualCurveSecurity.Parameters
public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

@[expose] public section
-- Real-order primality is an explicit conditional hypothesis at this stage.
set_option linter.concreteInstances false
namespace DualCurveSecurity
open DCS OracleComp OracleSpec

/-- The three functions in the H-ROM idealization. These are already tagged
oracle roles; the protocol does not query a SHA implementation in this model. -/
structure HashWorld where
  inner₁ : Hash
  inner₂ : Hash
  combine : Hash

def HashWorld.ofHash (hash : Hash) : HashWorld where
  inner₁ := taggedHash hash (ascii "DCS/v0/secp256k1+P-521/SHA-256/inner1")
  inner₂ := taggedHash hash (ascii "DCS/v0/secp256k1+P-521/SHA-256/inner2")
  combine := taggedHash hash (ascii "DCS/v0/secp256k1+P-521/SHA-256/combine")

abbrev HashSpec := (Bytes →ₒ Challenge) + ((Bytes →ₒ Challenge) + (Bytes →ₒ Challenge))
abbrev Base := unifSpec + HashSpec

noncomputable def runtime : ProbCompRuntime (OracleComp Base) :=
  ProbCompRuntime.rom HashSpec ∅

def query₁ (b : Bytes) : OracleComp Base Challenge := HasQuery.query (spec := Base) (Sum.inr (Sum.inl b))
def query₂ (b : Bytes) : OracleComp Base Challenge := HasQuery.query (spec := Base) (Sum.inr (Sum.inr (Sum.inl b)))
def queryC (b : Bytes) : OracleComp Base Challenge := HasQuery.query (spec := Base) (Sum.inr (Sum.inr (Sum.inr b)))

namespace Suite
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

def functionalTranscript (P : Suite A₁ A₂) (H : HashWorld)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (ctx msg : Bytes) : Challenge :=
  H.combine (combineInput P.encoding₁ P.encoding₂ p₁ p₂
    (H.inner₁ (innerInput P.encoding₁ r₁ p₁ (ctx, msg)))
    (H.inner₂ (innerInput P.encoding₂ r₂ p₂ (ctx, msg))))

/-- Exact core instance for SPEC's real orders, residues, lengths and nested bytes.
Only the abstract groups/encodings and three oracle functions are parameters. -/
def core (P : Suite A₁ A₂) (H : HashWorld) : Construction F₁ F₂ A₁ A₂ where
  first := P.first
  second := P.second
  hashOverhead := 210
  reduce₁ := RealEnvelope.reduce₁
  reduce₂ := RealEnvelope.reduce₂
  transcript := functionalTranscript P H

theorem functionalTranscript_ofHash (P : Suite A₁ A₂) (hash : Hash)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (ctx msg : Bytes) :
    functionalTranscript P (HashWorld.ofHash hash) r₁ r₂ p₁ p₂ ctx msg =
      transcriptHash hash (ascii "DCS/v0/secp256k1+P-521/SHA-256")
        P.encoding₁.encode P.encoding₂.encode r₁ r₂ p₁ p₂ ctx msg := by rfl

theorem core_residues (P : Suite A₁ A₂) (H : HashWorld) (e : Challenge) :
    (P.core H).reduce₁ e = (e.value : F₁) ∧
    (P.core H).reduce₂ e = (e.value : F₂) := ⟨rfl, rfl⟩

def oracleTranscript (P : Suite A₁ A₂) (r₁ : A₁) (r₂ : A₂)
    (p₁ : A₁) (p₂ : A₂) (m : Message) : OracleComp Base Challenge := do
  let h₁ ← query₁ (innerInput P.encoding₁ r₁ p₁ m)
  let h₂ ← query₂ (innerInput P.encoding₂ r₂ p₂ m)
  queryC (combineInput P.encoding₁ P.encoding₂ p₁ p₂ h₁ h₂)

/-- Three queries, on exactly these three serialized inputs and in this order.
No commitment-to-response signature conversion inserts an additional query. -/
theorem oracleTranscript_queries (P : Suite A₁ A₂) (r₁ : A₁) (r₂ : A₂)
    (p₁ : A₁) (p₂ : A₂) (m : Message) :
    P.oracleTranscript r₁ r₂ p₁ p₂ m = (do
      let h₁ ← query₁ (P.encoding₁.encode r₁ ++ P.encoding₁.encode p₁ ++ messageBlock m.1 m.2)
      let h₂ ← query₂ (P.encoding₂.encode r₂ ++ P.encoding₂.encode p₂ ++ messageBlock m.1 m.2)
      queryC (P.encoding₁.encode p₁ ++ P.encoding₂.encode p₂ ++ h₁.bytes ++ h₂.bytes)) := rfl

end Suite
end DualCurveSecurity
