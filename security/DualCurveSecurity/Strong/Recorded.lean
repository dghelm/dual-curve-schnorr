module

public import DualCurveSecurity.Strong.Canonical
public import DualCurveSecurity.Strong.Logging
public import DualCurveSecurity.Strong.Tables
public import DualCurveSecurity.Encoding

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- A witness refers to a genuinely returned canonical byte string, not a
signature reconstructed afterward from a programmed challenge. -/
structure Recorded (P : Suite A₁ A₂) (pk : A₁ × A₂) (s : State)
    (input : Bytes) (e : Challenge) (log : QueryLog SignSpec) where
  message : Message
  signature : Signature F₁ F₂
  firstDigest : Challenge
  secondDigest : Challenge
  reply : ⟨message, some (Suite.envelope signature)⟩ ∈ log
  valid : P.earlyValid pk message signature
  challenge : signature.challenge = e
  input_eq : input = combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 firstDigest secondDigest
  first_lookup : s.first.lookup
    (innerInput P.encoding₁ (P.reconstructed pk signature).1 pk.1 message) = some firstDigest
  second_lookup : s.second.lookup
    (innerInput P.encoding₂ (P.reconstructed pk signature).2 pk.2 message) = some secondDigest

def ReturnedGood (P : Suite A₁ A₂) (pk : A₁ × A₂) (s : State)
    (log : QueryLog SignSpec) : Prop :=
  ∀ input e, s.combine.lookup input = some (e, .signing) →
    Nonempty (Recorded P pk s input e log)

theorem returnedGood_empty (P : Suite A₁ A₂) (pk : A₁ × A₂) (log : QueryLog SignSpec) :
    ReturnedGood P pk {} log := by
  intro input e hc
  cases hc

def Recorded.weaken {P : Suite A₁ A₂} {pk : A₁ × A₂} {s t : State}
    {input : Bytes} {e : Challenge} {a b : QueryLog SignSpec}
    (w : Recorded P pk s input e a) (hc : CacheExtends s t)
    (hl : ∀ x ∈ a, x ∈ b) : Recorded P pk t input e b where
  message := w.message
  signature := w.signature
  firstDigest := w.firstDigest
  secondDigest := w.secondDigest
  reply := hl _ w.reply
  valid := w.valid
  challenge := w.challenge
  input_eq := w.input_eq
  first_lookup := hc.first _ _ w.first_lookup
  second_lookup := hc.second _ _ w.second_lookup

theorem ReturnedGood.frame {P : Suite A₁ A₂} {pk : A₁ × A₂} {s t : State}
    {a b : QueryLog SignSpec} (h : ReturnedGood P pk s a) (hc : CacheExtends s t)
    (hback : ∀ input e, t.combine.lookup input = some (e, .signing) →
      s.combine.lookup input = some (e, .signing))
    (hl : ∀ x ∈ a, x ∈ b) : ReturnedGood P pk t b := by
  intro input e he
  obtain ⟨w⟩ := h input e (hback input e he)
  exact ⟨w.weaken hc hl⟩

/-- The verifier's actual canonical signature and both actual inner replies. -/
structure Verified (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (bs : Envelope) (s : State) where
  bytes : Bytes
  envelope_eq : bs = some bytes
  signature : Signature F₁ F₂
  decoded : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes = .ok signature
  valid : P.earlyValid pk m signature
  firstDigest : Challenge
  secondDigest : Challenge
  last : s.lastCombine = some
    (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 firstDigest secondDigest)
  cache : ∃ o, s.combine.lookup
    (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 firstDigest secondDigest) =
      some (signature.challenge, o)
  first_lookup : s.first.lookup
    (innerInput P.encoding₁ (P.reconstructed pk signature).1 pk.1 m) = some firstDigest
  second_lookup : s.second.lookup
    (innerInput P.encoding₂ (P.reconstructed pk signature).2 pk.2 m) = some secondDigest

/-- Generic SUF replay lemma. The changed-key and fresh-pair branches are
excluded simultaneously at a signing-origin cell, without a branch loss. -/
theorem signing_cell_replay (P : Suite A₁ A₂) (honest actual : A₁ × A₂)
    (m : Message) (bs : Envelope) (s : State) (log : QueryLog SignSpec)
    (v : Verified P actual m bs s) (hg : ReturnedGood P honest s log)
    (hi₁ : s.first.AnswerInjective) (hi₂ : s.second.AnswerInjective)
    (hc : s.combine.lookup (combineInput P.encoding₁ P.encoding₂ actual.1 actual.2
      v.firstDigest v.secondDigest) = some (v.signature.challenge, .signing)) :
    actual = honest ∧ SignatureAlg.signingLogContains log m bs = true := by
  obtain ⟨w⟩ := hg _ _ hc
  have he := Encoding.combineInput_injective P.encoding₁ P.encoding₂
    actual.1 honest.1 actual.2 honest.2 v.firstDigest v.secondDigest w.firstDigest w.secondDigest
    v.valid.1 w.valid.1 v.valid.2.1 w.valid.2.1 w.input_eq
  have hp : actual = honest := Prod.ext he.1 he.2.1
  subst actual
  have hfirst := hi₁ _ _ v.firstDigest v.first_lookup (by simpa only [he.2.2.1] using w.first_lookup)
  have hsecond := hi₂ _ _ v.secondDigest v.second_lookup (by simpa only [he.2.2.2] using w.second_lookup)
  have h₁ := Encoding.innerInput_injective P.encoding₁ _ honest.1 _ honest.1 m w.message
    v.valid.2.2.2.1 v.valid.1 w.valid.2.2.2.1 w.valid.1 v.valid.2.2.1 w.valid.2.2.1 hfirst
  have h₂ := Encoding.innerInput_injective P.encoding₂ _ honest.2 _ honest.2 m w.message
    v.valid.2.2.2.2 v.valid.2.1 w.valid.2.2.2.2 w.valid.2.1 v.valid.2.2.1 w.valid.2.2.1 hsecond
  have hs := signature_eq_of_reconstructed_eq P honest v.signature w.signature w.challenge.symm
    (Prod.ext h₁.1 h₂.1)
  have henc : Suite.envelope v.signature = v.bytes :=
    accepted_encoding_canonical _ _ v.bytes v.signature v.decoded
  have hb : bs = some (Suite.envelope w.signature) :=
    v.envelope_eq.trans (congrArg some (henc.symm.trans (congrArg Suite.envelope hs)))
  have hentry : (⟨m, bs⟩ : Sigma (fun _ : Message => Envelope)) =
      ⟨w.message, some (Suite.envelope w.signature)⟩ :=
    Sigma.ext h₁.2.2 (heq_of_eq hb)
  have hmem : (⟨m, bs⟩ : Sigma (fun _ : Message => Envelope)) ∈ log :=
    (congrArg (fun entry : Sigma (fun _ : Message => Envelope) => entry ∈ log) hentry).mpr w.reply
  exact ⟨rfl, by simpa only [SignatureAlg.signingLogContains, decide_eq_true_eq] using hmem⟩

end DualCurveSecurity.Strong
