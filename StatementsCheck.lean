module

import DualCurveSchnorr

/-! Explicit headline statement pins, checked with warnings as errors. -/
namespace DCS.StatementPins
variable {F₁ F₂ A₁ A₂ : Type}
variable [Field F₁] [Field F₂] [AddCommGroup A₁] [AddCommGroup A₂]
variable [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

example (C : Construction F₁ F₂ A₁ A₂)
    (x₁ k₁ : F₁) (x₂ k₂ : F₂) (ctx msg : Bytes) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    C.verifyAlgebraic (x₁ • C.first.generator) (x₂ • C.second.generator)
      ctx msg (C.sign x₁ k₁ x₂ k₂ ctx msg) = .ok () :=
  honest_correctness C x₁ k₁ x₂ k₂ ctx msg hk₁ hk₂

example (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂) (sig : Signature F₁ F₂) :
    decodeSignature C₁ C₂ (encodeSignature C₁ C₂ sig) = .ok sig :=
  signature_roundtrip C₁ C₂ sig

example (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂) (bs : Bytes)
    (sig : Signature F₁ F₂) (h : decodeSignature C₁ C₂ bs = .ok sig) :
    encodeSignature C₁ C₂ sig = bs := accepted_encoding_canonical C₁ C₂ bs sig h

example (C : Construction F₁ F₂ A₁ A₂) (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂)
    (p₁ : A₁) (p₂ : A₂) (ctx msg bs : Bytes) (sig : Signature F₁ F₂)
    (h : decodeSignature C₁ C₂ bs = .ok sig) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hlen : InputLengthsValid C.hashOverhead ctx.length msg.length) :
    verifyBytes C C₁ C₂ p₁ p₂ ctx msg bs = C.verifyAlgebraic p₁ p₂ ctx msg sig :=
  byte_algebraic_correspondence C C₁ C₂ p₁ p₂ ctx msg bs sig h hp₁ hp₂ hlen

example [DecidableEq F₁] [DecidableEq F₂] (C : Construction F₁ F₂ A₁ A₂)
    (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂)
    (x₁ k₁ : F₁) (x₂ k₂ : F₂) (ctx msg : Bytes)
    (hx₁ : x₁ ≠ 0) (hk₁ : k₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hlen : InputLengthsValid C.hashOverhead ctx.length msg.length) :
    C.signChecked x₁ k₁ x₂ k₂ ctx msg = some (C.sign x₁ k₁ x₂ k₂ ctx msg) ∧
    verifyBytes C C₁ C₂ (x₁ • C.first.generator) (x₂ • C.second.generator)
      ctx msg (encodeSignature C₁ C₂ (C.sign x₁ k₁ x₂ k₂ ctx msg)) = .ok () :=
  honest_byte_correctness C C₁ C₂ x₁ k₁ x₂ k₂ ctx msg hx₁ hk₁ hx₂ hk₂ hlen

example (C : Component F₁ A₁) (p r : A₁) (c d s t : F₁)
    (hs : ResponseRelation C p r c s) (ht : ResponseRelation C p r d t)
    (hne : c-d ≠ 0) : ((c-d)⁻¹ * (s-t)) • C.generator = p :=
  extract_response C p r c d s t hs ht hne

example (C : Component F₁ A₁) (x : F₁) (r : A₁) (c d s t : F₁)
    (hs : ResponseRelation C (x • C.generator) r c s)
    (ht : ResponseRelation C (x • C.generator) r d t) (hne : c-d ≠ 0) :
    (c-d)⁻¹ * (s-t) = x := extract_secret C x r c d s t hs ht hne

example (C : Construction F₁ F₂ A₁ A₂) (p₁ : A₁) (p₂ : A₂)
    (ctx msg : Bytes) (s t : Signature F₁ F₂)
    (hs : C.verifyAlgebraic p₁ p₂ ctx msg s = .ok ())
    (ht : C.verifyAlgebraic p₁ p₂ ctx msg t = .ok ())
    (hr : C.commitments p₁ p₂ s = C.commitments p₁ p₂ t) :
    s.challenge = t.challenge := fixed_hash_challenge_unique C p₁ p₂ ctx msg s t hs ht hr
end DCS.StatementPins

namespace DCS.StatementPins
example (e : Challenge) : (RealEnvelope.reduce₂ e).val = e.value :=
  real_second_reduction_identity e

example : ∃ e f : Challenge, e ≠ f ∧ RealEnvelope.reduce₁ e = RealEnvelope.reduce₁ f :=
  real_challenge_residue_collision

example :
    ResponseRelation Toy.first (7 • Toy.first.generator) (11 • Toy.first.generator) 1 18 ∧
    ResponseRelation Toy.first (7 • Toy.first.generator) (11 • Toy.first.generator) 2 25 ∧
    (1 - 2 : Toy.F₁) ≠ 0 ∧
    ResponseRelation Toy.second (13 • Toy.second.generator) (17 • Toy.second.generator) 1 30 ∧
    ResponseRelation Toy.second (13 • Toy.second.generator) (17 • Toy.second.generator) 2 43 ∧
    (1 - 2 : Toy.F₂) ≠ 0 := toy_extraction_witness

example : Nat.card Toy.F₁ = 65521 ∧ Nat.card Toy.F₂ = 4294967291 ∧
    Nat.Prime 65521 ∧ Nat.Prime 4294967291 := toy_prime_orders
end DCS.StatementPins
