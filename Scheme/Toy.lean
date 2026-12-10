module

public import Scheme.SHA256
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace DCS
/-- Concrete scalar codec; does not require primality or claim curve arithmetic. -/
def zmodCodec (n w : Nat) [NeZero n] (fits : n ≤ 256^w) : ScalarCodec (ZMod n) where
  order := n
  width := w
  fits := fits
  repr := ZMod.val
  ofNat := Nat.cast
  bound := ZMod.val_lt
  inverse := ZMod.natCast_zmod_val
  canonical := fun _ h => ZMod.val_natCast_of_lt h

namespace Toy
/-- Distinct scalar and additive-point types for the two toy roles. DLP is trivial. -/
abbrev F₁ := ZMod 65521
abbrev F₂ := ZMod 4294967291
instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩
set_option maxRecDepth 10000 in
instance : Fact (Nat.Prime 4294967291) := ⟨by norm_num⟩

def first : Component F₁ F₁ where
  generator := 3
  generator_ne := by decide
  faithful := by intro a h; exact (mul_eq_zero.mp h).resolve_right (by decide)

def second : Component F₂ F₂ where
  generator := 5
  generator_ne := by decide
  faithful := by intro a h; exact (mul_eq_zero.mp h).resolve_right (by decide)

def codec₁ : ScalarCodec F₁ := zmodCodec 65521 2 (by norm_num)
def codec₂ : ScalarCodec F₂ := zmodCodec 4294967291 4 (by norm_num)
def sid : Bytes := ascii "DCS/v0/TOY-65521+4294967291/SHA-256"

def construction : Construction F₁ F₂ F₁ F₂ where
  first := first
  second := second
  hashOverhead := 84
  reduce₁ e := (e.value : F₁)
  reduce₂ e := (e.value : F₂)
  transcript := transcriptHash SHA256.digest sid codec₁.encode codec₂.encode

/-- Unchecked algebraic core, used only with explicit nonzero fixtures. -/
def signAlgebraic := construction.sign
/-- Primary toy signing API, enforcing key/nonce and length preconditions. -/
def sign := construction.signChecked
def verify := verifyBytes construction codec₁ codec₂

/-- Toy point parsing is canonical, fixed width, and excludes identity. Real SEC1
point decoding is deliberately absent from the Lean implementation. -/
def decodePoint {F : Type} (codec : ScalarCodec F) (i : Nat) (bs : Bytes) : Except Reject F :=
  if bs.length ≠ codec.width ∨ intBE bs = 0 ∨ intBE bs ≥ codec.order then
    .error (.badPublicKey i)
  else .ok (codec.ofNat (intBE bs))

/-- Toy verifier accepting encoded public keys, following SPEC v0.1 §7 steps 1–6.
Envelope/scalar errors (steps 1–2) precede key decoding (step 3), then BadInputLength
(step 4) and the algebraic checks (steps 5–6), even with multiple malformed inputs. -/
def verifyEncoded (key₁ key₂ ctx msg bs : Bytes) : Verdict := do
  let _ ← decodeSignature codec₁ codec₂ bs
  let p₁ ← decodePoint codec₁ 1 key₁
  let p₂ ← decodePoint codec₂ 2 key₂
  verify p₁ p₂ ctx msg bs
end Toy

namespace RealEnvelope
def hashOverhead : Nat := 210
/-- Actual group orders; only codecs/reductions, no real-curve arithmetic in Lean. -/
def n₁ : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def n₂ : Nat := 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
instance : NeZero n₁ := ⟨by decide⟩
instance : NeZero n₂ := ⟨by decide⟩
def codec₁ : ScalarCodec (ZMod n₁) := zmodCodec n₁ 32 (by decide)
def codec₂ : ScalarCodec (ZMod n₂) := zmodCodec n₂ 66 (by decide)
def reduce₁ (e : Challenge) : ZMod n₁ := e.value

def reduce₂ (e : Challenge) : ZMod n₂ := e.value
end RealEnvelope
end DCS
