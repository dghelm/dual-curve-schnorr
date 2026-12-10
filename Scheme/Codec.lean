module

public import Scheme.Spec

@[expose] public section

namespace DCS
/-- Little endian internally; public encodings reverse it. Truncates outside its
stated bound: all public scalar encoders carry a bound and lengths are checked. -/
def encodeLE : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => ⟨n % 256, Nat.mod_lt _ (by decide)⟩ :: encodeLE w (n / 256)

def encodeBE (w n : Nat) : Bytes := (encodeLE w n).reverse

@[simp] theorem encodeLE_length (w n : Nat) : (encodeLE w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeLE, ih]

@[simp] theorem encodeBE_length (w n : Nat) : (encodeBE w n).length = w := by
  simp [encodeBE]

theorem decodeLE_encodeLE (w n : Nat) (h : n < 256^w) :
    intLE (encodeLE w n) = n := by
  induction w generalizing n with
  | zero => simp at h; subst n; rfl
  | succ w ih =>
    have hd : n / 256 < 256^w := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ, Nat.mul_comm] using h
    simp only [encodeLE, intLE, ih _ hd]
    omega

@[simp] theorem decodeBE_encodeBE (w n : Nat) (h : n < 256^w) :
    intBE (encodeBE w n) = n := by
  simpa [intBE, encodeBE] using decodeLE_encodeLE w n h

/-- Fixed-width byte strings have unique natural interpretations. -/
theorem encodeLE_intLE (bs : Bytes) : encodeLE bs.length (intLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := b.isLt
    have hm : (b.val + 256 * intLE bs) % 256 = b.val := by omega
    have hd : (b.val + 256 * intLE bs) / 256 = intLE bs := by omega
    simp only [List.length_cons, intLE, encodeLE, hd, ih]
    congr 1
    exact Fin.ext hm

@[simp] theorem encodeBE_intBE (bs : Bytes) : encodeBE bs.length (intBE bs) = bs := by
  simpa [encodeBE, intBE] using congrArg List.reverse (encodeLE_intLE bs.reverse)

theorem intLE_bound (bs : Bytes) : intLE bs < 256^bs.length := by
  induction bs with
  | nil => simp [intLE]
  | cons b bs ih =>
    have hb := b.isLt
    simp only [intLE, List.length_cons, pow_succ]
    omega

theorem intBE_bound (bs : Bytes) : intBE bs < 256^bs.length := by
  simpa [intBE] using intLE_bound bs.reverse

/-- Canonical scalar serialization interface, independent of field arithmetic. -/
structure ScalarCodec (F : Type) where
  order : Nat
  width : Nat
  fits : order ≤ 256^width
  repr : F → Nat
  ofNat : Nat → F
  bound : ∀ x, repr x < order
  inverse : ∀ x, ofNat (repr x) = x
  canonical : ∀ n, n < order → repr (ofNat n) = n

def ScalarCodec.encode {F : Type} (C : ScalarCodec F) (x : F) : Bytes :=
  encodeBE C.width (C.repr x)

@[simp] theorem ScalarCodec.encode_length {F : Type} (C : ScalarCodec F) (x : F) :
    (C.encode x).length = C.width := encodeBE_length _ _

def encodeSignature {F₁ F₂ : Type} (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂)
    (sig : Signature F₁ F₂) : Bytes :=
  C₁.encode sig.s₁ ++ C₂.encode sig.s₂ ++ sig.challenge.bytes

/-- SPEC v0.1 §7 steps 1–2: exact fixed-width decoding and canonical scalar
bounds. Challenge bytes are never reduced for comparison. -/
def decodeSignature {F₁ F₂ : Type} (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂)
    (bs : Bytes) : Except Reject (Signature F₁ F₂) :=
  if hlen : bs.length = C₁.width + C₂.width + 32 then
    let a := intBE (bs.take C₁.width)
    let b := intBE ((bs.drop C₁.width).take C₂.width)
    if a < C₁.order then
      if b < C₂.order then
        .ok ⟨C₁.ofNat a, C₂.ofNat b,
          ⟨bs.drop (C₁.width + C₂.width), by simp; omega⟩⟩
      else .error (.scalarOutOfRange 2)
    else .error (.scalarOutOfRange 1)
  else .error .badLength

variable {F₁ F₂ A₁ A₂ : Type}
variable [Field F₁] [Field F₂] [AddCommGroup A₁] [AddCommGroup A₂]
variable [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- SPEC v0.1 §7 steps 1–6 over already-decoded group elements. Key validity
checks precede BadInputLength (step 4), then reconstruction/hash checks (steps 5–6).
Real SEC1 decoding is intentionally outside this abstract interface. -/
def verifyBytes (C : Construction F₁ F₂ A₁ A₂)
    (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂) (p₁ : A₁) (p₂ : A₂)
    (ctx msg bs : Bytes) : Verdict := do
  let sig ← decodeSignature C₁ C₂ bs
  if p₁ = 0 then .error (.badPublicKey 1)
  else if p₂ = 0 then .error (.badPublicKey 2)
  else if ¬ InputLengthsValid C.hashOverhead ctx.length msg.length then .error .badInputLength
  else C.verifyAlgebraic p₁ p₂ ctx msg sig
end DCS
