module

public import Scheme.Codec
public import Statements.Correctness

@[expose] public section

namespace DCS
@[simp] theorem encodeSignature_length {F₁ F₂ : Type}
    (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂) (sig : Signature F₁ F₂) :
    (encodeSignature C₁ C₂ sig).length = C₁.width + C₂.width + 32 := by
  simp [encodeSignature, sig.challenge.width, Nat.add_assoc]

/-- Canonical envelope encoding decodes to the exact signature, including raw challenge. -/
theorem signature_roundtrip {F₁ F₂ : Type}
    (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂) (sig : Signature F₁ F₂) :
    decodeSignature C₁ C₂ (encodeSignature C₁ C₂ sig) = .ok sig := by
  have h₁ := lt_of_lt_of_le (C₁.bound sig.s₁) C₁.fits
  have h₂ := lt_of_lt_of_le (C₂.bound sig.s₂) C₂.fits
  have ha : (encodeSignature C₁ C₂ sig).take C₁.width = C₁.encode sig.s₁ := by
    simp [encodeSignature]
  have hb : ((encodeSignature C₁ C₂ sig).drop C₁.width).take C₂.width =
      C₂.encode sig.s₂ := by
    simp [encodeSignature]
  have hc : (encodeSignature C₁ C₂ sig).drop (C₁.width + C₂.width) =
      sig.challenge.bytes := by
    simp [encodeSignature, List.drop_append]
  simp only [decodeSignature, encodeSignature_length, ↓reduceDIte, ha, hb]
  simp only [ScalarCodec.encode, decodeBE_encodeBE _ _ h₁, decodeBE_encodeBE _ _ h₂]
  simp only [C₁.bound, C₂.bound, ↓reduceIte, C₁.inverse, C₂.inverse]
  congr 2
  cases sig with
  | mk s₁ s₂ e =>
    cases e
    simp_all

/-- Every accepted envelope is canonical: re-encoding preserves every input byte. -/
theorem accepted_encoding_canonical {F₁ F₂ : Type}
    (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂) (bs : Bytes) (sig : Signature F₁ F₂)
    (h : decodeSignature C₁ C₂ bs = .ok sig) : encodeSignature C₁ C₂ sig = bs := by
  unfold decodeSignature at h
  split at h
  next hlen =>
    dsimp only at h
    split at h
    next ha =>
      split at h
      next hb =>
        cases h
        have h₁ : (bs.take C₁.width).length = C₁.width := by simp; omega
        have h₂ : ((bs.drop C₁.width).take C₂.width).length = C₂.width := by simp; omega
        simp only [encodeSignature, ScalarCodec.encode, C₁.canonical _ ha, C₂.canonical _ hb]
        have he₁ := encodeBE_intBE (bs.take C₁.width)
        have he₂ := encodeBE_intBE ((bs.drop C₁.width).take C₂.width)
        rw [h₁] at he₁
        rw [h₂] at he₂
        rw [he₁, he₂, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
      next hb => simp at h
    next ha => simp at h
  next hlen => simp at h

variable {F₁ F₂ A₁ A₂ : Type}
variable [Field F₁] [Field F₂] [AddCommGroup A₁] [AddCommGroup A₂]
variable [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Once envelope decoding succeeds and keys/lengths are valid, the byte verifier
returns exactly the algebraic verifier's result (including rejection reason). -/
theorem byte_algebraic_correspondence (C : Construction F₁ F₂ A₁ A₂)
    (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂) (p₁ : A₁) (p₂ : A₂)
    (ctx msg bs : Bytes) (sig : Signature F₁ F₂)
    (hdecode : decodeSignature C₁ C₂ bs = .ok sig)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hlen : InputLengthsValid C.hashOverhead ctx.length msg.length) :
    verifyBytes C C₁ C₂ p₁ p₂ ctx msg bs = C.verifyAlgebraic p₁ p₂ ctx msg sig := by
  simp only [verifyBytes, hdecode, hp₁, hp₂, ↓reduceIte]
  split
  · rename_i h
    exact False.elim (h hlen)
  · rfl
/-- The checked honest API and encoded signature verify, with explicit input conditions. -/
theorem honest_byte_correctness [DecidableEq F₁] [DecidableEq F₂]
    (C : Construction F₁ F₂ A₁ A₂) (C₁ : ScalarCodec F₁) (C₂ : ScalarCodec F₂)
    (x₁ k₁ : F₁) (x₂ k₂ : F₂) (ctx msg : Bytes)
    (hx₁ : x₁ ≠ 0) (hk₁ : k₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hlen : InputLengthsValid C.hashOverhead ctx.length msg.length) :
    C.signChecked x₁ k₁ x₂ k₂ ctx msg = some (C.sign x₁ k₁ x₂ k₂ ctx msg) ∧
    verifyBytes C C₁ C₂ (x₁ • C.first.generator) (x₂ • C.second.generator)
      ctx msg (encodeSignature C₁ C₂ (C.sign x₁ k₁ x₂ k₂ ctx msg)) = .ok () := by
  constructor
  · have hn : ¬ (x₁ = 0 ∨ k₁ = 0 ∨ x₂ = 0 ∨ k₂ = 0 ∨
        ¬ InputLengthsValid C.hashOverhead ctx.length msg.length) := by
      intro h
      rcases h with h | h | h | h | h
      · exact hx₁ h
      · exact hk₁ h
      · exact hx₂ h
      · exact hk₂ h
      · exact h hlen
    exact ite_eq_right hn
  · rw [byte_algebraic_correspondence C C₁ C₂ _ _ _ _ _ _
      (signature_roundtrip C₁ C₂ _) (C.first.smul_ne_zero hx₁)
      (C.second.smul_ne_zero hx₂) hlen]
    exact honest_correctness C x₁ k₁ x₂ k₂ ctx msg hk₁ hk₂
end DCS
