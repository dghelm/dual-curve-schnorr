module

public import Scheme.Spec

@[expose] public section

namespace DCS
/-- An interactive Schnorr response equation with an externally supplied challenge.
This does not assert acceptance under the deterministic transcript hash. -/
def ResponseRelation {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (C : Component F A) (p r : A) (c s : F) : Prop :=
  s • C.generator = r + c • p

/-- Algebraic special soundness for one component: recovered scalar opens the key.
Nonzero residue difference is essential; distinct raw byte strings are insufficient. -/
theorem extract_response {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (C : Component F A) (p r : A) (c d s t : F)
    (hs : ResponseRelation C p r c s) (ht : ResponseRelation C p r d t)
    (hne : c - d ≠ 0) :
    ((c - d)⁻¹ * (s - t)) • C.generator = p := by
  have hdelta : (s - t) • C.generator = (c - d) • p := by
    simp only [sub_smul, ResponseRelation] at *
    rw [hs, ht]
    abel
  rw [mul_smul, hdelta, ← mul_smul, inv_mul_cancel₀ hne, one_smul]

/-- If the public key is xG, faithfulness identifies the extracted scalar with x. -/
theorem extract_secret {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (C : Component F A) (x : F) (r : A) (c d s t : F)
    (hs : ResponseRelation C (x • C.generator) r c s)
    (ht : ResponseRelation C (x • C.generator) r d t) (hne : c - d ≠ 0) :
    (c - d)⁻¹ * (s - t) = x := by
  have h := extract_response C (x • C.generator) r c d s t hs ht hne
  apply sub_eq_zero.mp
  apply C.faithful
  simp only [sub_smul, h, sub_self]

variable {F₁ F₂ A₁ A₂ : Type}
variable [Field F₁] [Field F₂] [AddCommGroup A₁] [AddCommGroup A₂]
variable [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Fixed hash, keys, context, message and reconstructed commitments fix the raw
challenge. Thus a fixed-hash extraction premise with two distinct challenges would
be impossible; useful forks require a separate oracle argument. -/
theorem fixed_hash_challenge_unique (C : Construction F₁ F₂ A₁ A₂)
    (p₁ : A₁) (p₂ : A₂) (ctx msg : Bytes) (s t : Signature F₁ F₂)
    (hs : C.verifyAlgebraic p₁ p₂ ctx msg s = .ok ())
    (ht : C.verifyAlgebraic p₁ p₂ ctx msg t = .ok ())
    (hr : C.commitments p₁ p₂ s = C.commitments p₁ p₂ t) :
    s.challenge = t.challenge := by
  unfold Construction.verifyAlgebraic at hs ht
  simp only [hr] at hs
  split_ifs at hs ht; simp_all
end DCS
