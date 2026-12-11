module

public import DualCurveSecurity.Scheme
public import Statements.Codec

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong
open DCS

/-- Equal reconstructed nonces and the same raw challenge determine the
responses. No nonzero-residue hypothesis is needed. -/
theorem response_eq_of_reconstructed_eq {F A : Type} [Field F] [AddCommGroup A]
    [Module F A] (C : Component F A) (y : A) (c s t : F)
    (h : s • C.generator - c • y = t • C.generator - c • y) : s = t := by
  have hs : (s - t) • C.generator = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa only [sub_add_cancel] using congrArg (fun r => r + c • y) h
  exact sub_eq_zero.mp (C.faithful _ hs)

/-- The accepted 130-byte encoding has no scalar-range or leading-byte alias. -/
theorem bytes_eq_of_decoded_signature_eq (a b : Bytes) (s : Signature F₁ F₂)
    (ha : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ a = .ok s)
    (hb : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ b = .ok s) : a = b :=
  (accepted_encoding_canonical _ _ a s ha).symm.trans
    (accepted_encoding_canonical _ _ b s hb)


variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Conditional uniqueness, not uniqueness of randomized signatures per message. -/
theorem signature_eq_of_reconstructed_eq (P : Suite A₁ A₂) (pk : A₁ × A₂)
    (s t : Signature F₁ F₂) (he : s.challenge = t.challenge)
    (hr : P.reconstructed pk s = P.reconstructed pk t) : s = t := by
  have h₁ := congrArg Prod.fst hr
  have h₂ := congrArg Prod.snd hr
  simp only [Suite.reconstructed, he] at h₁ h₂
  have hs₁ := response_eq_of_reconstructed_eq P.first pk.1 _ _ _ h₁
  have hs₂ := response_eq_of_reconstructed_eq P.second pk.2 _ _ _ h₂
  cases s
  cases t
  simp_all

/-- This also covers raw e=0 and e=n₁: equal challenges cancel, so extraction
of a challenge difference is irrelevant to uniqueness of an already fixed e. -/
theorem canonical_bytes_eq (P : Suite A₁ A₂) (pk : A₁ × A₂) (a b : Bytes)
    (s t : Signature F₁ F₂)
    (ha : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ a = .ok s)
    (hb : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ b = .ok t)
    (he : s.challenge = t.challenge) (hr : P.reconstructed pk s = P.reconstructed pk t) :
    a = b := by
  have ht := signature_eq_of_reconstructed_eq P pk s t he hr
  exact bytes_eq_of_decoded_signature_eq a b s ha (ht ▸ hb)

end DualCurveSecurity.Strong
