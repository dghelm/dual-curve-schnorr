module

public import DualCurveSecurity.Transcript

@[expose] public section
namespace DualCurveSecurity.Encoding
open DCS

theorem raw_challenge_eq (e f : Challenge) : e = f ↔ e.bytes = f.bytes := by
  constructor
  · exact congrArg Challenge.bytes
  · cases e with
    | mk a ha =>
      cases f with
      | mk b hb =>
        intro h
        cases h
        rfl

theorem split_fixed_prefix (a b c d : Bytes) (w : Nat)
    (ha : a.length = w) (hc : c.length = w) (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have hp := congrArg (List.take w) h
  have hta : (a ++ b).take w = a := by simp [← ha]
  have htc : (c ++ d).take w = c := by simp [← hc]
  have hac : a = c := hta.symm.trans (hp.trans htc)
  exact ⟨hac, List.append_cancel_left (hac ▸ h)⟩

/-- The final message is a suffix, so only the context length prefix needs its
representability premise for injectivity; SPEC supplies a stronger domain. -/
theorem messageBlock_injective (a b : Message)
    (ha : a.1.length < 2^32) (hb : b.1.length < 2^32)
    (h : messageBlock a.1 a.2 = messageBlock b.1 b.2) : a = b := by
  have hp := congrArg (List.take 4) h
  have he : encodeBE 4 a.1.length = encodeBE 4 b.1.length := by
    simpa [messageBlock, List.append_assoc] using hp
  have hl := congrArg intBE he
  have ha' : a.1.length < 256^4 := by simpa using ha
  have hb' : b.1.length < 256^4 := by simpa using hb
  simp only [decodeBE_encodeBE _ _ ha', decodeBE_encodeBE _ _ hb'] at hl
  have ht : a.1 ++ encodeBE 8 a.2.length ++ a.2 =
      b.1 ++ encodeBE 8 b.2.length ++ b.2 := by
    unfold messageBlock at h
    rw [hl] at h
    simp only [List.append_assoc] at h ⊢
    exact List.append_cancel_left h
  have hc := congrArg (List.take a.1.length) ht
  have hc' : a.1 = b.1 := by simpa [List.append_assoc, hl] using hc
  have hm : a.2 = b.2 := by
    rw [hc'] at ht
    have hh := List.append_cancel_left (show b.1 ++ (encodeBE 8 a.2.length ++ a.2) =
        b.1 ++ (encodeBE 8 b.2.length ++ b.2) by simpa [List.append_assoc] using ht)
    simpa using congrArg (List.drop 8) hh
  exact Prod.ext hc' hm

theorem innerInput_injective {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    (r p r' p' : A) (m m' : Message)
    (hr : r ≠ 0) (hp : p ≠ 0) (hr' : r' ≠ 0) (hp' : p' ≠ 0)
    (hm : inDomain m) (hm' : inDomain m')
    (h : innerInput enc r p m = innerInput enc r' p' m') :
    r = r' ∧ p = p' ∧ m = m' := by
  have h₁ := split_fixed_prefix (enc.encode r) (enc.encode p ++ messageBlock m.1 m.2)
    (enc.encode r') (enc.encode p' ++ messageBlock m'.1 m'.2) w
    (enc.length r hr) (enc.length r' hr') (by simpa [innerInput, List.append_assoc] using h)
  have h₂ := split_fixed_prefix (enc.encode p) (messageBlock m.1 m.2)
    (enc.encode p') (messageBlock m'.1 m'.2) w (enc.length p hp) (enc.length p' hp') h₁.2
  exact ⟨enc.injective r r' hr hr' h₁.1, enc.injective p p' hp hp' h₂.1,
    messageBlock_injective m m' hm.1 hm'.1 h₂.2⟩

theorem combineInput_injective {A B : Type} [Zero A] [Zero B]
    (ea : PointEncoding A 33) (eb : PointEncoding B 67)
    (p p' : A) (q q' : B) (u v u' v' : Challenge)
    (hp : p ≠ 0) (hp' : p' ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : combineInput ea eb p q u v = combineInput ea eb p' q' u' v') :
    p = p' ∧ q = q' ∧ u = u' ∧ v = v' := by
  have h₁ := split_fixed_prefix (ea.encode p) (eb.encode q ++ u.bytes ++ v.bytes)
    (ea.encode p') (eb.encode q' ++ u'.bytes ++ v'.bytes) 33
    (ea.length p hp) (ea.length p' hp') (by simpa [combineInput, List.append_assoc] using h)
  have h₂ := split_fixed_prefix (eb.encode q) (u.bytes ++ v.bytes)
    (eb.encode q') (u'.bytes ++ v'.bytes) 67 (eb.length q hq) (eb.length q' hq')
    (by simpa [List.append_assoc] using h₁.2)
  have h₃ := split_fixed_prefix u.bytes v.bytes u'.bytes v'.bytes 32 u.width u'.width h₂.2
  exact ⟨ea.injective p p' hp hp' h₁.1, eb.injective q q' hq hq' h₂.1,
    (raw_challenge_eq u u').mpr h₃.1, (raw_challenge_eq v v').mpr h₃.2⟩

theorem envelope_width (sig : Signature F₁ F₂) :
    (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ sig).length = 130 := by
  simp [encodeSignature_length, RealEnvelope.codec₁, RealEnvelope.codec₂, zmodCodec]

theorem envelope_roundtrip (sig : Signature F₁ F₂) :
    decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂
      (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ sig) = .ok sig :=
  signature_roundtrip _ _ _

end DualCurveSecurity.Encoding
