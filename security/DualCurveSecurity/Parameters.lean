module

public import DualCurveSchnorr
public import VCVio.OracleComp.Constructions.SampleableType

@[expose] public section
namespace DualCurveSecurity

open DCS

/-- Raw bytes are uniformly sampled by their integer encoding, not by enumerating
the challenge type. The inverse laws are the core's checked byte codec laws. -/
def challengeEquiv : Challenge ≃ Fin (256^32) where
  toFun e := ⟨e.value, by simpa [Challenge.value, e.width] using intBE_bound e.bytes⟩
  invFun e := ⟨encodeBE 32 e.val, by simp⟩
  left_inv e := by
    cases e with
    | mk bs hw =>
      simpa [hw, Challenge.value] using encodeBE_intBE bs
  right_inv e := by
    apply Fin.ext
    exact decodeBE_encodeBE 32 e.val e.isLt

instance : Finite Challenge := Finite.of_equiv _ challengeEquiv.symm
noncomputable instance : Fintype Challenge := Fintype.ofFinite _
instance : SampleableType Challenge := SampleableType.ofEquiv challengeEquiv.symm

theorem challenge_card : Fintype.card Challenge = 2^256 := by
  rw [Fintype.card_congr challengeEquiv, Fintype.card_fin]
  norm_num

abbrev Nonzero (F : Type) [Zero F] := {x : F // x ≠ 0}

instance {F : Type} [Zero F] [One F] [NeZero (1 : F)] : Nonempty (Nonzero F) :=
  ⟨⟨1, one_ne_zero⟩⟩

/-- Finite mathematical sampler; no production RNG or runtime efficiency claim. -/
noncomputable instance {F : Type} [Zero F] [Fintype F] [DecidableEq F]
    [Nonempty (Nonzero F)] : SampleableType (Nonzero F) := SampleableType.ofFintype _

/-- Total extension of an abstract point encoding. Only nonidentity points are
ever serialized by the public algorithms; the extension at zero is immaterial. -/
structure PointEncoding (A : Type) [Zero A] (width : Nat) where
  encode : A → Bytes
  length : ∀ p, p ≠ 0 → (encode p).length = width
  injective : ∀ p q, p ≠ 0 → q ≠ 0 → encode p = encode q → p = q

/-- SPEC v0.1's real-suite orders and envelope widths. Abstract groups remain
parameters. Primality and cyclicity are explicit hypotheses, not real-curve proofs. -/
abbrev F₁ := ZMod RealEnvelope.n₁
abbrev F₂ := ZMod RealEnvelope.n₂

section Suite
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable (A₁ A₂ : Type) [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

structure Suite where
  first : Component F₁ A₁
  second : Component F₂ A₂
  cyclic₁ : Function.Bijective (fun x : F₁ => x • first.generator)
  cyclic₂ : Function.Bijective (fun x : F₂ => x • second.generator)
  encoding₁ : PointEncoding A₁ 33
  encoding₂ : PointEncoding A₂ 67

end Suite

abbrev Message := Bytes × Bytes
def inDomain (m : Message) : Prop := InputLengthsValid 210 m.1.length m.2.length
instance (m : Message) : Decidable (inDomain m) := inferInstanceAs (Decidable (InputLengthsValid _ _ _))

def innerInput {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    (r p : A) (m : Message) : Bytes := enc.encode r ++ enc.encode p ++ messageBlock m.1 m.2

def combineInput {A B : Type} [Zero A] [Zero B] (ea : PointEncoding A 33)
    (eb : PointEncoding B 67) (p : A) (q : B) (h g : Challenge) : Bytes :=
  ea.encode p ++ eb.encode q ++ h.bytes ++ g.bytes

end DualCurveSecurity
