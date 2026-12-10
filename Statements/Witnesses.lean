module

public import Scheme.Toy
public import Statements.Extraction

@[expose] public section
namespace DCS
/-- Both component response-pair premises are simultaneously satisfiable for
external challenges 1 and 2, fixed commitments, and fixed keys. This is not a
pair of fixed-hash verifier acceptances. -/
theorem toy_extraction_witness :
    ResponseRelation Toy.first (7 • Toy.first.generator) (11 • Toy.first.generator) 1 18 ∧
    ResponseRelation Toy.first (7 • Toy.first.generator) (11 • Toy.first.generator) 2 25 ∧
    (1 - 2 : Toy.F₁) ≠ 0 ∧
    ResponseRelation Toy.second (13 • Toy.second.generator) (17 • Toy.second.generator) 1 30 ∧
    ResponseRelation Toy.second (13 • Toy.second.generator) (17 • Toy.second.generator) 2 43 ∧
    (1 - 2 : Toy.F₂) ≠ 0 := by unfold ResponseRelation; decide

/-- Distinct raw challenges can coincide modulo the actual secp256k1 order. -/
theorem real_challenge_residue_collision :
    ∃ e f : Challenge, e ≠ f ∧ RealEnvelope.reduce₁ e = RealEnvelope.reduce₁ f := by
  let e : Challenge := ⟨encodeBE 32 0, by simp⟩
  let f : Challenge := ⟨encodeBE 32 RealEnvelope.n₁, by simp⟩
  have he : e.value = 0 := by
    exact decodeBE_encodeBE 32 0 (by decide)
  have hf : f.value = RealEnvelope.n₁ := by
    exact decodeBE_encodeBE 32 RealEnvelope.n₁ (by decide)
  refine ⟨e, f, ?_, ?_⟩
  · intro h
    have := congrArg Challenge.value h
    rw [he, hf] at this
    exact (by decide : (0 : Nat) ≠ RealEnvelope.n₁) this
  · simp [RealEnvelope.reduce₁, he, hf]
end DCS

namespace DCS
/-- SHA challenges fit below P-521's actual order, so its reduction is the identity
on natural representatives. This is a numeric order statement, not curve correctness. -/
theorem real_second_reduction_identity (e : Challenge) :
    (RealEnvelope.reduce₂ e).val = e.value := by
  have hb : e.value < 256^32 := by
    simpa [Challenge.value, e.width] using intBE_bound e.bytes
  exact ZMod.val_natCast_of_lt (lt_trans hb (by decide))

/-- The executable toy additive groups have the stated prime cardinalities. -/
theorem toy_prime_orders :
    Nat.card Toy.F₁ = 65521 ∧ Nat.card Toy.F₂ = 4294967291 ∧
    Nat.Prime 65521 ∧ Nat.Prime 4294967291 := by
  exact ⟨by simp [Toy.F₁], by simp [Toy.F₂], (inferInstance : Fact (Nat.Prime 65521)).out,
    (inferInstance : Fact (Nat.Prime 4294967291)).out⟩
end DCS
