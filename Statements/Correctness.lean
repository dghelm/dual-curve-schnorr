module

public import Scheme.Spec

@[expose] public section

namespace DCS
variable {F₁ F₂ A₁ A₂ : Type}
variable [Field F₁] [Field F₂] [AddCommGroup A₁] [AddCommGroup A₂]
variable [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Honest algebraic correctness for every deterministic transcript, with nonzero nonces.
No hash-security or unforgeability premise/conclusion is involved. -/
theorem honest_correctness (C : Construction F₁ F₂ A₁ A₂)
    (x₁ k₁ : F₁) (x₂ k₂ : F₂) (ctx msg : Bytes)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    C.verifyAlgebraic (x₁ • C.first.generator) (x₂ • C.second.generator)
      ctx msg (C.sign x₁ k₁ x₂ k₂ ctx msg) = .ok () := by
  simp only [Construction.verifyAlgebraic, Construction.commitments, Construction.sign]
  simp only [Component.reconstruct]
  simp [C.first.smul_ne_zero hk₁, C.second.smul_ne_zero hk₂]
end DCS
