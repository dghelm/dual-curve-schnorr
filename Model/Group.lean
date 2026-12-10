module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Abstract components use separate field and point types. No curve implementation or
cryptographic security hypothesis is supplied by this interface. -/
namespace DCS

structure Component (F A : Type) [Field F] [AddCommGroup A] [Module F A] where
  generator : A
  generator_ne : generator ≠ 0
  /-- Faithfulness on the generator, needed for key/nonce validity and extraction. -/
  faithful : ∀ a : F, a • generator = 0 → a = 0

namespace Component
variable {F A : Type} [Field F] [AddCommGroup A] [Module F A]

theorem smul_ne_zero (C : Component F A) {a : F} (ha : a ≠ 0) :
    a • C.generator ≠ 0 := fun h => ha (C.faithful a h)

theorem reconstruct (C : Component F A) (k c x : F) :
    (k + c * x) • C.generator - c • (x • C.generator) = k • C.generator := by
  simp [add_smul, mul_smul]

end Component
end DCS
