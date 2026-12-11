module

public import DualCurveSecurity.First.ManagedOracle
public import DualCurveSecurity.Freshness

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp ENNReal

export Managed (table_hit_le old_inner_input)

/-- Varying the middle h₁ field is injective even with arbitrary fixed point
encodings and a fixed h₂ suffix. No distributional premise on the residue is used. -/
theorem old_combine_input {A B : Type} [Zero A] [Zero B]
    (enc₂ : PointEncoding B 67) (enc₁ : PointEncoding A 33) (p₂ : B) (p₁ : A)
    (h₂ : Challenge) (t : Table (Challenge × Origin)) :
    Pr{let h₁ ← $ᵗ Challenge}[(t.lookup (combineInput enc₁ enc₂ p₁ p₂ h₁ h₂)).isSome] ≤
      (t.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have hi : Function.Injective (fun h₁ => combineInput enc₁ enc₂ p₁ p₂ h₁ h₂) := by
    intro a b hab
    apply (Encoding.raw_challenge_eq a b).mpr
    exact List.append_cancel_left (List.append_cancel_right hab)
  have hatom : ∀ b, Pr{let h₁ ← $ᵗ Challenge}[combineInput enc₁ enc₂ p₁ p₂ h₁ h₂ = b] ≤
      (2^256 : ℝ≥0∞)⁻¹ := by
    intro b
    simpa only [Nat.card_eq_fintype_card, challenge_card, Nat.cast_pow, Nat.cast_ofNat] using
      SampleableType.prEvent_uniformSample_apply_eq_le hi b
  simpa only [div_eq_mul_inv] using table_hit_le t _ _ hatom

end DualCurveSecurity.FirstManaged
