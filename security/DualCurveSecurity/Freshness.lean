module

public import DualCurveSecurity.LocalHazards
public import DualCurveSecurity.ManagedOracle

@[expose] public section
namespace DualCurveSecurity.Managed
open DCS OracleComp ENNReal

/-- A finite table can be hit only at one of its recorded keys. The atom
bound is taken before the draw and may be specialized after an adaptive prefix. -/
theorem table_hit_le {V W : Type} [SampleableType V] (t : Table W) (f : V → Bytes)
    (atom : ℝ≥0∞) (h : ∀ b, Pr{let v ← $ᵗ V}[f v = b] ≤ atom) :
    Pr{let v ← $ᵗ V}[(t.lookup (f v)).isSome] ≤ (t.keys.length : ℝ≥0∞) * atom := by
  have hb := prEvent_exists_le_card_mul ($ᵗ V)
    (fun i : Fin t.keys.length => fun v => f v = t.keys[i]) (fun i => h t.keys[i])
  refine (prEvent_mono ($ᵗ V) _
    (fun v => ∃ i : Fin t.keys.length, f v = t.keys[i]) (fun v hv => ?_)).trans ?_
  · cases hc : t.lookup (f v) with
    | none => simp [hc] at hv
    | some w =>
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (t.lookup_mem_keys (f v) w hc)
      exact ⟨i, hi.symm⟩
  · simpa only [Fintype.card_fin, Nat.card_eq_fintype_card] using hb

theorem old_inner_input {F A : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup A] [Module F A] (C : Component F A)
    (hcyc : Function.Injective (fun x : F => x • C.generator))
    {w : Nat} (enc : PointEncoding A w) (p : A) (m : Message)
    (hp : p ≠ 0) (hm : inDomain m) (t : Table Challenge) :
    Pr{let k ← $ᵗ (Nonzero F)}[(t.lookup (innerInput enc (k.val • C.generator) p m)).isSome] ≤
      (t.values.length : ℝ≥0∞) / ((Fintype.card F - 1 : Nat) : ℝ≥0∞) := by
  simpa only [t.keys_values_length, div_eq_mul_inv] using
    table_hit_le t (fun k : Nonzero F => innerInput enc (k.val • C.generator) p m)
      (((Fintype.card F - 1 : Nat) : ℝ≥0∞)⁻¹)
      (inner_input_predictability C hcyc enc p m hp hm)

theorem old_combine_input {A B : Type} [Zero A] [Zero B]
    (enc₁ : PointEncoding A 33) (enc₂ : PointEncoding B 67) (p : A) (q : B)
    (h₁ : Challenge) (t : Table (Challenge × Origin)) :
    Pr{let h₂ ← $ᵗ Challenge}[(t.lookup (combineInput enc₁ enc₂ p q h₁ h₂)).isSome] ≤
      (t.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have hi : Function.Injective (fun h₂ => combineInput enc₁ enc₂ p q h₁ h₂) := by
    intro a b hab
    apply (Encoding.raw_challenge_eq a b).mpr
    exact List.append_cancel_left hab
  have hatom : ∀ b, Pr{let h₂ ← $ᵗ Challenge}[combineInput enc₁ enc₂ p q h₁ h₂ = b] ≤
      (2^256 : ℝ≥0∞)⁻¹ := by
    intro b
    simpa only [Nat.card_eq_fintype_card, challenge_card, Nat.cast_pow, Nat.cast_ofNat] using
      SampleableType.prEvent_uniformSample_apply_eq_le hi b
  simpa only [div_eq_mul_inv] using table_hit_le t _ _ hatom

end DualCurveSecurity.Managed
