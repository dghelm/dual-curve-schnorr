module

public import DualCurveSecurity.Sampling
public import DualCurveSecurity.Encoding
public import DualCurveSecurity.Fixing

@[expose] public section
namespace DualCurveSecurity
open DCS OracleComp ENNReal

/-- A fresh raw challenge hits any list of fixed byte strings with at most one
challenge atom per target, including malformed strings and repeated targets. -/
theorem challenge_hits_list (targets : List Bytes) :
    Pr{let e ← $ᵗ Challenge}[e.bytes ∈ targets] ≤
      (targets.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have hinj : Function.Injective Challenge.bytes := by
    intro a b h
    exact (Encoding.raw_challenge_eq a b).mpr h
  have h := prEvent_exists_le_card_mul ($ᵗ Challenge)
    (fun i : Fin targets.length => fun e => e.bytes = targets[i])
    (fun i => SampleableType.prEvent_uniformSample_apply_eq_le hinj targets[i])
  have he : ∀ e : Challenge, e.bytes ∈ targets ↔
      ∃ i : Fin targets.length, e.bytes = targets[i] := by
    intro e
    rw [List.mem_iff_get]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
  simp_rw [← he] at h
  simpa only [Fintype.card_fin, Nat.card_eq_fintype_card, challenge_card,
    Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv] using h

/-- Fixed-key, fixed-message serialization preserves nonzero commitment
predictability. This is a local pre-query bound, not a bound conditioned on a
later signing or fork success event. -/
theorem inner_input_predictability {F A : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup A] [Module F A] (C : Component F A)
    (hcyc : Function.Injective (fun x : F => x • C.generator))
    {w : Nat} (enc : PointEncoding A w) (p : A) (m : Message)
    (hp : p ≠ 0) (hm : inDomain m) (target : Bytes) :
    Pr{let k ← $ᵗ (Nonzero F)}[innerInput enc (k.val • C.generator) p m = target] ≤
      ((Fintype.card F - 1 : Nat) : ℝ≥0∞)⁻¹ := by
  have hi : Function.Injective (fun k : Nonzero F => innerInput enc (k.val • C.generator) p m) := by
    intro k l he
    apply Subtype.ext
    exact hcyc (Encoding.innerInput_injective enc _ p _ p m m
      (C.smul_ne_zero k.property) hp (C.smul_ne_zero l.property) hp hm hm he).1
  simpa only [Nat.card_eq_fintype_card, Sampling.nonzero_card] using
    SampleableType.prEvent_uniformSample_apply_eq_le hi target

/-- Deterministic ingredient excluding a Sign-programmed combiner point from
a fresh-message forgery: equal surviving digest fields outside collisions force
the signed and forged messages to coincide. -/
theorem inner_message_eq_of_no_collision {A : Type} [Zero A] {w : Nat}
    (enc : PointEncoding A w) (r p r' p' : A) (m m' : Message)
    (hr : r ≠ 0) (hp : p ≠ 0) (hr' : r' ≠ 0) (hp' : p' ≠ 0)
    (hm : inDomain m) (hm' : inDomain m')
    (t : Fixing.Trace Bytes Bytes) (a b : Nat) (h : Bytes)
    (ha : t[a]? = some (.inner (innerInput enc r p m) h))
    (hb : t[b]? = some (.inner (innerInput enc r' p' m') h))
    (hc : ¬ Fixing.InnerCollision t) : m = m' := by
  have he : innerInput enc r p m = innerInput enc r' p' m' := by
    by_contra hn
    exact hc ⟨a, b, _, _, h, ha, hb, hn⟩
  exact (Encoding.innerInput_injective enc r p r' p' m m' hr hp hr' hp' hm hm' he).2.2

end DualCurveSecurity
