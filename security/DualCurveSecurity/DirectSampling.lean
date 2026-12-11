module

public import DualCurveSecurity.Sampling

@[expose] public section
namespace DualCurveSecurity.Sampling
open OracleComp

/-- Direct integer representation of a nonzero scalar. No field enumeration is
used by either direction. -/
def nonzeroZModEquiv (n : Nat) [NeZero n] (hn : 1 < n) :
    Fin (n - 1) ≃ Nonzero (ZMod n) where
  toFun a := ⟨((a.val + 1 : Nat) : ZMod n), by
    apply (ZMod.val_ne_zero _).mp
    rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega)]
    omega⟩
  invFun x := ⟨x.val.val - 1, by
    have := ZMod.val_lt x.val
    have := (ZMod.val_pos).mpr x.property
    omega⟩
  left_inv a := by
    apply Fin.ext
    dsimp
    rw [ZMod.val_natCast_of_lt (by have := a.isLt; omega)]
    omega
  right_inv x := by
    apply Subtype.ext
    dsimp
    have hx := (ZMod.val_pos).mpr x.property
    have hv : x.val.val - 1 + 1 = x.val.val := by omega
    rw [hv, ZMod.natCast_zmod_val]

/-- One bounded integer draw, followed by addition and a cast. This implements
the same distribution as the accepted mathematical nonzero sampler. -/
def directNonzero (n : Nat) [NeZero n] (hn : 1 < n) : ProbComp (Nonzero (ZMod n)) :=
  haveI : NeZero (n - 1) := ⟨by omega⟩
  nonzeroZModEquiv n hn <$> ($ᵗ (Fin (n - 1)))

theorem directNonzero_uniform (n : Nat) [NeZero n] [Nontrivial (ZMod n)] (hn : 1 < n) :
    directNonzero n hn =ᵈ ($ᵗ (Nonzero (ZMod n))) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective
    (nonzeroZModEquiv n hn).bijective

end DualCurveSecurity.Sampling
