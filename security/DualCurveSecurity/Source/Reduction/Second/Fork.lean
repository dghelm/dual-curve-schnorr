module

public import DualCurveSecurity.Source.Reduction.Second.Reachability

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def acceptance (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) (y : A₂) : ℝ≥0∞ :=
  Pr{let out ← main P adv y}[(selector qb out).isSome]

/-- Concrete source fork bound, with no reachability premise. This alone is not
an accepted-game bound: T1 and extraction must still be composed. -/
theorem source_fork_probability (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) (y : A₂) :
    acceptance P adv qb y * (acceptance P adv qb y / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let r ← fork P adv qb y}[r.isSome] := by
  have h := le_prEvent_isSome_contextFork (main P adv y) (fun _ => qb)
    focusIndex (selector qb) (main_pathCfReachable P adv y qb)
  have hc : Fintype.card (FocusSpec.Range focusIndex) = 2^256 := challenge_card
  simpa only [acceptance, prEvent_isSome_eq_sum, hc, Nat.cast_pow, Nat.cast_ofNat, fork] using h

end DualCurveSecurity.Source.Reduction.Second
