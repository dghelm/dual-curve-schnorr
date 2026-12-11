module

public import DualCurveSecurity.Source.Reduction.First.Reachability

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def acceptance (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁) : ℝ≥0∞ :=
  Pr{let out ← main P adv y}[(selector qb out).isSome]

/-- Concrete source fork bound, with no reachability premise. This alone is not
an accepted-game bound: T1 and extraction must still be composed. -/
theorem source_fork_probability (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁) :
    acceptance P adv qb y * (acceptance P adv qb y / (qb + 1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let r ← fork P adv qb y}[r.isSome] := by
  have h := ResidueFork.le_prEvent_secp256k1_residueFork (main P adv y) (fun _ => qb)
    focusIndex (selector qb) (Equiv.refl Challenge) (main_pathCfReachable P adv y qb)
  have hφ : RealEnvelope.reduce₁ ∘ Equiv.refl Challenge = RealEnvelope.reduce₁ := rfl
  rw [hφ] at h
  simpa only [acceptance, fork, richFork, prEvent_map, Option.isSome_map] using h

end DualCurveSecurity.Source.Reduction.First
