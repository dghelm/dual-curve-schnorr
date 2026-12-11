module

public import DualCurveSecurity.Source.Reduction.Second.Probability
public import DualCurveSecurity.OrderPrimality

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleComp OracleSpec ENNReal
open scoped DualCurveSecurity.OrderPrimality
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- T2+T3 with the real scalar-order primality certificates. This is a source
selection bound. TheoremCertified supplies the full accepted-game statements. -/
theorem solver_bound_certified (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) :
    sourceAcceptance P adv qb * (sourceAcceptance P adv qb / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := solver_bound P adv qb

end DualCurveSecurity.Source.Reduction.Second
