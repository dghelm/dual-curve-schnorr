module

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Companion.Second.FailureAccumulation
public import DualCurveSecurity.Companion.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed

theorem main_signingGood (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (hy : y ≠ 0) (out : Output A₂) (h : out ∈ support (main P adv y)) :
    SigningGood P y out.state := by
  rw [main] at h
  obtain ⟨x₁, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨result, hresult, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨last, hlast, hout⟩ := mem_support_bind_peel _ _ h
  rw [support_pure, Set.mem_singleton_iff] at hout
  subst out
  have hi := simulateQ_run_preservesInv _ (SigningGood P y)
    ((base_signingGood P y true).add (fun m => sign_signingGood P x₁ y hy m))
    (adv.main (x₁.val • P.first.generator, y) x₁.val) {} (signingGood_empty P y) result hresult
  exact simulateQ_run_preservesInv _ (SigningGood P y) (base_signingGood P y false) _ _ hi last hlast


end DualCurveSecurity.Companion.Second
