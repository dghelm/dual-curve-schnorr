module

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Companion.First.FailureAccumulation
public import DualCurveSecurity.Companion.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem main_signingGood (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) (hy : y ≠ 0) (out : Output A₁) (h : out ∈ support (main P adv y)) :
    SigningGood P y out.state := by
  rw [main] at h
  obtain ⟨x₂, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨result, hresult, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨last, hlast, hout⟩ := mem_support_bind_peel _ _ h
  rw [support_pure, Set.mem_singleton_iff] at hout
  subst out
  have hi := simulateQ_run_preservesInv _ (SigningGood P y)
    ((base_signingGood P y true).add (fun m => sign_signingGood P x₂ y hy m))
    (adv.main (y, x₂.val • P.second.generator) x₂.val) {} (signingGood_empty P y) result hresult
  exact simulateQ_run_preservesInv _ (SigningGood P y) (base_signingGood P y false) _ _ hi last hlast


end DualCurveSecurity.Companion.First
