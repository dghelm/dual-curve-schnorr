module

public import DualCurveSecurity.Source.Broken.First.Theorem
public import DualCurveSecurity.OrderPrimality

@[expose] public section
namespace DualCurveSecurity.Source.Broken.First
open OrderPrimality

theorem theorem_C₁_certified :
    type_of% (@theorem_C₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_C₁ factPrimeN₁ factPrimeN₂

theorem theorem_C₁_queries_certified :
    type_of% (@theorem_C₁_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_C₁_queries factPrimeN₁ factPrimeN₂

theorem theorem_C₁_zero_queries_certified :
    type_of% (@theorem_C₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_C₁_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_C₁_with_budget_certified :
    type_of% (@theorem_C₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_C₁_with_budget factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₁_certified :
    type_of% (@theorem_suf_B₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₁ factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₁_queries_certified :
    type_of% (@theorem_suf_B₁_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₁_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₁_zero_queries_certified :
    type_of% (@theorem_suf_B₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₁_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₁_with_budget_certified :
    type_of% (@theorem_suf_B₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₁_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Source.Broken.First
