module

public import DualCurveSecurity.Source.Reduction.First.Leaked
public import DualCurveSecurity.OrderPrimality

@[expose] public section
namespace DualCurveSecurity.Source.Reduction.First
open OrderPrimality

theorem theorem_A₁_certified :
    type_of% (@theorem_A₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_A₁ factPrimeN₁ factPrimeN₂

theorem theorem_A₁_queries_certified :
    type_of% (@theorem_A₁_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₁_queries factPrimeN₁ factPrimeN₂

theorem theorem_A₁_zero_queries_certified :
    type_of% (@theorem_A₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₁_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_A₁_with_budget_certified :
    type_of% (@theorem_A₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_A₁_with_budget factPrimeN₁ factPrimeN₂

theorem theorem_B₁_certified :
    type_of% (@theorem_B₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_B₁ factPrimeN₁ factPrimeN₂

theorem theorem_B₁_queries_certified :
    type_of% (@theorem_B₁_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_B₁_queries factPrimeN₁ factPrimeN₂

theorem theorem_B₁_zero_queries_certified :
    type_of% (@theorem_B₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_B₁_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_B₁_with_budget_certified :
    type_of% (@theorem_B₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_B₁_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Source.Reduction.First
