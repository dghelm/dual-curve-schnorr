module

public import DualCurveSecurity.Source.Reduction.Second.Leaked
public import DualCurveSecurity.OrderPrimality

@[expose] public section
namespace DualCurveSecurity.Source.Reduction.Second
open OrderPrimality

theorem theorem_A₂_certified :
    type_of% (@theorem_A₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂ factPrimeN₁ factPrimeN₂

theorem theorem_A₂_queries_certified :
    type_of% (@theorem_A₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_A₂_zero_queries_certified :
    type_of% (@theorem_A₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_A₂_with_budget_certified :
    type_of% (@theorem_A₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_with_budget factPrimeN₁ factPrimeN₂

theorem theorem_B₂_certified :
    type_of% (@theorem_B₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂ factPrimeN₁ factPrimeN₂

theorem theorem_B₂_queries_certified :
    type_of% (@theorem_B₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_B₂_zero_queries_certified :
    type_of% (@theorem_B₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_B₂_with_budget_certified :
    type_of% (@theorem_B₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Source.Reduction.Second
