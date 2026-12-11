module

public import DualCurveSecurity.Source.Broken.Second.Theorem
public import DualCurveSecurity.OrderPrimality

@[expose] public section
namespace DualCurveSecurity.Source.Broken.Second
open OrderPrimality

theorem theorem_C₂_certified :
    type_of% (@theorem_C₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂ factPrimeN₁ factPrimeN₂

theorem theorem_C₂_queries_certified :
    type_of% (@theorem_C₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_C₂_zero_queries_certified :
    type_of% (@theorem_C₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_C₂_with_budget_certified :
    type_of% (@theorem_C₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂_with_budget factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₂_certified :
    type_of% (@theorem_suf_B₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂ factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₂_queries_certified :
    type_of% (@theorem_suf_B₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₂_zero_queries_certified :
    type_of% (@theorem_suf_B₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₂_with_budget_certified :
    type_of% (@theorem_suf_B₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Source.Broken.Second
