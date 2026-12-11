module

public import DualCurveSecurity.Source.Strong.Second.Theorem
public import DualCurveSecurity.OrderPrimality

@[expose] public section
namespace DualCurveSecurity.Source.Strong.Second
open OrderPrimality

theorem theorem_suf_K₂_certified :
    type_of% (@theorem_suf_K₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₂ factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₂_queries_certified :
    type_of% (@theorem_suf_K₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₂_zero_queries_certified :
    type_of% (@theorem_suf_K₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₂_with_budget_certified :
    type_of% (@theorem_suf_K₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₂_with_budget factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_certified :
    type_of% (@theorem_suf_L₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂ factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_queries_certified :
    type_of% (@theorem_suf_L₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_zero_queries_certified :
    type_of% (@theorem_suf_L₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_with_budget_certified :
    type_of% (@theorem_suf_L₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Source.Strong.Second
