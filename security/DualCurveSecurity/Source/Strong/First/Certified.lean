module

public import DualCurveSecurity.Source.Strong.First.Theorem
public import DualCurveSecurity.OrderPrimality

@[expose] public section
namespace DualCurveSecurity.Source.Strong.First
open OrderPrimality

theorem theorem_suf_K₁_certified :
    type_of% (@theorem_suf_K₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₁ factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₁_queries_certified :
    type_of% (@theorem_suf_K₁_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₁_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₁_zero_queries_certified :
    type_of% (@theorem_suf_K₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₁_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₁_with_budget_certified :
    type_of% (@theorem_suf_K₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₁_with_budget factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_certified :
    type_of% (@theorem_suf_L₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁ factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_queries_certified :
    type_of% (@theorem_suf_L₁_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_zero_queries_certified :
    type_of% (@theorem_suf_L₁_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_with_budget_certified :
    type_of% (@theorem_suf_L₁_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Source.Strong.First
