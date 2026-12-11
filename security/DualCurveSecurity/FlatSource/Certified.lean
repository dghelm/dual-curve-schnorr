module
public import DualCurveSecurity.FlatSource.First
public import DualCurveSecurity.FlatSource.Second
public import DualCurveSecurity.OrderPrimality

@[expose] public section
namespace DualCurveSecurity.FlatSource
open OrderPrimality

namespace First

theorem theorem_A₁_certified :
    type_of% (@theorem_A₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_A₁ factPrimeN₁ factPrimeN₂

theorem theorem_B₁_certified :
    type_of% (@theorem_B₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_B₁ factPrimeN₁ factPrimeN₂

theorem theorem_C₁_certified :
    type_of% (@theorem_C₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_C₁ factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₁_certified :
    type_of% (@theorem_suf_L₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₁ factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₁_certified :
    type_of% (@theorem_suf_K₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₁ factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₁_certified :
    type_of% (@theorem_suf_B₁ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₁ factPrimeN₁ factPrimeN₂

end First

namespace Second

theorem theorem_A₂_certified :
    type_of% (@theorem_A₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂ factPrimeN₁ factPrimeN₂

theorem theorem_B₂_certified :
    type_of% (@theorem_B₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂ factPrimeN₁ factPrimeN₂

theorem theorem_C₂_certified :
    type_of% (@theorem_C₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂ factPrimeN₁ factPrimeN₂

theorem theorem_suf_L₂_certified :
    type_of% (@theorem_suf_L₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_L₂ factPrimeN₁ factPrimeN₂

theorem theorem_suf_K₂_certified :
    type_of% (@theorem_suf_K₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_K₂ factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₂_certified :
    type_of% (@theorem_suf_B₂ factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂ factPrimeN₁ factPrimeN₂

end Second

end DualCurveSecurity.FlatSource
