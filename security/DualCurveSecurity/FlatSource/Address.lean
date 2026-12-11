module

public import DualCurveSecurity.Flat.Adapter

@[expose] public section
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp

/-- Injective routing of arbitrary raw-oracle byte inputs into the existing
flat role. Short inputs have a disjoint image; long ones gain the framing. -/
def routeAddress (b : Bytes) : Bytes :=
  if b.length < 200 then b else b.take 200 ++ messageBlock [] (b.drop 200)

/-- A total left inverse. No parsing of adversarial point fields is assumed. -/
def unrouteAddress (b : Bytes) : Bytes :=
  if b.length < 200 then b else b.take 200 ++ b.drop 212

theorem unroute_route (b : Bytes) : unrouteAddress (routeAddress b) = b := by
  by_cases hs : b.length < 200
  · simp [routeAddress,unrouteAddress,hs]
  · have hlen : (b.take 200).length = 200 := by simp; omega
    have hh : ¬ (b.take 200 ++ messageBlock [] (b.drop 200)).length < 200 := by
      simp [messageBlock,hlen]
    simp only [routeAddress,hs,↓reduceIte,unrouteAddress,hh]
    simp [messageBlock,hlen,List.drop_append,List.drop_eq_nil_iff.mpr (show (b.take 200).length ≤ 212 by omega),List.drop_eq_nil_iff.mpr (show (encodeBE 4 0).length ≤ 12 by simp)]

theorem routeAddress_injective : Function.Injective routeAddress := by
  intro a b h
  simpa only [unroute_route] using congrArg unrouteAddress h

theorem route_fields (headBytes msg : Bytes) (hp : headBytes.length = 200) :
    routeAddress (headBytes ++ msg) = headBytes ++ messageBlock [] msg := by
  simp [routeAddress,hp]

end DualCurveSecurity.FlatSource
