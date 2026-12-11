module

public import DualCurveSecurity.FlatSource.Address
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

@[expose] public section
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp

/-- Rename every hash request and forward every private sampling request. -/
def routeBase : QueryImpl Flat.Base (OracleComp Flat.Base)
  | .inl n => HasQuery.query (spec := Flat.Base) (.inl n)
  | .inr b => Flat.queryHash (routeAddress b)

def pullCache (c : Flat.HashSpec.QueryCache) : Flat.HashSpec.QueryCache :=
  ⟨fun b => c (routeAddress b)⟩

theorem pull_update (c : Flat.HashSpec.QueryCache) (b : Bytes) (e : Challenge) :
    pullCache (c.cacheQuery (routeAddress b) e) = (pullCache c).cacheQuery b e := by
  apply QueryCache.ext
  intro x
  by_cases hx : x = b
  · subst x; simp [pullCache]
  · simp only [pullCache,QueryCache.cacheQuery_of_ne _ _ (fun h => hx (routeAddress_injective h)),
      QueryCache.cacheQuery_of_ne _ _ hx]

theorem route_query (b : Bytes) (c : Flat.HashSpec.QueryCache) :
    Prod.map id pullCache <$> (Flat.HashSpec.randomOracle (routeAddress b)).run c =
      (Flat.HashSpec.randomOracle b).run (pullCache c) := by
  rw [randomOracle.run_eq,randomOracle.run_eq]
  rw [show (pullCache c) b = c (routeAddress b) from rfl]
  cases hc : c (routeAddress b) <;> simp only [map_bind,map_pure,Prod.map_apply,id_eq,pull_update]

theorem route_step (q : Flat.Base.Domain) (c : Flat.HashSpec.QueryCache) :
    Prod.map id pullCache <$> ((Flat.HashSpec.romImpl ∘ₛ routeBase) q).run c =
      (Flat.HashSpec.romImpl q).run (pullCache c) := by
  cases q with
  | inl n => simp [routeBase,QueryImpl.apply_compose]; rfl
  | inr b =>
    simpa only [QueryImpl.apply_compose,routeBase,Flat.queryHash,HasQuery.query,simulateQ_spec_query,OracleSpec.romImpl_apply_inr] using route_query b c

/-- Exact whole-program reindexing for one lazy table; no finite byte-domain
assumption or surjectivity premise is needed. -/
theorem route_run {V : Type} (oa : OracleComp Flat.Base V) (c : Flat.HashSpec.QueryCache) :
    (simulateQ Flat.HashSpec.romImpl (simulateQ routeBase oa)).run' c =
      (simulateQ Flat.HashSpec.romImpl oa).run' (pullCache c) := by
  rw [← QueryImpl.simulateQ_compose]
  exact run'_simulateQ_eq_of_query_map_eq _ _ pullCache route_step oa c

theorem advantage_route (oa : OracleComp Flat.Base Bool) :
    Flat.advantage (simulateQ routeBase oa) = Flat.advantage oa := by
  unfold Flat.advantage Flat.runtime
  rw [ProbCompRuntime.rom_evalDist,ProbCompRuntime.rom_evalDist]
  rw [route_run]
  rfl

end DualCurveSecurity.FlatSource
