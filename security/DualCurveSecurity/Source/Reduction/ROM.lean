module

public import DualCurveSecurity.Source.Reduction.Equations
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

@[simp] theorem primitive_sample {V : Type} (p : ProbComp V) :
    simulateQ primitiveImpl (liftM p : OracleComp FocusSpec V) = p := by
  exact (QueryImpl.simulateQ_add_liftComp_left
    (QueryImpl.id' unifSpec) _ p).trans (simulateQ_id' p)

@[simp] theorem primitive_focus : simulateQ primitiveImpl
    (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge) =
      ($ᵗ Challenge) := by
  simp [HasQuery.query, primitiveImpl]
  rfl

@[simp] theorem primitive_spy (event : Spy) :
    simulateQ primitiveImpl (spyQuery event) = pure () := by
  simp [spyQuery, HasQuery.query, primitiveImpl]
  rfl

@[simp] theorem romCache_empty : ({} : State).romCache = ∅ := by
  ext b
  rfl

theorem romCache_insert (s : State) (b : Bytes) (h : Challenge) (o : Origin) :
    ({s with cache := s.cache.insert b (h, o)} : State).romCache = s.romCache.cacheQuery b h := by
  ext x
  by_cases hx : x = b <;>
    simp [State.romCache, State.lookup, QueryCache.cacheQuery, Managed.Table.insert, hx]

@[simp] theorem romCache_recordCombine (side : Survivor) (s : State) (b : Bytes) :
    (recordCombine side s b).romCache = s.romCache := rfl

def erasedBase (side : Survivor) (adv : Bool) : QueryImpl Source.Base (StateT State ProbComp) :=
  primitiveImpl.mapStateTBase (baseImpl side adv)

/-- Forgetting only metadata gives the accepted SINGLE-cache ROM handler.
This applies to every byte address, independently of its caller or shape. -/
theorem hash_projection (side : Survivor) (adv : Bool) (b : Bytes) (s : State) :
    Prod.map id State.romCache <$> simulateQ primitiveImpl ((answerHash side adv b).run s) =
      (Source.HashSpec.romImpl (.inr b)).run s.romCache := by
  change Prod.map id State.romCache <$> simulateQ primitiveImpl ((answerHash side adv b).run s) =
    (Source.HashSpec.randomOracle b).run s.romCache
  by_cases hb : b.length = 64
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [QueryImpl.withCaching_run_some _ (show s.romCache b = some cell.1 by simp [State.romCache, State.lookup, hc]),
        answerHash_64_hit side adv b s cell.1 cell.2 hb hc]
      simp
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show s.romCache b = none by simp [State.romCache, State.lookup, hc]),
        answerHash_64_miss side adv b s hb hc]
      cases adv <;> simp [fresh64, recordCombine, uniformSampleImpl]
      all_goals
        congr 1
        funext e
        exact Prod.ext rfl (romCache_insert s b e _)
  · cases hc : s.cache.lookup b with
    | some cell =>
      rw [QueryImpl.withCaching_run_some _ (show s.romCache b = some cell.1 by simp [State.romCache, State.lookup, hc]),
        answerHash_inner_hit side adv b s cell.1 cell.2 hb hc]
      simp [State.romCache, recordInner]
      rfl
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show s.romCache b = none by simp [State.romCache, State.lookup, hc]),
        answerHash_inner_miss side adv b s hb hc]
      simp [uniformSampleImpl]
      congr 1
      funext e
      exact Prod.ext rfl (romCache_insert s b e .inner)

/-- The entire base handler erases to the same one-cache ROM. -/
theorem base_projection (side : Survivor) (adv : Bool) (q : Source.Base.Domain) (s : State) :
    Prod.map id State.romCache <$> (erasedBase side adv q).run s =
      (Source.HashSpec.romImpl q).run s.romCache := by
  rcases q with n | b
  · change Prod.map id State.romCache <$>
      simulateQ primitiveImpl ((fun a => (a, s)) <$>
        (liftM (HasQuery.query (spec := unifSpec) n : ProbComp (unifSpec.Range n)) : OracleComp FocusSpec _)) =
        (fun a => (a, s.romCache)) <$> (HasQuery.query (spec := unifSpec) n : ProbComp (unifSpec.Range n))
    simp only [simulateQ_map, primitive_sample, Functor.map_map, Prod.map_apply, id_eq]
  · exact hash_projection side adv b s

theorem simulate_projection {V : Type} (side : Survivor) (adv : Bool)
    (oa : OracleComp Source.Base V) (s : State) :
    simulateQ primitiveImpl ((simulateQ (baseImpl side adv) oa).run' s) =
      (simulateQ Source.HashSpec.romImpl oa).run' s.romCache := by
  rw [QueryImpl.simulateQ_mapStateTBase_run']
  exact run'_simulateQ_eq_of_query_map_eq (erasedBase side adv) Source.HashSpec.romImpl State.romCache
    (base_projection side adv) oa s

end DualCurveSecurity.Source.Reduction
