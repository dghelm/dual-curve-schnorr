module

public import DualCurveSecurity.First.Reduction
public import DualCurveSecurity.ManagedROM

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleSpec OracleComp

-- Cache erasure and primitive interpretation are independent of the monitored role.
export Managed (cache cache_empty cache_combine primitive_sample primitive_focus primitive_spy)

@[simp] theorem cache_recordCombine (s : State) (b : Bytes) :
    cache (recordCombine s b) = cache s := rfl

theorem cache_first (s : State) (b : Bytes) (h : Challenge) :
    cache (recordFirst s b h true) = (cache s).cacheQuery (.inl b) h := by
  ext q
  rcases q with x | (x | x)
  · by_cases hx : x = b <;> simp [cache, recordFirst, DualCurveSecurity.Managed.Table.insert, QueryCache.cacheQuery, hx]
  · simp [cache, recordFirst, QueryCache.cacheQuery]
  · simp [cache, recordFirst, QueryCache.cacheQuery]

theorem cache_second (s : State) (b : Bytes) (h : Challenge) :
    cache { s with second := s.second.insert b h } = (cache s).cacheQuery (.inr (.inl b)) h := by
  ext q
  rcases q with x | (x | x)
  · simp [cache, QueryCache.cacheQuery]
  · by_cases hx : x = b <;> simp [cache, DualCurveSecurity.Managed.Table.insert, QueryCache.cacheQuery, hx]
  · simp [cache, QueryCache.cacheQuery]

def erasedBase (adversarial : Bool) : QueryImpl Base (StateT State ProbComp) :=
  FirstReduction.primitiveImpl.mapStateTBase (baseImpl adversarial)

/-- Administrative first-role state erases to the unchanged SPEC-order ROM. -/
theorem base_projection (a : Bool) (q : Base.Domain) (s : State) :
    Prod.map id cache <$> (erasedBase a q).run s = (HashSpec.romImpl q).run (cache s) := by
  rcases q with q | (b | (b | b))
  · simp [erasedBase, QueryImpl.mapStateTBase, baseImpl, StateT.run_monadLift,
      FirstReduction.primitiveImpl, unifFwdImpl, HasQuery.query, Functor.map_map]
  · change Prod.map id cache <$>
      simulateQ FirstReduction.primitiveImpl ((answerFirst b).run s) =
        (HashSpec.randomOracle (.inl b)).run (cache s)
    cases hc : s.first.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show cache s (.inl b) = none from hc)]
      simp [answerFirst, StateT.run_bind, privateSample, observe, hc, Functor.map_map,
        cache_first, uniformSampleImpl]
    | some h =>
      rw [QueryImpl.withCaching_run_some _ (show cache s (.inl b) = some h from hc), answerFirst_hit s b h hc]
      simp [cache, recordFirst]
  · change Prod.map id cache <$>
      simulateQ FirstReduction.primitiveImpl ((answerSecond b).run s) =
        (HashSpec.randomOracle (.inr (.inl b))).run (cache s)
    cases hc : s.second.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show cache s (.inr (.inl b)) = none from hc)]
      simp [answerSecond, StateT.run_bind, privateSample, hc, Functor.map_map,
        cache_second, uniformSampleImpl]
    | some h =>
      rw [QueryImpl.withCaching_run_some _ (show cache s (.inr (.inl b)) = some h from hc)]
      simp [answerSecond, StateT.run_bind, hc]
  · change Prod.map id cache <$>
      simulateQ FirstReduction.primitiveImpl ((answerCombine a b).run s) =
        (HashSpec.randomOracle (.inr (.inr b))).run (cache s)
    cases hc : s.combine.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show cache s (.inr (.inr b)) = none by simp [cache, hc])]
      cases a <;>
        simp [answerCombine, StateT.run_bind, privateSample, observe, hc,
          Functor.map_map, uniformSampleImpl]
      all_goals
        congr 1
        funext h
        first
        | exact Prod.ext rfl (cache_combine s b h .verification s.focusCount)
        | exact Prod.ext rfl (cache_combine s b h (.adversary s.focusCount s.trace.length) (s.focusCount+1))
    | some entry =>
      rw [QueryImpl.withCaching_run_some _ (show cache s (.inr (.inr b)) = some entry.1 by simp [cache, hc]),
        answerCombine_hit a s b entry.1 entry.2 hc]
      simp

theorem simulate_projection {V : Type} (a : Bool) (oa : OracleComp Base V) (s : State) :
    simulateQ FirstReduction.primitiveImpl ((simulateQ (baseImpl a) oa).run' s) =
      (simulateQ HashSpec.romImpl oa).run' (cache s) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run']
  exact run'_simulateQ_eq_of_query_map_eq (erasedBase a) HashSpec.romImpl cache (base_projection a) oa s

end DualCurveSecurity.FirstManaged
