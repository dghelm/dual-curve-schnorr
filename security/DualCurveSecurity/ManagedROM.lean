module

public import DualCurveSecurity.SecondReduction
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

@[expose] public section
namespace DualCurveSecurity.Managed
open DCS OracleSpec OracleComp

def cache (s : State) : HashSpec.QueryCache := QueryCache.ofFn fun q => match q with
  | .inl b => s.first.lookup b
  | .inr (.inl b) => s.second.lookup b
  | .inr (.inr b) => Prod.fst <$> s.combine.lookup b

@[simp] theorem cache_empty : cache ({} : State) = ∅ := by
  ext q
  rcases q with b | (b | b) <;> rfl

theorem cache_first (s : State) (b : Bytes) (h : Challenge) :
    cache { s with first := s.first.insert b h } = (cache s).cacheQuery (.inl b) h := by
  ext q
  rcases q with x | (x | x)
  · by_cases hx : x = b <;> simp [cache, Table.insert, QueryCache.cacheQuery, hx]
  · simp [cache, QueryCache.cacheQuery]
  · simp [cache, QueryCache.cacheQuery]

theorem cache_second (s : State) (b : Bytes) (h : Challenge) :
    cache (recordSecond s b h true) = (cache s).cacheQuery (.inr (.inl b)) h := by
  ext q
  rcases q with x | (x | x)
  · simp [cache, recordSecond, QueryCache.cacheQuery]
  · by_cases hx : x = b <;> simp [cache, recordSecond, Table.insert, QueryCache.cacheQuery, hx]
  · simp [cache, recordSecond, QueryCache.cacheQuery]

@[simp] theorem cache_recordCombine (s : State) (b : Bytes) :
    cache (recordCombine s b) = cache s := rfl

theorem cache_combine (s : State) (b : Bytes) (h : Challenge) (o : Origin) (n : Nat) :
    cache { recordCombine s b with combine := s.combine.insert b (h, o), focusCount := n } =
      (cache s).cacheQuery (.inr (.inr b)) h := by
  ext q
  rcases q with x | (x | x)
  · simp [cache, recordCombine, QueryCache.cacheQuery]
  · simp [cache, recordCombine, QueryCache.cacheQuery]
  · by_cases hx : x = b
    · subst x
      simp [cache, recordCombine, Table.insert, QueryCache.cacheQuery]
    · simp [cache, recordCombine, Table.insert, QueryCache.cacheQuery, hx]

@[simp] theorem primitive_sample {V : Type} (p : ProbComp V) :
    simulateQ SecondReduction.primitiveImpl (liftM p : OracleComp FocusSpec V) = p := by
  exact (QueryImpl.simulateQ_add_liftComp_left
    (QueryImpl.id' unifSpec) ((fun (_ : Spy) => pure () : QueryImpl (Spy →ₒ Unit) ProbComp) +
      (fun (_ : Unit) => $ᵗ Challenge)) p).trans (simulateQ_id' p)

@[simp] theorem primitive_focus : simulateQ SecondReduction.primitiveImpl
    (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge) =
      ($ᵗ Challenge) := by
  simp [HasQuery.query, SecondReduction.primitiveImpl]
  rfl

@[simp] theorem primitive_spy (event : Spy) :
    simulateQ SecondReduction.primitiveImpl (spyQuery event) = pure () := by
  simp [spyQuery, HasQuery.query, SecondReduction.primitiveImpl]
  rfl

def erasedBase (adversarial : Bool) : QueryImpl Base (StateT State ProbComp) :=
  SecondReduction.primitiveImpl.mapStateTBase (baseImpl adversarial)

/-- Forgetting provenance and trace bookkeeping yields exactly the accepted
three-table ROM handler, for either caller classification. -/
theorem base_projection (adversarial : Bool) (q : Base.Domain) (s : State) :
    Prod.map id cache <$> (erasedBase adversarial q).run s =
      (HashSpec.romImpl q).run (cache s) := by
  rcases q with q | (b | (b | b))
  · simp [erasedBase, QueryImpl.mapStateTBase, baseImpl, StateT.run_monadLift,
      SecondReduction.primitiveImpl, unifFwdImpl, HasQuery.query,
      Functor.map_map]
  · change Prod.map id cache <$>
      simulateQ SecondReduction.primitiveImpl ((answerFirst b).run s) =
        (HashSpec.randomOracle (.inl b)).run (cache s)
    cases hc : s.first.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show cache s (.inl b) = none from hc)]
      simp [answerFirst, StateT.run_bind, privateSample, hc, Functor.map_map,
        cache_first, uniformSampleImpl]
    | some h =>
      rw [QueryImpl.withCaching_run_some _ (show cache s (.inl b) = some h from hc)]
      simp [answerFirst, StateT.run_bind, hc]
  · change Prod.map id cache <$>
      simulateQ SecondReduction.primitiveImpl ((answerSecond b).run s) =
        (HashSpec.randomOracle (.inr (.inl b))).run (cache s)
    cases hc : s.second.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show cache s (.inr (.inl b)) = none from hc)]
      simp [answerSecond, StateT.run_bind, privateSample, observe, hc, Functor.map_map,
        cache_second, uniformSampleImpl]
    | some h =>
      rw [QueryImpl.withCaching_run_some _ (show cache s (.inr (.inl b)) = some h from hc),
        answerSecond_hit s b h hc]
      simp [cache, recordSecond]
  · change Prod.map id cache <$>
      simulateQ SecondReduction.primitiveImpl ((answerCombine adversarial b).run s) =
        (HashSpec.randomOracle (.inr (.inr b))).run (cache s)
    cases hc : s.combine.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _
        (show cache s (.inr (.inr b)) = none by simp [cache, hc])]
      cases adversarial with
      | false =>
        simp [answerCombine, StateT.run_bind, privateSample, observe, hc, observe, Functor.map_map, uniformSampleImpl]
        congr 1
        funext h
        exact Prod.ext rfl (cache_combine s b h .verification s.focusCount)
      | true =>
        simp [answerCombine, StateT.run_bind, hc, observe, Functor.map_map, uniformSampleImpl]
        congr 1
        funext h
        exact Prod.ext rfl (cache_combine s b h (.adversary s.focusCount s.trace.length)
          (s.focusCount + 1))
    | some entry =>
      rw [QueryImpl.withCaching_run_some _
        (show cache s (.inr (.inr b)) = some entry.1 by simp [cache, hc]),
        answerCombine_hit adversarial s b entry.1 entry.2 hc]
      simp

/-- Equality of whole computations after erasing the managed bookkeeping.
This applies to arbitrary Stage 7.1 `Base` programs, including complete games. -/
theorem simulate_projection {V : Type} (adversarial : Bool) (oa : OracleComp Base V)
    (s : State) :
    simulateQ SecondReduction.primitiveImpl ((simulateQ (baseImpl adversarial) oa).run' s) =
      (simulateQ HashSpec.romImpl oa).run' (cache s) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run']
  exact run'_simulateQ_eq_of_query_map_eq (erasedBase adversarial) HashSpec.romImpl cache
    (base_projection adversarial) oa s

theorem simulate_empty {V : Type} (adversarial : Bool) (oa : OracleComp Base V) :
    simulateQ SecondReduction.primitiveImpl ((simulateQ (baseImpl adversarial) oa).run' {}) =
      (simulateQ HashSpec.romImpl oa).run' ∅ := by
  simpa only [cache_empty] using simulate_projection adversarial oa {}

end DualCurveSecurity.Managed
