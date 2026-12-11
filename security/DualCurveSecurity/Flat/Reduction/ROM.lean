module

public import DualCurveSecurity.Flat.Reduction.Equations
public import DualCurveSecurity.Source.Reduction.Semantics
public import DualCurveSecurity.Source.Reduction.ROMQueries

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
open Source.Reduction (primitive_sample primitive_focus primitive_spy romCache_insert)

export Source.Reduction (primitive_evalDist primitive_prEvent)

def erasedBase (adv : Bool) : QueryImpl Flat.Base (StateT State ProbComp) :=
  primitiveImpl.mapStateTBase (baseImpl adv)

/-- Erase administrative provenance to the ONE actual flat-role cache. -/
theorem hash_projection (adv : Bool) (b : Bytes) (s : State) :
    Prod.map id Source.Reduction.State.romCache <$> simulateQ primitiveImpl ((answerHash adv b).run s) =
      (Flat.HashSpec.randomOracle b).run s.romCache := by
  cases hc : s.cache.lookup b with
  | some cell =>
    rw [QueryImpl.withCaching_run_some _
      (show s.romCache b = some cell.1 by simp [Source.Reduction.State.romCache, Source.Reduction.State.lookup, hc]),
      hash_hit adv b s cell.1 cell.2 hc]
    simp [record]
  | none =>
    rw [QueryImpl.withCaching_run_none _
      (show s.romCache b = none by simp [Source.Reduction.State.romCache, Source.Reduction.State.lookup, hc]),
      hash_miss adv b s hc]
    cases adv <;> simp [fresh, record, recordCombine, Source.Reduction.focused, uniformSampleImpl]
    all_goals
      congr 1
      funext e
      exact Prod.ext rfl (romCache_insert s b e _)

theorem base_projection (adv : Bool) (q : Flat.Base.Domain) (s : State) :
    Prod.map id Source.Reduction.State.romCache <$> (erasedBase adv q).run s =
      (Flat.HashSpec.romImpl q).run s.romCache := by
  cases q with
  | inl n =>
    simp [erasedBase, baseImpl, QueryImpl.mapStateTBase,
      primitiveImpl, HasQuery.query]
    rfl
  | inr b => exact hash_projection adv b s

theorem base_replyLog (adv : Bool) (q : Flat.Base.Domain) (s : State)
    (z : Flat.Base.Range q × State) (hz : z ∈ support ((baseImpl adv q).run s)) :
    z.2.replyLog = s.replyLog := by
  cases q with
  | inl n =>
    change z ∈ support ((fun u => (u,s)) <$>
      (HasQuery.query (spec := FocusSpec) (.inl n) : OracleComp FocusSpec _)) at hz
    rw [support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | inr b => exact (answerHash_step adv b s z hz).replyLog

theorem log_base_projection (adv : Bool) (q : Flat.Base.Domain) (s : State) :
    Prod.map id logCache <$> (erasedBase adv q).run s = (logBase q).run (logCache s) := by
  calc
    _ = (fun z => (z.1,(z.2,s.replyLog))) <$>
        (Prod.map id Source.Reduction.State.romCache <$> (erasedBase adv q).run s) := by
      rw [Functor.map_map]
      simp only [map_eq_pure_bind]
      apply bind_congr_of_forall_mem_support
      intro z hz
      have hl := base_replyLog adv q s z (support_simulateQ_subset primitiveImpl _ hz)
      change pure (z.1,(z.2.romCache,z.2.replyLog)) = pure (z.1,(z.2.romCache,s.replyLog))
      rw [hl]
    _ = _ := by rw [base_projection]; rfl

theorem base_log_run {V : Type} (adv : Bool) (oa : OracleComp Flat.Base V) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((simulateQ (baseImpl adv) oa).run s) =
      (simulateQ logBase oa).run (logCache s) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact map_run_simulateQ_eq_of_query_map_eq (erasedBase adv) logBase logCache
    (log_base_projection adv) oa s

@[simp] theorem rom_queryHash (b : Bytes) (c : Flat.HashSpec.QueryCache) :
    (simulateQ Flat.HashSpec.romImpl (Flat.queryHash b)).run c = (Flat.HashSpec.randomOracle b).run c := by
  simp [Flat.queryHash,HasQuery.query]


end DualCurveSecurity.Flat.Reduction
