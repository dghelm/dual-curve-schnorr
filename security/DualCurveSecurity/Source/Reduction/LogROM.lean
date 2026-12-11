module

public import DualCurveSecurity.Source.Reduction.ROM
public import DualCurveSecurity.Source.Reduction.Transition
public import DualCurveSecurity.HonestROM

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

abbrev LogState := Source.HashSpec.QueryCache × QueryLog SignSpec

def logCache (s : State) : LogState := (s.romCache, s.replyLog)

def logBase : QueryImpl Source.Base (StateT LogState ProbComp) := fun q => StateT.mk fun s =>
  (fun z => (z.1, (z.2, s.2))) <$> (Source.HashSpec.romImpl q).run s.1

theorem base_replyLog (side : Survivor) (adv : Bool) (q : Source.Base.Domain)
    (s : State) (z : Source.Base.Range q × State) (hz : z ∈ support ((baseImpl side adv q).run s)) :
    z.2.replyLog = s.replyLog := by
  cases q with
  | inl n =>
    change z ∈ support ((fun u => (u, s)) <$>
      (HasQuery.query (spec := FocusSpec) (.inl n) : OracleComp FocusSpec _)) at hz
    rw [support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | inr b => exact (answerHash_step side adv b s z hz).replyLog

/-- Preserve the exact signing-reply log while erasing only oracle metadata. -/
theorem log_base_projection (side : Survivor) (adv : Bool) (q : Source.Base.Domain) (s : State) :
    Prod.map id logCache <$> (erasedBase side adv q).run s = (logBase q).run (logCache s) := by
  calc
    _ = (fun z => (z.1, (z.2, s.replyLog))) <$>
        (Prod.map id State.romCache <$> (erasedBase side adv q).run s) := by
      rw [Functor.map_map]
      simp only [map_eq_pure_bind]
      apply bind_congr_of_forall_mem_support
      intro z hz
      have hl := base_replyLog side adv q s z (support_simulateQ_subset primitiveImpl _ hz)
      change pure (z.1, (z.2.romCache, z.2.replyLog)) = pure (z.1, (z.2.romCache, s.replyLog))
      rw [hl]
    _ = _ := by rw [base_projection]; rfl

theorem logBase_run {V : Type} (oa : OracleComp Source.Base V)
    (c : Source.HashSpec.QueryCache) (log : QueryLog SignSpec) :
    (simulateQ logBase oa).run (c, log) =
      (fun z => (z.1, (z.2, log))) <$> (simulateQ Source.HashSpec.romImpl oa).run c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure v => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logBase, StateT.run_mk,
      map_bind, bind_map_left]
    apply bind_congr
    intro z
    exact ih z.1 z.2

theorem base_log_run {V : Type} (side : Survivor) (adv : Bool) (oa : OracleComp Source.Base V) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((simulateQ (baseImpl side adv) oa).run s) =
      (simulateQ logBase oa).run (logCache s) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  exact map_run_simulateQ_eq_of_query_map_eq (erasedBase side adv) logBase logCache
    (log_base_projection side adv) oa s

end DualCurveSecurity.Source.Reduction
