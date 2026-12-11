module

public import DualCurveSecurity.Source.Reduction.LogROM

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

def stamp (m : Message) (z : Envelope × LogState) : Envelope × LogState :=
  (z.1, (z.2.1, z.2.2 ++ [⟨m, z.1⟩]))

def recordedBase (side : Survivor) (adv : Bool) (m : Message)
    (oa : OracleComp Source.Base Envelope) : Run Envelope := do
  let bs ← simulateQ (baseImpl side adv) oa
  returnReply m bs

theorem recorded_base_projection (side : Survivor) (adv : Bool) (m : Message)
    (oa : OracleComp Source.Base Envelope) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((recordedBase side adv m oa).run s) =
      (fun z => (z.1, (z.2, s.replyLog ++ [⟨m, z.1⟩]))) <$>
        (simulateQ Source.HashSpec.romImpl oa).run s.romCache := by
  calc
    _ = stamp m <$> (Prod.map id logCache <$>
        simulateQ primitiveImpl ((simulateQ (baseImpl side adv) oa).run s)) := by
      simp [recordedBase, StateT.run_bind, returnReply_run, Functor.map_map, stamp, logCache]
      rfl
    _ = _ := by rw [base_log_run, logBase_run, Functor.map_map]; rfl

/-- Base-level private randomness is forwarded through the same primitive service. -/
theorem simulate_base_private {V : Type} (side : Survivor) (adv : Bool) (p : ProbComp V) :
    simulateQ (baseImpl side adv) (liftM p : OracleComp Source.Base V) = privateSample p := by
  change simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := Run)) + answerHash side adv)
    (liftM p : OracleComp Source.Base V) = _
  rw [QueryImpl.simulateQ_add_liftM_left (HasQuery.toQueryImpl (spec := unifSpec) (m := Run)) (answerHash side adv) p]
  induction p using OracleComp.inductionOn with
  | pure v => simp [privateSample]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, privateSample, liftM_bind] at ih ⊢
    rw [show (HasQuery.toQueryImpl (spec := unifSpec) (m := Run)) q =
      liftM (liftM (unifSpec.query q) : OracleComp FocusSpec (unifSpec.Range q)) from rfl]
    exact bind_congr ih

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Actual VSRC signing, with the SAME actual reply recorded, including none. -/
noncomputable def ordinarySign (side : Survivor) (P : Parameters A₁ A₂) (x : Secrets) (m : Message) : Run Envelope :=
  recordedBase side false m (Source.sign P x m)

noncomputable def logSign (P : Parameters A₁ A₂) (x : Secrets) (m : Message) : StateT LogState ProbComp Envelope :=
  StateT.mk fun s => (fun z => (z.1, (z.2, s.2 ++ [⟨m, z.1⟩]))) <$>
    (simulateQ Source.HashSpec.romImpl (Source.sign P x m)).run s.1

theorem ordinary_projection (side : Survivor) (P : Parameters A₁ A₂) (x : Secrets) (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((ordinarySign side P x m).run s) =
      (logSign P x m).run (logCache s) := recorded_base_projection side false m (Source.sign P x m) s

end DualCurveSecurity.Source.Reduction
