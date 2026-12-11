module

public import DualCurveSecurity.Flat.Reduction.ROM

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
export Source.Reduction (logBase_run)

def stamp (m : Message) (z : Envelope × LogState) : Envelope × LogState :=
  (z.1, (z.2.1, z.2.2 ++ [⟨m, z.1⟩]))

def recordedBase (adv : Bool) (m : Message)
    (oa : OracleComp Flat.Base Envelope) : Run Envelope := do
  let bs ← simulateQ (baseImpl adv) oa
  returnReply m bs

theorem recorded_base_projection (adv : Bool) (m : Message)
    (oa : OracleComp Flat.Base Envelope) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((recordedBase adv m oa).run s) =
      (fun z => (z.1, (z.2, s.replyLog ++ [⟨m, z.1⟩]))) <$>
        (simulateQ Flat.HashSpec.romImpl oa).run s.romCache := by
  calc
    _ = stamp m <$> (Prod.map id logCache <$>
        simulateQ primitiveImpl ((simulateQ (baseImpl adv) oa).run s)) := by
      simp [recordedBase, StateT.run_bind, Source.Reduction.returnReply_run, Functor.map_map, stamp, logCache]
      rfl
    _ = _ := by rw [base_log_run, logBase_run, Functor.map_map]; rfl

/-- Base-level private randomness is forwarded through the same primitive service. -/
theorem simulate_base_private {V : Type} (adv : Bool) (p : ProbComp V) :
    simulateQ (baseImpl adv) (liftM p : OracleComp Flat.Base V) = privateSample p := by
  change simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := Run)) + answerHash adv)
    (liftM p : OracleComp Flat.Base V) = _
  rw [QueryImpl.simulateQ_add_liftM_left (HasQuery.toQueryImpl (spec := unifSpec) (m := Run)) (answerHash adv) p]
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

/-- Actual VFLAT signing, with the SAME actual reply recorded, including none. -/
noncomputable def ordinarySign (P : Parameters A₁ A₂) (x : Secrets) (m : Message) : Run Envelope :=
  recordedBase false m (Flat.sign P x m)

noncomputable def logSign (P : Parameters A₁ A₂) (x : Secrets) (m : Message) : StateT LogState ProbComp Envelope :=
  StateT.mk fun s => (fun z => (z.1, (z.2, s.2 ++ [⟨m, z.1⟩]))) <$>
    (simulateQ Flat.HashSpec.romImpl (Flat.sign P x m)).run s.1

theorem ordinary_projection (P : Parameters A₁ A₂) (x : Secrets) (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((ordinarySign P x m).run s) =
      (logSign P x m).run (logCache s) := recorded_base_projection false m (Flat.sign P x m) s

end DualCurveSecurity.Flat.Reduction
