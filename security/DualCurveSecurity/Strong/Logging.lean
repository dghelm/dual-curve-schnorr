module

public import DualCurveSecurity.Strong.Games
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

@[expose] public section
namespace DualCurveSecurity.Strong
open DCS OracleComp OracleSpec

def signingEntry (q : SigningBase.Domain) (u : SigningBase.Range q) : QueryLog SignSpec :=
  match q, u with
  | .inr m, bs => [⟨m, bs⟩]
  | .inl _, _ => []

/-- Project the actual adversary query/reply trace, retaining every Sign reply. -/
def signingReplies (log : QueryLog SigningBase) : QueryLog SignSpec :=
  log.flatMap (fun e => signingEntry e.1 e.2)

@[simp] theorem signingReplies_nil : signingReplies [] = [] := rfl

@[simp] theorem signingReplies_cons (q : SigningBase.Domain) (u : SigningBase.Range q)
    (log : QueryLog SigningBase) :
    signingReplies (⟨q, u⟩ :: log) = signingEntry q u ++ signingReplies log := rfl

@[simp] theorem signingReplies_append (a b : QueryLog SigningBase) :
    signingReplies (a ++ b) = signingReplies a ++ signingReplies b := by
  simp [signingReplies]

/-- Logging preserves every structural query budget and adds no primitive draw. -/
theorem logged_query_bound {V : Type} (oa : OracleComp SigningBase V)
    (p : SigningBase.Domain → Prop) [DecidablePred p] (n : Nat)
    (h : IsQueryBoundP oa p n) : IsQueryBoundP oa.withQueryLog p n :=
  (isQueryBoundP_run_simulateQ_loggingOracle_iff oa p n).mpr h

theorem logged_bind {V : Type} (q : SigningBase.Domain)
    (next : SigningBase.Range q → OracleComp SigningBase V) :
    (liftM (OracleSpec.query q) >>= next).withQueryLog =
      (do let u ← (liftM (OracleSpec.query q) : OracleComp SigningBase _)
          (fun z => (z.1, ⟨q, u⟩ :: z.2)) <$> (next u).withQueryLog) := by
  simpa only [withQueryLog, OracleSpec.loggingOracle] using
    (run_simulateQ_loggingOracle_query_bind q next)

section Simulation
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A proof-side logger retaining only actual Sign-query replies. -/
def signLogging (impl : QueryImpl SigningBase m) :
    QueryImpl SigningBase (WriterT (QueryLog SignSpec) m) :=
  impl.withTraceAppend signingEntry

theorem simulate_logged_erasure {V : Type} (impl : QueryImpl SigningBase m)
    (oa : OracleComp SigningBase V) :
    Prod.fst <$> simulateQ impl oa.withQueryLog = simulateQ impl oa := by
  have he : Prod.fst <$> oa.withQueryLog = oa := by
    simpa only [withQueryLog, OracleSpec.loggingOracle] using
      (loggingOracle.fst_map_run_simulateQ oa)
  rw [← simulateQ_map, he]

theorem signing_projection {V : Type} (impl : QueryImpl SigningBase m)
    (oa : OracleComp SigningBase V) :
    (Prod.map id signingReplies) <$> simulateQ impl oa.withQueryLog =
      (simulateQ (signLogging impl) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp [signLogging]
  | query_bind q next ih =>
    rw [logged_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_map, map_bind,
      signLogging, QueryImpl.withTraceAppend_apply, WriterT.run_bind',
      WriterT.run_liftM, WriterT.run_tell,
      bind_pure_comp, bind_map_left, bind_assoc, pure_bind]
    apply bind_congr
    intro u
    rw [← show _ = (simulateQ (impl.withTraceAppend signingEntry) (next u)).run from ih u]
    simp [signingReplies_cons, Functor.map_map, Prod.map]

end Simulation

end DualCurveSecurity.Strong
