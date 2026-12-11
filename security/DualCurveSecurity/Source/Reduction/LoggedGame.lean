module

public import DualCurveSecurity.Source.Reduction.LogSign

@[expose] public section
set_option linter.concreteInstances false
attribute [local implicit_reducible] PFunctor.Idx
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def logHandler (P : Parameters A₁ A₂) (x : Secrets) :
    QueryImpl Source.SigningBase (StateT LogState ProbComp) := logBase + logSign P x

omit [DecidableEq A₁] [DecidableEq A₂] in
@[simp] theorem logHandler_base (P : Parameters A₁ A₂) (x : Secrets) (q : Source.Base.Domain) :
    logHandler P x (.inl q) = logBase q := rfl
omit [DecidableEq A₁] [DecidableEq A₂] in
@[simp] theorem logHandler_sign (P : Parameters A₁ A₂) (x : Secrets) (m : Message) :
    logHandler P x (.inr m) = logSign P x m := rfl

@[simp] theorem acceptedHandler_base (P : Parameters A₁ A₂) (x : Secrets) (q : Source.Base.Domain) :
    (Source.Base.passthrough + (Source.signature P).signingOracle (P.publicKey x) x) (.inl q) =
      (liftM (HasQuery.query (spec := Source.Base) q : OracleComp Source.Base (Source.Base.Range q)) :
        WriterT (QueryLog SignSpec) (OracleComp Source.Base) (Source.Base.Range q)) := rfl

@[simp] theorem acceptedHandler_sign (P : Parameters A₁ A₂) (x : Secrets) (m : Message) :
    (Source.Base.passthrough + (Source.signature P).signingOracle (P.publicKey x) x) (.inr m) =
      (QueryImpl.withLogging (Source.sign P x)) m := rfl

set_option linter.unusedSimpArgs false in
/-- The exact actual `(message, reply)` log, including none, agrees with the
accepted game's writer log. There is no filtering by domain or reconstructed reply. -/
theorem signing_log_projection {V : Type} (P : Parameters A₁ A₂) (x : Secrets)
    (oa : OracleComp Source.SigningBase V) (c : Source.HashSpec.QueryCache) (log : QueryLog SignSpec) :
    (simulateQ (logHandler P x) oa).run (c, log) =
      (fun z => (z.1.1, (z.2, log ++ z.1.2))) <$>
        (simulateQ Source.HashSpec.romImpl
          ((Source.signature P).runWithSigningOracle (P.publicKey x) x oa)).run c := by
  induction oa using OracleComp.inductionOn generalizing c log with
  | pure v => simp [SignatureAlg.runWithSigningOracle]
  | query_bind q next ih =>
    cases q with
    | inl q =>
      simp only [simulateQ_bind, simulateQ_spec_query, logHandler_base,
        StateT.run_bind, logBase, StateT.run_mk, bind_map_left]
      simp only [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query,
        acceptedHandler_base, WriterT.run_bind', WriterT.run_liftM, simulateQ_bind, simulateQ_map,
        StateT.run_bind, StateT.run_map, map_bind, bind_map_left]
      simp only [HasQuery.query, simulateQ_spec_query, List.empty_eq, List.nil_append, Prod.map,
        id_eq, Functor.map_map]
      exact bind_congr (fun (z : Source.Base.Range q × Source.HashSpec.QueryCache) => by
        simpa only [SignatureAlg.runWithSigningOracle] using ih z.1 z.2 log)
    | inr m =>
      simp only [simulateQ_bind, simulateQ_spec_query, logHandler_sign, StateT.run_bind,
        logSign, StateT.run_mk, bind_map_left]
      simp only [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query,
        acceptedHandler_sign, QueryImpl.run_withLogging_apply, simulateQ_bind, simulateQ_map,
        StateT.run_bind, StateT.run_map, StateT.run_pure, simulateQ_pure, map_bind, bind_pure_comp,
        bind_map_left, WriterT.run_bind', Functor.map_map]
      apply bind_congr
      intro z
      rw [ih]
      congr 1
      funext a
      change (a.1.1, (a.2, (log ++ [⟨m, z.1⟩]) ++ a.1.2)) =
        (a.1.1, (a.2, log ++ ⟨m, z.1⟩ :: a.1.2))
      rw [List.append_assoc]
      rfl

end DualCurveSecurity.Source.Reduction
