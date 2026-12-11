module

public import DualCurveSecurity.HonestSignProjection

@[expose] public section
set_option linter.concreteInstances false
attribute [local implicit_reducible] PFunctor.Idx
namespace DualCurveSecurity.Managed
open DCS OracleComp OracleSpec

theorem log_base_run {V : Type} (oa : OracleComp Base V) (c : HashSpec.QueryCache)
    (ms : List Message) :
    (simulateQ logBase oa).run (c, ms) =
      (fun z => (z.1, (z.2, ms))) <$> (simulateQ HashSpec.romImpl oa).run c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure v => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logBase,
      StateT.run_mk, bind_map_left, map_bind]
    exact bind_congr (fun z => ih z.1 z.2)

def validLog (log : QueryLog SignSpec) : List Message :=
  ((log.map (fun e => e.1)).filter (fun m => decide (inDomain m))).reverse

@[simp] theorem validLog_nil : validLog [] = [] := rfl
@[simp] theorem validLog_append (a b : QueryLog SignSpec) :
    validLog (a ++ b) = validLog b ++ validLog a := by
  simp [validLog]

end DualCurveSecurity.Managed

namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

noncomputable def loggedSign (P : Suite A₁ A₂) (x : Secrets) (m : Message) :
    StateT LogState ProbComp Envelope := do
  let v ← simulateQ logBase (P.sign x m)
  if inDomain m then modify fun s => (s.1, m :: s.2)
  pure v

noncomputable def loggedHandler (P : Suite A₁ A₂) (x : Secrets) :
    QueryImpl SigningBase (StateT LogState ProbComp) := logBase + loggedSign P x

theorem logged_sign_run (P : Suite A₁ A₂) (x : Secrets) (m : Message)
    (c : HashSpec.QueryCache) (ms : List Message) :
    (loggedSign P x m).run (c, ms) =
      (fun z => (z.1, (z.2, if inDomain m then m :: ms else ms))) <$>
        (simulateQ HashSpec.romImpl (P.sign x m)).run c := by
  by_cases hm : inDomain m <;>
    simp [loggedSign, StateT.run_bind, log_base_run, hm, Functor.map_map]

theorem ordinary_projection (P : Suite A₁ A₂) (x : Secrets) (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((ordinarySign P x m).run s) =ᵈ
      (loggedSign P x m).run (logCache s) := by
  have h := (mapped_run (erasedBase false) logBase logCache
    (fun q t => by rw [log_base_projection]) (P.sign x m) s).map
      (fun z : Envelope × LogState =>
        (z.1, (z.2.1, if inDomain m then m :: z.2.2 else z.2.2)))
  by_cases hm : inDomain m <;>
    simpa [ordinarySign, loggedSign, StateT.run_bind, hm, logCache,
      QueryImpl.simulateQ_mapStateTBase_run, erasedBase, Functor.map_map, map_bind, cache] using h

theorem honest_sign_projection (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : Nonzero F₂)
    (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((honestSign P x₁ x₂.val m).run s) =ᵈ
      (loggedSign P (x₁, x₂) m).run (logCache s) :=
  (honest_standard_projection P x₁ x₂.val m s).trans
    (((standard_ordinary P x₁ x₂ m s).map (Prod.map id logCache)).trans
      (ordinary_projection P (x₁, x₂) m s))

variable [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
@[simp] theorem loggedHandler_base (P : Suite A₁ A₂) (x : Secrets) (q : Base.Domain) :
    loggedHandler P x (.inl q) = logBase q := rfl
omit [DecidableEq A₁] [DecidableEq A₂] in
@[simp] theorem loggedHandler_sign (P : Suite A₁ A₂) (x : Secrets) (m : Message) :
    loggedHandler P x (.inr m) = loggedSign P x m := rfl
@[simp] theorem acceptedHandler_base (P : Suite A₁ A₂) (x : Secrets) (q : Base.Domain) :
    (Base.passthrough + P.signature.signingOracle (P.publicKey x) x) (.inl q) =
      (liftM (HasQuery.query (spec := Base) q : OracleComp Base (Base.Range q)) : WriterT (QueryLog SignSpec) (OracleComp Base) (Base.Range q)) := rfl
@[simp] theorem acceptedHandler_sign (P : Suite A₁ A₂) (x : Secrets) (m : Message) :
    (Base.passthrough + P.signature.signingOracle (P.publicKey x) x) (.inr m) =
      (QueryImpl.withLogging (P.sign x)) m := rfl

set_option linter.unusedSimpArgs false in
/-- Every returned signing query is logged by the accepted game. Filtering to
valid messages and reversing agrees exactly with the managed signer's list. -/
theorem signing_log_projection {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp SigningBase V) (c : HashSpec.QueryCache) (ms : List Message) :
    (simulateQ (loggedHandler P x) oa).run (c, ms) =
      (fun z => (z.1.1, (z.2, validLog z.1.2 ++ ms))) <$>
        (simulateQ HashSpec.romImpl
          (P.signature.runWithSigningOracle (P.publicKey x) x oa)).run c := by
  induction oa using OracleComp.inductionOn generalizing c ms with
  | pure v => simp [SignatureAlg.runWithSigningOracle]
  | query_bind q next ih =>
    cases q with
    | inl q =>
      simp only [simulateQ_bind, simulateQ_spec_query, loggedHandler_base,
        StateT.run_bind, logBase, StateT.run_mk, bind_map_left]
      simp only [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query,
        acceptedHandler_base, WriterT.run_bind',
        WriterT.run_liftM, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
        map_bind, bind_map_left]
      simp only [HasQuery.query, simulateQ_spec_query, List.empty_eq, List.nil_append, Prod.map, id_eq, Functor.map_map]
      exact bind_congr (fun (z : Base.Range q × HashSpec.QueryCache) => by
        simpa only [SignatureAlg.runWithSigningOracle] using ih z.1 z.2 ms)
    | inr m =>
      simp only [simulateQ_bind, simulateQ_spec_query, loggedHandler_sign,
        StateT.run_bind]
      rw [logged_sign_run]
      simp only [bind_map_left]
      simp only [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query,
        acceptedHandler_sign, QueryImpl.run_withLogging_apply,
        simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
        StateT.run_pure, simulateQ_pure, map_bind, bind_pure_comp, bind_map_left,
        WriterT.run_bind', Functor.map_map]
      apply bind_congr
      intro z
      by_cases hm : inDomain m <;>
        simpa [validLog, List.append_assoc, Prod.map, hm, SignatureAlg.runWithSigningOracle] using
          ih z.1 z.2 (if inDomain m then m :: ms else ms)

end DualCurveSecurity.SecondReduction
