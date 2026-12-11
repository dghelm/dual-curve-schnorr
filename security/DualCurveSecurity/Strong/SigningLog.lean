module

public import DualCurveSecurity.Strong.Logging
public import DualCurveSecurity.LoggedGame

@[expose] public section
set_option linter.concreteInstances false
attribute [local implicit_reducible] PFunctor.Idx
namespace DualCurveSecurity.Strong
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Honest signing without an auxiliary freshness log. -/
noncomputable def directHandler (P : Suite A₁ A₂) (x : Secrets) :
    QueryImpl SigningBase (OracleComp Base)
  | .inl q => (Base.passthrough : QueryImpl Base (OracleComp Base)) q
  | .inr m => P.sign x m

theorem signLogging_direct (P : Suite A₁ A₂) (x : Secrets) :
    signLogging (directHandler P x) =
      Base.passthrough + P.signature.signingOracle (P.publicKey x) x := by
  funext q
  cases q with
  | inl q =>
    apply WriterT.ext
    simp [signLogging, directHandler, SecondReduction.acceptedHandler_base, signingEntry,
      WriterT.run_map]
  | inr m =>
    rw [SecondReduction.acceptedHandler_sign]
    apply WriterT.ext
    simp [signLogging, directHandler, signingEntry, WriterT.run_map]

/-- The signing-pair log in Strong games is precisely the projection of
actual query/reply logging; no replayed or reconstructed replies are used. -/
theorem signingReplies_projection {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp SigningBase V) :
    Prod.map id signingReplies <$> simulateQ (directHandler P x) oa.withQueryLog =
      P.signature.runWithSigningOracle (P.publicKey x) x oa := by
  rw [signing_projection, signLogging_direct]
  rfl

noncomputable def directROM (P : Suite A₁ A₂) (x : Secrets) :
    QueryImpl SigningBase (StateT HashSpec.QueryCache ProbComp) :=
  fun q => simulateQ HashSpec.romImpl (directHandler P x q)

omit [DecidableEq A₁] [DecidableEq A₂] in
/-- Erasing the managed message list preserves honest replies and the entire
ROM state, for an arbitrary adaptive computation (also one carrying its log). -/
theorem loggedHandler_cache {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp SigningBase V) (c : HashSpec.QueryCache) (ms : List Message) :
    Prod.map id Prod.fst <$> (simulateQ (SecondReduction.loggedHandler P x) oa).run (c, ms) =ᵈ
      (simulateQ (directROM P x) oa).run c := by
  apply mapped_run
  rintro (q | m) s
  · rw [SecondReduction.loggedHandler_base]
    simp [directROM, directHandler, logBase, Functor.map_map]
  · rw [SecondReduction.loggedHandler_sign, SecondReduction.logged_sign_run]
    simp [directROM, directHandler, Functor.map_map]

omit [DecidableEq A₁] [DecidableEq A₂] in
/-- Composition with the actual ROM keeps the joint returned value/cache. -/
theorem directROM_run {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp SigningBase V) (c : HashSpec.QueryCache) :
    (simulateQ (directROM P x) oa).run c =
      (simulateQ HashSpec.romImpl (simulateQ (directHandler P x) oa)).run c := by
  rw [← QueryImpl.simulateQ_compose]
  rfl

end DualCurveSecurity.Strong
