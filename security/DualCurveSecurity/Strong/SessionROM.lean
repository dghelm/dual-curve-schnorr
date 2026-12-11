module

public import DualCurveSecurity.Strong.SigningLog
public import DualCurveSecurity.AcceptedGame

@[expose] public section
set_option linter.concreteInstances false
attribute [local implicit_reducible] PFunctor.Idx
namespace DualCurveSecurity.Strong
open DCS OracleComp OracleSpec Managed
open DualCurveSecurity.SecondReduction (SessionSpec adversaryEmbed verifierEmbed)
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def directSession (P : Suite A₁ A₂) (x : Secrets) :
    QueryImpl SessionSpec (StateT HashSpec.QueryCache ProbComp)
  | .inl q => directROM P x q
  | .inr q => HashSpec.romImpl q

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem loggedSession_cache {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp SessionSpec V) (c : HashSpec.QueryCache) (ms : List Message) :
    Prod.map id Prod.fst <$> (simulateQ (SecondReduction.loggedSession P x) oa).run (c, ms) =ᵈ
      (simulateQ (directSession P x) oa).run c := by
  apply mapped_run
  rintro (q | q) s
  · change Prod.map id Prod.fst <$> (SecondReduction.loggedHandler P x q).run s =ᵈ
      (directROM P x q).run s.1
    have h := loggedHandler_cache P x (HasQuery.query (spec := SigningBase) q : OracleComp SigningBase _) s.1 s.2
    simpa using h
  · change Prod.map id Prod.fst <$> (logBase q).run s =ᵈ (HashSpec.romImpl q).run s.1
    simp [logBase, Functor.map_map]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem direct_adversary_embed {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp SigningBase V) :
    simulateQ (directSession P x) (simulateQ adversaryEmbed oa) = simulateQ (directROM P x) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  simp [adversaryEmbed, HasQuery.query, directSession]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem direct_verifier_embed {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp Base V) :
    simulateQ (directSession P x) (simulateQ verifierEmbed oa) = simulateQ HashSpec.romImpl oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  simp [verifierEmbed, HasQuery.query, directSession]

end DualCurveSecurity.Strong
