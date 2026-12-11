module

public import DualCurveSecurity.Flat.Strong.Accepted
public import DualCurveSecurity.Flat.Strong.Replay
public import DualCurveSecurity.Flat.Reduction.LoggedSession

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Strong
open DCS OracleSpec OracleComp Reduction

def rawSuccess {A : Type} (honest : A) (z : SessionResult A × State) : Prop :=
  success honest z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.2.replyLog z.1.2

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Run the candidate's final verification under its chosen companion, preserving
the candidate and the verifier's answer for the strong winning predicate. -/
def caller (side : Survivor) (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side)
    (pk : A₁ × A₂) (x : CompanionScalar side) :
    OracleComp (SessionSpec A₁ A₂) (SessionResult (CompanionPoint A₁ A₂ side)) := do
  let r ← simulateQ adversaryEmbed (adv.main pk x)
  let v ← HasQuery.query (spec := SessionSpec A₁ A₂) (.inr (withCompanion side pk r.1, r.2.1, r.2.2))
  pure (r, v)

/-- The post-verification cache carries exactly the log of byte replies from
the signing oracle in the fixed-key strong game, for either surviving group. -/
theorem logged_fixed (P : Parameters A₁ A₂) (side : Survivor)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) (x : Secrets) :
    Pr{let z ← (simulateQ (loggedSession P x)
      (caller side adv (P.publicKey x) (companionSecret side x))).run (logCache {})}[
        success (honestCompanion side (P.publicKey x)) z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.2.2 z.1.2] =
    Pr{let b ← (simulateQ Flat.HashSpec.romImpl (fixedGame P side adv x)).run' ∅}[b = true] := by
  simp only [caller, simulateQ_bind, logged_adversary_embed, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]
  rw [signing_log_projection]
  simp only [bind_map_left, HasQuery.query, simulateQ_spec_query, logged_verify,
    Source.Reduction.romCache_empty, logCache, logBase_run, bind_pure_comp, prEvent_norm,
    List.nil_append, fixedGame, simulateQ_bind, StateT.run_bind, StateT.run'_eq]
  apply congrArg prEvent
  apply bind_congr
  intro z
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  congr 1
  funext v
  apply propext
  exact @k_gate _ (@instDecidableNot _ (Classical.propDecidable _)) _ _

end DualCurveSecurity.Flat.Strong
