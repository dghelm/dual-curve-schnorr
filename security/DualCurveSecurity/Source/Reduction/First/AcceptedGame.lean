module

public import DualCurveSecurity.Source.Reduction.First.HonestProjection
public import DualCurveSecurity.Source.Reduction.First.SessionDomination
public import DualCurveSecurity.Source.Reduction.LoggedSession

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The complete honest interaction, including the ONE final verifier, has
exactly the accepted single-ROM cache and actual byte-reply log. -/
theorem honest_session_projection (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    {V : Type} (oa : OracleComp (SessionSpec A₁ A₂) V) (s : State) :
    Prod.map id logCache <$>
      (simulateQ (primitiveImpl.mapStateTBase (honestSession P x target)) oa).run s =ᵈ
      (simulateQ (loggedSession P (target, x)) oa).run (logCache s) := by
  apply Managed.mapped_run
  rintro ((q | m) | r) t
  · change Prod.map id logCache <$> (erasedBase .first true q).run t =ᵈ (logBase q).run (logCache t)
    rw [log_base_projection]
  · exact honest_sign_projection P x target m t
  · change Prod.map id logCache <$> simulateQ primitiveImpl
      ((simulateQ (baseImpl .first false) (Source.verify P r.1 r.2.1 r.2.2)).run t) =ᵈ
        (simulateQ logBase (Source.verify P r.1 r.2.1 r.2.2)).run (logCache t)
    rw [base_log_run]

open scoped Classical in
noncomputable def fixedGame (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (x : Secrets) :
    OracleComp Source.Base Bool := do
  let pk := P.publicKey x
  let ((other, m, bs), log) ← (Source.signature P).runWithSigningOracle pk x (adv.main pk x.2.val)
  let v ← Source.verify P (pk.1, other) m bs
  pure ((decide (other ≠ (P.publicKey x).2) || !log.wasQueried m) && v)

/-- Exact comparison with the fixed-key K game; no simulation loss is used here. -/
theorem fixed_game_honest (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x : Nonzero F₂) (target : Nonzero F₁) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x target))
      (session P adv (P.publicKey (target, x)) x.val)).run {}}[
        RawSuccess (x.val • P.second.generator) z] =
    Pr{let b ← (simulateQ Source.HashSpec.romImpl (fixedGame P adv (target, x))).run' ∅}[b = true] := by
  have he := EvalDistEq.prEvent_eq
    (honest_session_projection P x target
      (session P adv (P.publicKey (target, x)) x.val) {})
    (fun z : SessionResult A₂ × LogState => z.1.2 = true ∧
      (z.1.1.1 ≠ x.val • P.second.generator ∨ z.2.2.wasQueried z.1.1.2.1 = false))
  simp only [prEvent_map, Prod.map, logCache] at he
  change Pr{let z ← _}[RawSuccess _ z] = _ at he
  rw [he]
  simp only [session, simulateQ_bind, logged_adversary_embed, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]
  rw [signing_log_projection]
  simp only [bind_map_left, HasQuery.query, simulateQ_spec_query, logged_verify, romCache_empty,
    logBase_run, bind_pure_comp, prEvent_norm, List.nil_append, fixedGame,
    simulateQ_bind, StateT.run_bind, StateT.run'_eq]
  apply congrArg prEvent
  apply bind_congr
  intro z
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Suite.publicKey]
  congr 1
  funext v
  apply propext
  exact k_gate _ _ _

end DualCurveSecurity.Source.Reduction.First
