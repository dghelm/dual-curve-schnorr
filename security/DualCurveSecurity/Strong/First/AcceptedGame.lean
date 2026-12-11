module

public import DualCurveSecurity.Strong.First.RawGame
public import DualCurveSecurity.Strong.SessionROM

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open scoped Classical in
noncomputable def fixedGame (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (x : Secrets) :
    OracleComp Base Bool := do
  let ((other, m, bs), log) ← P.signature.runWithSigningOracle (P.publicKey x) x
    (adv.main (P.publicKey x) x.2.val)
  let v ← P.verify ((P.publicKey x).1, other) m bs
  pure ((decide (other ≠ (P.publicKey x).2) || !SignatureAlg.signingLogContains log m bs) && v)

theorem fixed_game_honest (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x₂ : Nonzero F₂) (x₁ : Nonzero F₁) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁.val))
      (loggedSession P adv (P.publicKey (x₁, x₂)) x₂.val)).run {}}[
        RawSuccess (x₂.val • P.second.generator) z] =
    Pr{let b ← (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
  have he := ((honest_session_projection P x₂ x₁
      (loggedSession P adv (P.publicKey (x₁, x₂)) x₂.val) {}).map (Prod.map id Prod.fst)).trans
    (loggedSession_cache P (x₁, x₂)
      (loggedSession P adv (P.publicKey (x₁, x₂)) x₂.val) _ _)
  have ha := EvalDistEq.prEvent_eq he (fun z : LoggedResult A₂ × HashSpec.QueryCache =>
    z.1.2 = true ∧ (z.1.1.1.1 ≠ x₂.val • P.second.generator ∨
      SignatureAlg.signingLogContains (signingReplies z.1.1.2) z.1.1.1.2.1 z.1.1.1.2.2 = false))
  simp only [prEvent_map, Prod.map, id_eq, cache_empty, logCache] at ha
  refine ha.trans ?_
  simp only [loggedSession, simulateQ_bind, simulateQ_pure, direct_adversary_embed,
    direct_verifier_embed, StateT.run_bind, StateT.run_pure, directROM_run]
  have hp := congrArg (fun oa => (simulateQ HashSpec.romImpl oa).run ∅)
    (signingReplies_projection P (x₁, x₂) (adv.main (P.publicKey (x₁, x₂)) x₂.val))
  simp only [simulateQ_map, StateT.run_map] at hp
  simp only [fixedGame, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, StateT.run'_eq]
  rw [← hp]
  simp only [bind_map_left, prEvent_norm]
  apply prEvent_bind_congr_of_forall
  intro r
  simp only [Suite.publicKey, Prod.map, id_eq]
  apply prEvent_congr
  intro v
  by_cases hk : r.1.1.1 = x₂.val • P.second.generator <;>
    cases hq : SignatureAlg.signingLogContains (signingReplies r.1.2) r.1.1.2.1 r.1.1.2.2 <;>
    cases hv : v.1 <;> simp_all

end DualCurveSecurity.Strong.First
