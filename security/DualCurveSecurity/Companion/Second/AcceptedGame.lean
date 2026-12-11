module

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.LoggedGame
public import DualCurveSecurity.Companion.Second.SelectionComplete
public import DualCurveSecurity.Completeness
public import DualCurveSecurity.Companion.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed

open scoped Classical in
noncomputable def fixedGame (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (x : Secrets) :
    OracleComp Base Bool := do
  let ((other, m, bs), log) ← P.signature.runWithSigningOracle (P.publicKey x) x
    (adv.main (P.publicKey x) x.1.val)
  let v ← P.verify (other, (P.publicKey x).2) m bs
  pure ((decide (other ≠ (P.publicKey x).1) || !log.wasQueried m) && v)

theorem verify_K_log_probability (P : Suite A₁ A₂) (honest other : A₁) (y : A₂)
    (m : Message) (bs : Envelope) (log : QueryLog SignSpec) (c : HashSpec.QueryCache) :
    Pr{let v ← (simulateQ HashSpec.romImpl (P.verify (other, y) m bs)).run c}[
      v.1 = true ∧ (other ≠ honest ∨ m ∉ validLog log)] =
    Pr{let v ← (simulateQ HashSpec.romImpl (P.verify (other, y) m bs)).run c}[
      ((decide (other ≠ honest) || !log.wasQueried m) && v.1) = true] := by
  by_cases hm : inDomain m
  · apply prEvent_congr
    intro v
    simp only [valid_log_mem log m hm]
    by_cases hk : other = honest <;> cases hq : log.wasQueried m <;>
      cases hv : v.1 <;> simp_all
  · rw [P.verify_outside_domain (other, y) m hm bs]
    simp

theorem fixed_game_honest (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (x₂ : Nonzero F₂) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂.val))
      (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}}[RawSuccess (x₁.val • P.first.generator) z] =
    Pr{let b ← (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
  have he := EvalDistEq.prEvent_eq
    (honest_session_projection P x₁ x₂
      (session P adv (P.publicKey (x₁, x₂)) x₁.val) {})
    (fun z : (SessionResult A₁) × LogState => z.1.2 = true ∧ (z.1.1.1 ≠ x₁.val • P.first.generator ∨ z.1.1.2.1 ∉ z.2.2))
  simp only [prEvent_map, Prod.map, logCache, cache_empty] at he
  rw [show Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂.val))
      (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}}[RawSuccess (x₁.val • P.first.generator) z] = _ from he]
  simp only [session, simulateQ_bind, logged_adversary_embed, logged_verifier_embed,
    simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [signing_log_projection]
  simp only [bind_map_left, log_base_run, bind_pure_comp, prEvent_norm,
    List.append_nil, fixedGame, simulateQ_bind, StateT.run_bind, StateT.run'_eq]
  apply prEvent_bind_congr_of_forall
  intro z
  simp only [simulateQ_map, StateT.run_map, prEvent_norm, Suite.publicKey]
  convert verify_K_log_probability P (x₁.val • P.first.generator) z.1.1.1
      (x₂.val • P.second.generator) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2 using 1;
    (by_cases hk : z.1.1.1 = x₁.val • P.first.generator <;> simp [hk])



end DualCurveSecurity.Companion.Second
