module

public import DualCurveSecurity.First.LoggedGame
public import DualCurveSecurity.AcceptedGame
public import DualCurveSecurity.First.SelectionComplete

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

export SecondReduction (loggedSession logged_adversary_embed logged_verifier_embed valid_log_mem verify_log_probability)

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem honest_session_projection (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : Nonzero F₁)
    {V : Type} (oa : OracleComp SessionSpec V) (s : State) :
    Prod.map id logCache <$>
      (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁.val)) oa).run s =ᵈ
      (simulateQ (loggedSession P (x₁, x₂)) oa).run (logCache s) := by
  apply mapped_run
  rintro ((q | m) | q) t
  · change Prod.map id logCache <$> (erasedBase true q).run t =ᵈ (logBase q).run (logCache t)
    rw [log_base_projection]
  · exact honest_sign_projection P x₂ x₁ m t
  · change Prod.map id logCache <$> (erasedBase false q).run t =ᵈ (logBase q).run (logCache t)
    rw [log_base_projection]

noncomputable def fixedGame (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (x : Secrets) :
    OracleComp Base Bool := do
  let ((m, bs), log) ← P.signature.runWithSigningOracle (P.publicKey x) x
    (adv.main (P.publicKey x) x.2.val)
  let v ← P.verify (P.publicKey x) m bs
  pure (!log.wasQueried m && v)

/-- At fixed independent nonzero secrets, the honest simulator hybrid is
exactly the accepted SPEC signing game after erasing administrative state. -/
theorem fixed_game_honest (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (x₂ : Nonzero F₂) (x₁ : Nonzero F₁) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁.val))
      (session P adv (P.publicKey (x₁, x₂)) x₂.val)).run {}}[RawSuccess z] =
    Pr{let b ← (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
  have he := EvalDistEq.prEvent_eq
    (honest_session_projection P x₂ x₁
      (session P adv (P.publicKey (x₁, x₂)) x₂.val) {})
    (fun z : SessionResult × LogState => z.1.2 = true ∧ z.1.1.1 ∉ z.2.2)
  simp only [prEvent_map, Prod.map, logCache, cache_empty] at he
  rw [show Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁.val))
      (session P adv (P.publicKey (x₁, x₂)) x₂.val)).run {}}[RawSuccess z] = _ from he]
  simp only [session, simulateQ_bind, logged_adversary_embed, logged_verifier_embed,
    simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [signing_log_projection]
  simp only [bind_map_left, log_base_run, bind_pure_comp, prEvent_norm,
    List.append_nil, fixedGame, simulateQ_bind, StateT.run_bind, StateT.run'_eq]
  apply prEvent_bind_congr_of_forall
  intro z
  simpa only [simulateQ_map, StateT.run_map, prEvent_map, prEvent_norm] using verify_log_probability P (P.publicKey (x₁, x₂))
    z.1.1.1 z.1.1.2 z.1.2 z.2

end DualCurveSecurity.FirstReduction
