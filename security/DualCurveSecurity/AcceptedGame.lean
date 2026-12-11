module

public import DualCurveSecurity.LoggedGame
public import DualCurveSecurity.Completeness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def loggedSession (P : Suite A₁ A₂) (x : Secrets) :
    QueryImpl SessionSpec (StateT LogState ProbComp) := loggedHandler P x + logBase

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem honest_session_projection (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : Nonzero F₂)
    {V : Type} (oa : OracleComp SessionSpec V) (s : State) :
    Prod.map id logCache <$>
      (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂.val)) oa).run s =ᵈ
      (simulateQ (loggedSession P (x₁, x₂)) oa).run (logCache s) := by
  apply mapped_run
  rintro ((q | m) | q) t
  · change Prod.map id logCache <$> (erasedBase true q).run t =ᵈ (logBase q).run (logCache t)
    rw [log_base_projection]
  · exact honest_sign_projection P x₁ x₂ m t
  · change Prod.map id logCache <$> (erasedBase false q).run t =ᵈ (logBase q).run (logCache t)
    rw [log_base_projection]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem logged_adversary_embed {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp SigningBase V) :
    simulateQ (loggedSession P x) (simulateQ adversaryEmbed oa) =
      simulateQ (loggedHandler P x) oa := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q next ih =>
    simp [adversaryEmbed, HasQuery.query, loggedSession]
    exact bind_congr (fun u => by simpa only [loggedSession] using ih u)

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem logged_verifier_embed {V : Type} (P : Suite A₁ A₂) (x : Secrets)
    (oa : OracleComp Base V) :
    simulateQ (loggedSession P x) (simulateQ verifierEmbed oa) = simulateQ logBase oa := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q next ih =>
    simp [verifierEmbed, HasQuery.query, loggedSession]
    exact bind_congr (fun u => by simpa only [loggedSession] using ih u)

noncomputable def fixedGame (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x : Secrets) :
    OracleComp Base Bool := do
  let ((m, bs), log) ← P.signature.runWithSigningOracle (P.publicKey x) x
    (adv.main (P.publicKey x) x.1.val)
  let v ← P.verify (P.publicKey x) m bs
  pure (!log.wasQueried m && v)

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
theorem valid_log_mem (log : QueryLog SignSpec) (m : Message) (hm : inDomain m) :
    m ∈ validLog log ↔ log.wasQueried m := by
  simp [validLog, QueryLog.wasQueried_eq_decide_mem_map_fst, hm]

theorem verify_log_probability (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (log : QueryLog SignSpec) (c : HashSpec.QueryCache) :
    Pr{let v ← (simulateQ HashSpec.romImpl (P.verify pk m bs)).run c}[
      v.1 = true ∧ m ∉ validLog log] =
    Pr{let v ← (simulateQ HashSpec.romImpl (P.verify pk m bs)).run c}[
      (!log.wasQueried m && v.1) = true] := by
  by_cases hm : inDomain m
  · apply prEvent_congr
    intro v
    simp only [valid_log_mem log m hm]
    cases hq : log.wasQueried m <;> cases hv : v.1 <;> simp_all
  · rw [P.verify_outside_domain pk m hm bs]
    simp

/-- At fixed independent nonzero secrets, the honest simulator hybrid is
exactly the accepted SPEC signing game after erasing administrative state. -/
theorem fixed_game_honest (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (x₂ : Nonzero F₂) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂.val))
      (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}}[RawSuccess z] =
    Pr{let b ← (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
  have he := EvalDistEq.prEvent_eq
    (honest_session_projection P x₁ x₂
      (session P adv (P.publicKey (x₁, x₂)) x₁.val) {})
    (fun z : SessionResult × LogState => z.1.2 = true ∧ z.1.1.1 ∉ z.2.2)
  simp only [prEvent_map, Prod.map, logCache, cache_empty] at he
  rw [show Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂.val))
      (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}}[RawSuccess z] = _ from he]
  simp only [session, simulateQ_bind, logged_adversary_embed, logged_verifier_embed,
    simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [signing_log_projection]
  simp only [bind_map_left, log_base_run, bind_pure_comp, prEvent_norm,
    List.append_nil, fixedGame, simulateQ_bind, StateT.run_bind, StateT.run'_eq]
  apply prEvent_bind_congr_of_forall
  intro z
  simpa only [simulateQ_map, StateT.run_map, prEvent_map, prEvent_norm] using verify_log_probability P (P.publicKey (x₁, x₂))
    z.1.1.1 z.1.1.2 z.1.2 z.2

end DualCurveSecurity.SecondReduction
