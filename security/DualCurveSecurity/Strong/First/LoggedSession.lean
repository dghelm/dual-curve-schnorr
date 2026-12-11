module

public import DualCurveSecurity.Strong.First.Session
public import DualCurveSecurity.Strong.First.ReturnedRun
public import DualCurveSecurity.Strong.First.SelectionComplete
public import DualCurveSecurity.Strong.SigningLog

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

abbrev LoggedResult (A : Type) := ((A × Message × Envelope) × QueryLog SigningBase) × Bool

def loggedSession (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (pk : A₁ × A₂) (x₂ : F₂) : OracleComp SessionSpec (LoggedResult A₂) := do
  let r ← simulateQ adversaryEmbed (adv.main pk x₂).withQueryLog
  let v ← simulateQ verifierEmbed (P.verify (pk.1, r.1.1) r.1.2.1 r.1.2.2)
  pure (r, v)

def eraseLogResult {A : Type} (z : LoggedResult A) : SessionResult A := (z.1.1, z.2)

theorem loggedSession_erasure (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (pk : A₁ × A₂) (x : F₂) :
    eraseLogResult <$> loggedSession P adv pk x = session P adv pk x := by
  simp only [loggedSession, session, map_bind]
  have he := simulate_logged_erasure adversaryEmbed (adv.main pk x)
  have h := congrArg (fun oa => oa >>= fun r => do
    let v ← simulateQ verifierEmbed (P.verify (pk.1, r.1) r.2.1 r.2.2)
    pure (r, v)) he
  simpa [bind_map_left, eraseLogResult] using h

def fullSession (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x₂ : Nonzero F₂) (y : A₁) : ProbComp (LoggedResult A₂ × State) :=
  (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₂ y))
    (loggedSession P adv (y, x₂.val • P.second.generator) x₂.val)).run {}

def fullRaw (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    ProbComp (Nonzero F₂ × (LoggedResult A₂ × State)) := do
  let x₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
  let z ← fullSession P adv x₂ y
  pure (x₂, z)

def projectRaw (P : Suite A₁ A₂) (y : A₁)
    (r : Nonzero F₂ × (LoggedResult A₂ × State)) : Output A₁ :=
  ⟨select P (y, r.2.1.1.1.1) r.2.1.1.1.2.1 r.2.1.1.1.2.2 r.2.1.2 r.2.2, r.2.2⟩

theorem raw_main_projection (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    projectRaw P y <$> fullRaw P adv y = simulateQ primitiveImpl (main P adv y) := by
  rw [main_sessions]
  simp only [fullRaw, map_bind]
  apply bind_congr
  intro x₂
  have he := congrArg (fun oa =>
      (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₂ y)) oa).run {})
    (loggedSession_erasure P adv (y, x₂.val • P.second.generator) x₂.val)
  simp only [simulateQ_map, StateT.run_map] at he
  unfold sessionExperiment
  dsimp only
  rw [← he]
  simp [fullSession, projectRaw, eraseLogResult, Functor.map_map]

theorem full_session_factor (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x₂ : Nonzero F₂) (y : A₁) : fullSession P adv x₂ y = (do
      let r ← simulateQ primitiveImpl ((simulateQ (handler P x₂ y)
        (adv.main (y, x₂.val • P.second.generator) x₂.val).withQueryLog).run {})
      let v ← simulateQ primitiveImpl ((simulateQ (baseImpl false)
        (P.verify (y, r.1.1.1) r.1.1.2.1 r.1.1.2.2)).run r.2)
      pure ((r.1, v.1), v.2)) := by
  rw [fullSession, ← QueryImpl.simulateQ_mapStateTBase_run]
  simp [loggedSession, simulate_adversaryEmbed, simulate_verifierEmbed, StateT.run_bind]

/-- At every complete logged run, each signing-origin cell has an actual
returned byte-string witness, even when later simulation failures occur. -/
theorem full_session_returnedGood (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x₂ : Nonzero F₂) (y : A₁) (hy : y ≠ 0) (z : LoggedResult A₂ × State)
    (hz : z ∈ support (fullSession P adv x₂ y)) :
    ReturnedGood P (y, x₂.val • P.second.generator) z.2 (signingReplies z.1.1.2) := by
  rw [full_session_factor] at hz
  obtain ⟨r, hr, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨v, hv, hz⟩ := mem_support_bind_peel _ _ hz
  rw [mem_support_pure_iff] at hz
  subst z
  have hg := logged_run_returnedGood P x₂ y hy _ {} [] (returnedGood_empty P _ _) r
    (support_simulateQ_subset primitiveImpl _ hr)
  exact verify_returnedGood P _ (y, r.1.1.1) _ _ r.2 _ (by simpa using hg) v
    (support_simulateQ_subset primitiveImpl _ hv)

theorem full_session_verify_support (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x₂ : Nonzero F₂) (y : A₁) (z : LoggedResult A₂ × State)
    (hz : z ∈ support (fullSession P adv x₂ y)) (hv : z.1.2 = true) :
    ∃ before, (true, z.2) ∈ support ((simulateQ (baseImpl false)
      (P.verify (y, z.1.1.1.1) z.1.1.1.2.1 z.1.1.1.2.2)).run before) := by
  rw [full_session_factor] at hz
  obtain ⟨r, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨v, hv', hz⟩ := mem_support_bind_peel _ _ hz
  rw [mem_support_pure_iff] at hz
  subst z
  refine ⟨r.2, ?_⟩
  simpa only [← hv] using support_simulateQ_subset primitiveImpl _ hv'

end DualCurveSecurity.Strong.First
