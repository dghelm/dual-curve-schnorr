module

public import DualCurveSecurity.Strong.Second.Session
public import DualCurveSecurity.Strong.Second.ReturnedRun
public import DualCurveSecurity.Strong.Second.SelectionComplete
public import DualCurveSecurity.Strong.SigningLog

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
open DualCurveSecurity.SecondReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

abbrev LoggedResult (A : Type) := ((A × Message × Envelope) × QueryLog SigningBase) × Bool

def loggedSession (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (pk : A₁ × A₂) (x₁ : F₁) : OracleComp SessionSpec (LoggedResult A₁) := do
  let r ← simulateQ adversaryEmbed (adv.main pk x₁).withQueryLog
  let v ← simulateQ verifierEmbed (P.verify (r.1.1, pk.2) r.1.2.1 r.1.2.2)
  pure (r, v)

def eraseLogResult {A : Type} (z : LoggedResult A) : SessionResult A := (z.1.1, z.2)

theorem loggedSession_erasure (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x : F₁) :
    eraseLogResult <$> loggedSession P adv pk x = session P adv pk x := by
  simp only [loggedSession, session, map_bind]
  have he := simulate_logged_erasure adversaryEmbed (adv.main pk x)
  have h := congrArg (fun oa => oa >>= fun r => do
    let v ← simulateQ verifierEmbed (P.verify (r.1, pk.2) r.2.1 r.2.2)
    pure (r, v)) he
  simpa [bind_map_left, eraseLogResult] using h

def fullSession (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) : ProbComp (LoggedResult A₁ × State) :=
  (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y))
    (loggedSession P adv (x₁.val • P.first.generator, y) x₁.val)).run {}

def fullRaw (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    ProbComp (Nonzero F₁ × (LoggedResult A₁ × State)) := do
  let x₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  let z ← fullSession P adv x₁ y
  pure (x₁, z)

def projectRaw (P : Suite A₁ A₂) (y : A₂)
    (r : Nonzero F₁ × (LoggedResult A₁ × State)) : Output A₂ :=
  ⟨select P (r.2.1.1.1.1, y) r.2.1.1.1.2.1 r.2.1.1.1.2.2 r.2.1.2 r.2.2, r.2.2⟩

theorem raw_main_projection (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    projectRaw P y <$> fullRaw P adv y = simulateQ primitiveImpl (main P adv y) := by
  rw [main_sessions]
  simp only [fullRaw, map_bind]
  apply bind_congr
  intro x₁
  have he := congrArg (fun oa =>
      (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y)) oa).run {})
    (loggedSession_erasure P adv (x₁.val • P.first.generator, y) x₁.val)
  simp only [simulateQ_map, StateT.run_map] at he
  unfold sessionExperiment
  dsimp only
  rw [← he]
  simp [fullSession, projectRaw, eraseLogResult, Functor.map_map]

theorem full_session_factor (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) : fullSession P adv x₁ y = (do
      let r ← simulateQ primitiveImpl ((simulateQ (handler P x₁ y)
        (adv.main (x₁.val • P.first.generator, y) x₁.val).withQueryLog).run {})
      let v ← simulateQ primitiveImpl ((simulateQ (baseImpl false)
        (P.verify (r.1.1.1, y) r.1.1.2.1 r.1.1.2.2)).run r.2)
      pure ((r.1, v.1), v.2)) := by
  rw [fullSession, ← QueryImpl.simulateQ_mapStateTBase_run]
  simp [loggedSession, simulate_adversaryEmbed, simulate_verifierEmbed, StateT.run_bind]

/-- At every complete logged run, each signing-origin cell has an actual
returned byte-string witness, even when later simulation failures occur. -/
theorem full_session_returnedGood (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) (hy : y ≠ 0) (z : LoggedResult A₁ × State)
    (hz : z ∈ support (fullSession P adv x₁ y)) :
    ReturnedGood P (x₁.val • P.first.generator, y) z.2 (signingReplies z.1.1.2) := by
  rw [full_session_factor] at hz
  obtain ⟨r, hr, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨v, hv, hz⟩ := mem_support_bind_peel _ _ hz
  rw [mem_support_pure_iff] at hz
  subst z
  have hg := logged_run_returnedGood P x₁ y hy _ {} [] (returnedGood_empty P _ _) r
    (support_simulateQ_subset primitiveImpl _ hr)
  exact verify_returnedGood P _ (r.1.1.1, y) _ _ r.2 _ (by simpa using hg) v
    (support_simulateQ_subset primitiveImpl _ hv)

theorem full_session_verify_support (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) (z : LoggedResult A₁ × State)
    (hz : z ∈ support (fullSession P adv x₁ y)) (hv : z.1.2 = true) :
    ∃ before, (true, z.2) ∈ support ((simulateQ (baseImpl false)
      (P.verify (z.1.1.1.1, y) z.1.1.1.2.1 z.1.1.1.2.2)).run before) := by
  rw [full_session_factor] at hz
  obtain ⟨r, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨v, hv', hz⟩ := mem_support_bind_peel _ _ hz
  rw [mem_support_pure_iff] at hz
  subst z
  refine ⟨r.2, ?_⟩
  simpa only [← hv] using support_simulateQ_subset primitiveImpl _ hv'

end DualCurveSecurity.Strong.Second
