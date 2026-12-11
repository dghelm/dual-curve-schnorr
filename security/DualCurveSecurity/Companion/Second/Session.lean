module

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.SecondHazards
public import DualCurveSecurity.Companion.Second.FocusAccounting
public import DualCurveSecurity.Companion.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

/-- Caller tags prevent final verification from becoming a replay focus. -/
def session (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x₁ : F₁) :
    OracleComp SessionSpec (SessionResult A₁) := do
  let r ← simulateQ adversaryEmbed (adv.main pk x₁)
  let v ← simulateQ verifierEmbed (P.verify (r.1, pk.2) r.2.1 r.2.2)
  pure (r, v)

theorem session_run (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₁ : Nonzero F₁) (y : A₂)
    (s : State) :
    (simulateQ (sessionImpl P x₁ y)
      (session P adv (x₁.val • P.first.generator, y) x₁.val)).run s = (do
      let r ← (simulateQ (handler P x₁ y)
        (adv.main (x₁.val • P.first.generator, y) x₁.val)).run s
      let v ← (simulateQ (baseImpl false)
        (P.verify (r.1.1, y) r.1.2.1 r.1.2.2)).run r.2
      pure ((r.1, v.1), v.2)) := by
  simp [session, simulate_adversaryEmbed, simulate_verifierEmbed, StateT.run_bind]

def sessionExperiment (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₁ : Nonzero F₁) (y : A₂) :
    ProbComp (Output A₂) :=
  let pk := (x₁.val • P.first.generator, y)
  (fun z => Output.mk (select P (z.1.1.1, y) z.1.1.2.1 z.1.1.2.2
    (z.1.2 && (decide (z.1.1.1 ≠ pk.1) || !z.2.signed.contains z.1.1.2.1)) z.2) z.2) <$>
    (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y)) (session P adv pk x₁.val)).run {}

/-- Exact caller-tagged representation of the actual source distribution. -/
theorem main_sessions (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    simulateQ primitiveImpl (main P adv y) = (do
      let x₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      sessionExperiment P adv x₁ y) := by
  simp_rw [sessionExperiment, ← QueryImpl.simulateQ_mapStateTBase_run, session_run]
  simp [main, map_bind]

theorem session_inner_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x₁ : F₁)
    (qa₂ qs : Nat) (ha₂ : IsQueryBoundP (adv.main pk x₁) secondQuery qa₂)
    (hs : IsQueryBoundP (adv.main pk x₁) signQuery qs) :
    IsQueryBoundP (session P adv pk x₁) sessionInner (qa₂ + qs + 1) := by
  have ha : IsQueryBoundP (simulateQ adversaryEmbed (adv.main pk x₁)) sessionInner (qa₂ + qs) :=
    (ha₂.or hs).simulateQ_of_step
      (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  unfold session
  apply isQueryBoundP_bind ha
  intro r _
  have hv : IsQueryBoundP (simulateQ verifierEmbed (P.verify (r.1, pk.2) r.2.1 r.2.2)) sessionInner 1 :=
    (verify_inner_bound P (r.1, pk.2) r.2.1 r.2.2).simulateQ_of_step
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using hv


end DualCurveSecurity.Companion.Second
