module

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Companion.First.FocusAccounting
public import DualCurveSecurity.Companion.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

def session (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (pk : A₁ × A₂) (x₂ : F₂) :
    OracleComp SessionSpec (SessionResult A₂) := do
  let r ← simulateQ adversaryEmbed (adv.main pk x₂)
  let v ← simulateQ verifierEmbed (P.verify (pk.1, r.1) r.2.1 r.2.2)
  pure (r, v)


theorem session_run (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₂ : Nonzero F₂) (y : A₁)
    (s : State) :
    (simulateQ (sessionImpl P x₂ y)
      (session P adv (y, x₂.val • P.second.generator) x₂.val)).run s = (do
      let r ← (simulateQ (handler P x₂ y)
        (adv.main (y, x₂.val • P.second.generator) x₂.val)).run s
      let v ← (simulateQ (baseImpl false)
        (P.verify (y, r.1.1) r.1.2.1 r.1.2.2)).run r.2
      pure ((r.1, v.1), v.2)) := by
  simp [session, simulate_adversaryEmbed, simulate_verifierEmbed, StateT.run_bind]


def sessionExperiment (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₂ : Nonzero F₂) (y : A₁) :
    ProbComp (Output A₁) :=
  let pk := (y, x₂.val • P.second.generator)
  (fun z => DualCurveSecurity.SecondReduction.Output.mk (select P (y, z.1.1.1) z.1.1.2.1 z.1.1.2.2
    (z.1.2 && (decide (z.1.1.1 ≠ pk.2) || !z.2.signed.contains z.1.1.2.1)) z.2) z.2) <$>
    (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₂ y)) (session P adv pk x₂.val)).run {}

/-- Exact caller-tagged representation of the actual source distribution. -/

theorem main_sessions (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) :
    simulateQ primitiveImpl (main P adv y) = (do
      let x₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
      sessionExperiment P adv x₂ y) := by
  simp_rw [sessionExperiment, ← QueryImpl.simulateQ_mapStateTBase_run, session_run]
  simp [main, map_bind]


theorem session_inner_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (pk : A₁ × A₂) (x₂ : F₂)
    (qa₁ qs : Nat) (ha₁ : IsQueryBoundP (adv.main pk x₂) firstQuery qa₁)
    (hs : IsQueryBoundP (adv.main pk x₂) signQuery qs) :
    IsQueryBoundP (session P adv pk x₂) sessionInner (qa₁ + qs + 1) := by
  have ha : IsQueryBoundP (simulateQ adversaryEmbed (adv.main pk x₂)) sessionInner (qa₁ + qs) :=
    (ha₁.or hs).simulateQ_of_step
      (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  unfold session
  apply isQueryBoundP_bind ha
  intro r _
  have hv : IsQueryBoundP (simulateQ verifierEmbed (P.verify (pk.1, r.1) r.2.1 r.2.2)) sessionInner 1 :=
    (verify_inner_bound P (pk.1, r.1) r.2.1 r.2.2).simulateQ_of_step
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using hv


end DualCurveSecurity.Companion.First
