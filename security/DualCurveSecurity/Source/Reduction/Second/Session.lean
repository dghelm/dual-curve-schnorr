module

public import DualCurveSecurity.Source.Reduction.Second.Probability
public import DualCurveSecurity.Source.Reduction.Second.Growth
public import DualCurveSecurity.Source.Reduction.Session

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def sessionImpl (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) :
    QueryImpl (SessionSpec A₁ A₂) Run :=
  handler P x y + (fun r : VerifyRequest A₁ A₂ => simulateQ (baseImpl .second false) (Source.verify P r.1 r.2.1 r.2.2))

/-- Caller bookkeeping separates final verification from adversarial requests. -/
def session (_P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x : F₁) :
    OracleComp (SessionSpec A₁ A₂) (SessionResult A₁) := do
  let r ← simulateQ (adversaryEmbed (A₁ := A₁) (A₂ := A₂)) (adv.main pk x)
  let v ← HasQuery.query (spec := SessionSpec A₁ A₂) (.inr ((r.1, pk.2), r.2.1, r.2.2))
  pure (r, v)

theorem simulate_adversaryEmbed {V : Type} (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (oa : OracleComp Source.SigningBase V) :
    simulateQ (sessionImpl P x y) (simulateQ (adversaryEmbed (A₁ := A₁) (A₂ := A₂)) oa) = simulateQ (handler P x y) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  simp [adversaryEmbed, sessionImpl, HasQuery.query]
  rfl

theorem session_factor (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (x : Nonzero F₁) (y : A₂)
    (s : State) : (simulateQ (sessionImpl P x y) (session P adv (x.val • P.first.generator, y) x.val)).run s = (do
      let r ← (simulateQ (handler P x y) (adv.main (x.val • P.first.generator, y) x.val)).run s
      let v ← (simulateQ (baseImpl .second false) (Source.verify P (r.1.1, y) r.1.2.1 r.1.2.2)).run r.2
      pure ((r.1, v.1), v.2)) := by
  simp only [session, simulateQ_bind, simulateQ_pure, simulate_adversaryEmbed]
  simp [sessionImpl, HasQuery.query, StateT.run_bind]
  rfl

def sessionExperiment (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (x : Nonzero F₁) (y : A₂) :
    ProbComp (Output A₂) :=
  (fun z => Output.mk (select P (z.1.1.1, y) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) z.2) <$>
    (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x y)) (session P adv (x.val • P.first.generator, y) x.val)).run {}

theorem main_sessions (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    simulateQ primitiveImpl (main P adv y) = (do
      let x ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      sessionExperiment P adv x y) := by
  simp_rw [sessionExperiment, ← QueryImpl.simulateQ_mapStateTBase_run, session_factor]
  simp [main, finish, map_bind]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem session_hash_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x : F₁)
    (qa : Nat) (ha : IsQueryBoundP (adv.main pk x) Source.hashQuery qa) :
    IsQueryBoundP (session P adv pk x) (sessionHash (A₁ := A₁) (A₂ := A₂)) qa := by
  have he : IsQueryBoundP (simulateQ (adversaryEmbed (A₁ := A₁) (A₂ := A₂)) (adv.main pk x)) (sessionHash (A₁ := A₁) (A₂ := A₂)) qa :=
    ha.simulateQ_of_step (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  unfold session
  apply isQueryBoundP_bind (m := 0) he
  intro r _
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using
    (show IsQueryBoundP (HasQuery.query (spec := SessionSpec A₁ A₂) (.inr ((r.1, pk.2), r.2.1, r.2.2))) (sessionHash (A₁ := A₁) (A₂ := A₂)) 0 by
      simp [HasQuery.query])

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem session_triple_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x : F₁)
    (qs : Nat) (hs : IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    IsQueryBoundP (session P adv pk x) (sessionTriple (A₁ := A₁) (A₂ := A₂)) (qs+1) := by
  have he : IsQueryBoundP (simulateQ (adversaryEmbed (A₁ := A₁) (A₂ := A₂)) (adv.main pk x)) (sessionTriple (A₁ := A₁) (A₂ := A₂)) qs :=
    hs.simulateQ_of_step (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  unfold session
  apply isQueryBoundP_bind he
  intro r _
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using
    (show IsQueryBoundP (HasQuery.query (spec := SessionSpec A₁ A₂) (.inr ((r.1, pk.2), r.2.1, r.2.2))) (sessionTriple (A₁ := A₁) (A₂ := A₂)) 1 by
      simp [HasQuery.query])

end DualCurveSecurity.Source.Reduction.Second
