module

public import DualCurveSecurity.First.Hazards
public import DualCurveSecurity.First.FocusAccounting
public import DualCurveSecurity.Session

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

export SecondReduction (SessionSpec SessionResult adversaryEmbed verifierEmbed)

abbrev baseFirst : Base.Domain → Prop
  | .inr (.inl _) => True
  | _ => False
abbrev baseCombine : Base.Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False
instance : DecidablePred baseFirst := fun q => by
  rcases q with q | (b | (b | b)) <;> dsimp [baseFirst] <;> infer_instance
instance : DecidablePred baseCombine := fun q => by
  rcases q with q | (b | (b | b)) <;> dsimp [baseCombine] <;> infer_instance
abbrev sessionInner : SessionSpec.Domain → Prop
  | .inl q => innerCharged q
  | .inr q => baseFirst q
abbrev sessionCombine : SessionSpec.Domain → Prop
  | .inl q => combineCharged q
  | .inr q => baseCombine q
instance : DecidablePred sessionInner := fun q => by
  rcases q with q | q <;> dsimp [sessionInner] <;> infer_instance
instance : DecidablePred sessionCombine := fun q => by
  rcases q with q | q <;> dsimp [sessionCombine] <;> infer_instance

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

def session (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (pk : A₁ × A₂) (x₂ : F₂) :
    OracleComp SessionSpec SessionResult := do
  let r ← simulateQ adversaryEmbed (adv.main pk x₂)
  let v ← simulateQ verifierEmbed (P.verify pk r.1 r.2)
  pure (r, v)

def sessionImpl (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) : QueryImpl SessionSpec Run :=
  handler P x₂ y + baseImpl false

omit [DecidableEq A₂] in
theorem simulate_adversaryEmbed {V : Type} (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp SigningBase V) :
    simulateQ (sessionImpl P x₂ y) (simulateQ adversaryEmbed oa) =
      simulateQ (handler P x₂ y) oa := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q k ih =>
    simp [adversaryEmbed, HasQuery.query, sessionImpl]
    exact bind_congr (fun u => by simpa only [sessionImpl] using ih u)

omit [DecidableEq A₂] in
theorem simulate_verifierEmbed {V : Type} (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp Base V) :
    simulateQ (sessionImpl P x₂ y) (simulateQ verifierEmbed oa) =
      simulateQ (baseImpl false) oa := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q k ih =>
    simp [verifierEmbed, HasQuery.query, sessionImpl]
    exact bind_congr (fun u => by simpa only [sessionImpl] using ih u)

theorem session_run (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₂ : Nonzero F₂) (y : A₁)
    (s : State) :
    (simulateQ (sessionImpl P x₂ y)
      (session P adv (y, x₂.val • P.second.generator) x₂.val)).run s = (do
      let r ← (simulateQ (handler P x₂ y)
        (adv.main (y, x₂.val • P.second.generator) x₂.val)).run s
      let v ← (simulateQ (baseImpl false)
        (P.verify (y, x₂.val • P.second.generator) r.1.1 r.1.2)).run r.2
      pure ((r.1, v.1), v.2)) := by
  simp [session, simulate_adversaryEmbed, simulate_verifierEmbed, StateT.run_bind]

def sessionExperiment (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₂ : Nonzero F₂) (y : A₁) :
    ProbComp (Output A₁) :=
  let pk := (y, x₂.val • P.second.generator)
  (fun z => DualCurveSecurity.SecondReduction.Output.mk (select P pk z.1.1.1 z.1.1.2 z.1.2 z.2) z.2) <$>
    (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₂ y)) (session P adv pk x₂.val)).run {}

/-- Exact caller-tagged representation of the actual source distribution. -/
theorem main_sessions (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) :
    simulateQ primitiveImpl (main P adv y) = (do
      let x₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
      sessionExperiment P adv x₂ y) := by
  simp_rw [sessionExperiment, ← QueryImpl.simulateQ_mapStateTBase_run, session_run]
  simp [main, map_bind]

theorem verify_inner_bound (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    IsQueryBoundP (P.verify pk m bs) baseFirst 1 := by
  cases bs with
  | none => simp [Suite.verify]
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Suite.verify, hd]
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig
      · simp [Suite.verify, hd, hv, Suite.oracleTranscript, query₁, query₂, queryC,
          HasQuery.query, isQueryBoundP_query_bind_iff]
      · simp [Suite.verify, hd, hv]

theorem session_inner_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (pk : A₁ × A₂) (x₂ : F₂)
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
  have hv : IsQueryBoundP (simulateQ verifierEmbed (P.verify pk r.1 r.2)) sessionInner 1 :=
    (verify_inner_bound P pk r.1 r.2).simulateQ_of_step
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using hv

end DualCurveSecurity.FirstReduction
