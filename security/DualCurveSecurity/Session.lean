module

public import DualCurveSecurity.SecondHazards
public import DualCurveSecurity.FocusAccounting

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

/-- Caller tags prevent final verification from becoming a replay focus. -/
abbrev SessionSpec := SigningBase + Base
abbrev SessionResult := (Message × Envelope) × Bool

def adversaryEmbed : QueryImpl SigningBase (OracleComp SessionSpec) :=
  fun q => HasQuery.query (spec := SessionSpec) (.inl q)
def verifierEmbed : QueryImpl Base (OracleComp SessionSpec) :=
  fun q => HasQuery.query (spec := SessionSpec) (.inr q)

abbrev baseSecond : Base.Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False
abbrev baseCombine : Base.Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False
instance : DecidablePred baseSecond := fun q => by
  rcases q with q | (b | (b | b)) <;> dsimp [baseSecond] <;> infer_instance
instance : DecidablePred baseCombine := fun q => by
  rcases q with q | (b | (b | b)) <;> dsimp [baseCombine] <;> infer_instance
abbrev sessionInner : SessionSpec.Domain → Prop
  | .inl q => innerCharged q
  | .inr q => baseSecond q
abbrev sessionCombine : SessionSpec.Domain → Prop
  | .inl q => combineCharged q
  | .inr q => baseCombine q
instance : DecidablePred sessionInner := fun q => by
  rcases q with q | q <;> dsimp [sessionInner] <;> infer_instance
instance : DecidablePred sessionCombine := fun q => by
  rcases q with q | q <;> dsimp [sessionCombine] <;> infer_instance

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def session (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x₁ : F₁) :
    OracleComp SessionSpec SessionResult := do
  let r ← simulateQ adversaryEmbed (adv.main pk x₁)
  let v ← simulateQ verifierEmbed (P.verify pk r.1 r.2)
  pure (r, v)

def sessionImpl (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) : QueryImpl SessionSpec Run :=
  handler P x₁ y + baseImpl false

omit [DecidableEq A₁] in
theorem simulate_adversaryEmbed {V : Type} (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (oa : OracleComp SigningBase V) :
    simulateQ (sessionImpl P x₁ y) (simulateQ adversaryEmbed oa) =
      simulateQ (handler P x₁ y) oa := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q k ih =>
    simp [adversaryEmbed, HasQuery.query, sessionImpl]
    exact bind_congr (fun u => by simpa only [sessionImpl] using ih u)

omit [DecidableEq A₁] in
theorem simulate_verifierEmbed {V : Type} (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (oa : OracleComp Base V) :
    simulateQ (sessionImpl P x₁ y) (simulateQ verifierEmbed oa) =
      simulateQ (baseImpl false) oa := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q k ih =>
    simp [verifierEmbed, HasQuery.query, sessionImpl]
    exact bind_congr (fun u => by simpa only [sessionImpl] using ih u)

theorem session_run (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₁ : Nonzero F₁) (y : A₂)
    (s : State) :
    (simulateQ (sessionImpl P x₁ y)
      (session P adv (x₁.val • P.first.generator, y) x₁.val)).run s = (do
      let r ← (simulateQ (handler P x₁ y)
        (adv.main (x₁.val • P.first.generator, y) x₁.val)).run s
      let v ← (simulateQ (baseImpl false)
        (P.verify (x₁.val • P.first.generator, y) r.1.1 r.1.2)).run r.2
      pure ((r.1, v.1), v.2)) := by
  simp [session, simulate_adversaryEmbed, simulate_verifierEmbed, StateT.run_bind]

def sessionExperiment (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₁ : Nonzero F₁) (y : A₂) :
    ProbComp (Output A₂) :=
  let pk := (x₁.val • P.first.generator, y)
  (fun z => Output.mk (select P pk z.1.1.1 z.1.1.2 z.1.2 z.2) z.2) <$>
    (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y)) (session P adv pk x₁.val)).run {}

/-- Exact caller-tagged representation of the actual source distribution. -/
theorem main_sessions (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    simulateQ primitiveImpl (main P adv y) = (do
      let x₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      sessionExperiment P adv x₁ y) := by
  simp_rw [sessionExperiment, ← QueryImpl.simulateQ_mapStateTBase_run, session_run]
  simp [main, map_bind]

theorem verify_inner_bound (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    IsQueryBoundP (P.verify pk m bs) baseSecond 1 := by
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
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x₁ : F₁)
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
  have hv : IsQueryBoundP (simulateQ verifierEmbed (P.verify pk r.1 r.2)) sessionInner 1 :=
    (verify_inner_bound P pk r.1 r.2).simulateQ_of_step
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using hv

end DualCurveSecurity.SecondReduction
