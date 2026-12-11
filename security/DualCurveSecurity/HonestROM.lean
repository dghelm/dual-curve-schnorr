module

public import DualCurveSecurity.SelectionComplete
public import VCVio.OracleComp.SimSemantics.StateT.Measure

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Managed
open DCS OracleComp OracleSpec

abbrev LogState := HashSpec.QueryCache × List Message
def logCache (s : State) : LogState := (cache s, s.signed)

def logBase : QueryImpl Base (StateT LogState ProbComp) := fun q => StateT.mk fun s =>
  (fun z => (z.1, (z.2, s.2))) <$> (HashSpec.romImpl q).run s.1

/-- Equality in distribution of joint answer and projected state composes
through arbitrary adaptive oracle computations. -/
theorem mapped_run {ι V S T : Type} {spec : OracleSpec ι}
    (left : QueryImpl spec (StateT S ProbComp))
    (right : QueryImpl spec (StateT T ProbComp)) (project : S → T)
    (hstep : ∀ q s, Prod.map id project <$> (left q).run s =ᵈ (right q).run (project s))
    (oa : OracleComp spec V) (s : S) :
    Prod.map id project <$> (simulateQ left oa).run s =ᵈ
      (simulateQ right oa).run (project s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure v => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_right _ (fun (z : spec.Range q × S) => ih z.1 z.2)).trans ?_
    have h := (hstep q s).bind_left (fun (z : spec.Range q × T) => (simulateQ right (next z.1)).run z.2)
    simpa only [bind_map_left, Prod.map, id_eq] using h

theorem log_base_projection (a : Bool) (q : Base.Domain) (s : State) :
    Prod.map id logCache <$> (erasedBase a q).run s = (logBase q).run (logCache s) := by
  rcases q with q | (b | (b | b))
  · simp [erasedBase, QueryImpl.mapStateTBase, baseImpl, StateT.run_monadLift,
      SecondReduction.primitiveImpl, unifFwdImpl, HasQuery.query,
      Functor.map_map, logBase, logCache]
  · change Prod.map id logCache <$>
      simulateQ SecondReduction.primitiveImpl ((answerFirst b).run s) = _
    cases hc : s.first.lookup b with
    | none =>
      change _ = (fun z => (z.1, (z.2, s.signed))) <$>
        (HashSpec.randomOracle (.inl b)).run (cache s)
      rw [QueryImpl.withCaching_run_none _ (show cache s (.inl b) = none from hc)]
      simp [answerFirst, StateT.run_bind, privateSample, hc, Functor.map_map,
        cache_first, uniformSampleImpl, logCache]
    | some h =>
      change _ = (fun z => (z.1, (z.2, s.signed))) <$>
        (HashSpec.randomOracle (.inl b)).run (cache s)
      rw [QueryImpl.withCaching_run_some _ (show cache s (.inl b) = some h from hc)]
      simp [answerFirst, StateT.run_bind, hc, logCache]
  · change Prod.map id logCache <$>
      simulateQ SecondReduction.primitiveImpl ((answerSecond b).run s) =
        (fun z => (z.1, (z.2, s.signed))) <$>
          (HashSpec.randomOracle (.inr (.inl b))).run (cache s)
    cases hc : s.second.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _ (show cache s (.inr (.inl b)) = none from hc)]
      simp [answerSecond, StateT.run_bind, privateSample, observe, hc, Functor.map_map,
        cache_second, uniformSampleImpl, logCache]
      rfl
    | some h =>
      rw [QueryImpl.withCaching_run_some _ (show cache s (.inr (.inl b)) = some h from hc),
        answerSecond_hit s b h hc]
      simp [cache, recordSecond, logCache]
  · change Prod.map id logCache <$>
      simulateQ SecondReduction.primitiveImpl ((answerCombine a b).run s) =
        (fun z => (z.1, (z.2, s.signed))) <$>
          (HashSpec.randomOracle (.inr (.inr b))).run (cache s)
    cases hc : s.combine.lookup b with
    | none =>
      rw [QueryImpl.withCaching_run_none _
        (show cache s (.inr (.inr b)) = none by simp [cache, hc])]
      cases a <;>
        simp [answerCombine, StateT.run_bind, privateSample, observe, hc,
          Functor.map_map, uniformSampleImpl, logCache]
      all_goals
        congr 1
        funext h
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact cache_combine s b h _ _
          · rfl
    | some entry =>
      rw [QueryImpl.withCaching_run_some _
        (show cache s (.inr (.inr b)) = some entry.1 by simp [cache, hc]),
        answerCombine_hit a s b entry.1 entry.2 hc]
      simp [logCache]
      rfl

end DualCurveSecurity.Managed

namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

def standardAfter (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message)
    (k₁ : Nonzero F₁) (k₂ : Nonzero F₂) (h₁ h₂ : Challenge) : Run Envelope := do
  let e ← answerCombine false (combineInput P.encoding₁ P.encoding₂
    (x₁.val • P.first.generator) (x₂ • P.second.generator) h₁ h₂)
  modify fun s => { s with signed := m :: s.signed }
  pure (some (Suite.envelope
    ⟨k₁.val + RealEnvelope.reduce₁ e * x₁.val, k₂.val + RealEnvelope.reduce₂ e * x₂, e⟩))

theorem averaged_after_projection (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (k₁ : Nonzero F₁) (k₂ : Nonzero F₂) (h₁ h₂ : Challenge) (s : State) :
    (do let e ← $ᵗ Challenge
        Prod.map id logCache <$> simulateQ primitiveImpl
          ((honestAfterSecond P x₁ x₂ m e k₁ k₂ h₁ h₂).run s)) =ᵈ
      Prod.map id logCache <$> simulateQ primitiveImpl
        ((standardAfter P x₁ x₂ m k₁ k₂ h₁ h₂).run s) := by
  let input := combineInput P.encoding₁ P.encoding₂
    (x₁.val • P.first.generator) (x₂ • P.second.generator) h₁ h₂
  cases hc : s.combine.lookup input with
  | none =>
    have hcache (e : Challenge) : cache
        { recordCombine s input with
          combine := s.combine.insert input (e, .signing)
          programmed := (input, m) :: s.programmed
          signed := m :: s.signed } =
        (cache s).cacheQuery (.inr (.inr input)) e :=
      cache_combine s input e .signing s.focusCount
    have hcache' (e : Challenge) : cache
        { recordCombine s input with
          combine := s.combine.insert input (e, .verification)
          signed := m :: s.signed } = (cache s).cacheQuery (.inr (.inr input)) e :=
      cache_combine s input e .verification s.focusCount
    simp [honestAfterSecond, standardAfter, program, answerCombine, StateT.run_bind, hc, input,
      privateSample, observe, Functor.map_map, logCache]
    let : MeasurableSpace (Envelope × LogState) := ⊤
    apply EvalDistEq.of_evalDist_eq
    apply congrArg evalDist
    congr 1
    funext e
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact (hcache e).trans (hcache' e).symm
      · rfl
  | some entry =>
    have he : ∀ e, (honestAfterSecond P x₁ x₂ m e k₁ k₂ h₁ h₂).run s =
        (standardAfter P x₁ x₂ m k₁ k₂ h₁ h₂).run s := by
      intro e
      simp [honestAfterSecond, standardAfter, StateT.run_bind, hc, input]
    simp only [he]
    exact OracleComp.EvalDistEq.bind_const _ _

end DualCurveSecurity.SecondReduction
