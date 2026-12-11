module

public import DualCurveSecurity.First.HonestROM
public import DualCurveSecurity.First.InnerCommute

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁]

noncomputable def honestPrefix (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (s : State) : ProbComp ((Nonzero F₂ × Nonzero F₁) × (Challenge × Challenge) × State) := do
  let k₁ ← $ᵗ (Nonzero F₁)
  let k₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
  let z₁ ← simulateQ primitiveImpl ((answerSecond (innerInput P.encoding₂
    (k₂.val • P.second.generator) (x₂.val • P.second.generator) m)).run s)
  let z₂ ← simulateQ primitiveImpl ((answerFirst (innerInput P.encoding₁
    (k₁.val • P.first.generator) (x₁ • P.first.generator) m)).run z₁.2)
  pure ((k₂, k₁), (z₁.1, z₂.1), z₂.2)

noncomputable def standardSign (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) : Run Envelope := do
  if ¬ inDomain m then return none
  let k₁ ← privateSample ($ᵗ (Nonzero F₁))
  let k₂ ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let h₂ ← answerSecond (innerInput P.encoding₂ (k₂.val • P.second.generator)
    (x₂.val • P.second.generator) m)
  let h₁ ← answerFirst (innerInput P.encoding₁ (k₁.val • P.first.generator)
    (x₁ • P.first.generator) m)
  standardAfter P x₂ x₁ m k₂ k₁ h₂ h₁

/-- The hoisted challenge is moved past an independent prefix. On cache hits
it is discarded; on misses it is exactly the lazy ROM answer. -/
theorem honest_standard_projection (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((honestSign P x₂ x₁ m).run s) =ᵈ
      Prod.map id logCache <$> simulateQ primitiveImpl ((standardSign P x₂ x₁ m).run s) := by
  rw [honest_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp [hm, standardSign]
  · have hh : Prod.map id logCache <$>
        (do let e ← $ᵗ Challenge
            let k₁ ← $ᵗ (Nonzero F₁)
            simulateQ primitiveImpl ((honestTail P x₂ x₁ m e k₁).run s)) =
        (do let e ← $ᵗ Challenge
            let z ← honestPrefix P x₂ x₁ m s
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((honestAfterFirst P x₂ x₁ m e z.1.1 z.1.2 z.2.1.1 z.2.1.2).run z.2.2)) := by
      simp [honest_tail_factor, honestPrefix, map_bind]
    have ht : Prod.map id logCache <$>
        simulateQ primitiveImpl ((standardSign P x₂ x₁ m).run s) =
        (do let z ← honestPrefix P x₂ x₁ m s
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((standardAfter P x₂ x₁ m z.1.1 z.1.2 z.2.1.1 z.2.1.2).run z.2.2)) := by
      simp [standardSign, hm, StateT.run_bind, privateSample, honestPrefix, map_bind]
    rw [ite_eq_right hm, hh, ht]
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Challenge) (honestPrefix P x₂ x₁ m s) _).trans ?_
    apply EvalDistEq.bind_right
    intro z
    exact averaged_after_projection P x₂ x₁ m z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2

omit [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)] in
theorem simulate_base_private {V : Type} (a : Bool) (p : ProbComp V) :
    simulateQ (baseImpl a) (liftM p : OracleComp Base V) = privateSample p := by
  change simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := Run)) + hashImpl a)
    (liftM p : OracleComp Base V) = _
  rw [QueryImpl.simulateQ_add_liftM_left]
  induction p using OracleComp.inductionOn with
  | pure v => simp [privateSample]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, privateSample, liftM_bind] at ih ⊢
    rw [show (HasQuery.toQueryImpl (spec := unifSpec) (m := Run)) q =
      liftM (liftM (unifSpec.query q) : OracleComp FocusSpec (unifSpec.Range q)) from rfl]
    exact bind_congr ih

noncomputable def ordinarySign (P : Suite A₁ A₂) (x : Secrets) (m : Message) : Run Envelope := do
  let v ← simulateQ (baseImpl false) (P.sign x m)
  if inDomain m then modify fun s => { s with signed := m :: s.signed }
  pure v

theorem standard_ordinary (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : Nonzero F₁)
    (m : Message) (s : State) :
    simulateQ primitiveImpl ((standardSign P x₂ x₁.val m).run s) =ᵈ
      simulateQ primitiveImpl ((ordinarySign P (x₁, x₂) m).run s) := by
  by_cases hm : inDomain m
  · have he : simulateQ primitiveImpl ((ordinarySign P (x₁, x₂) m).run s) = (do
        let k₁ ← $ᵗ (Nonzero F₁)
        let k₂ ← $ᵗ (Nonzero F₂)
        let z ← innerFirstThenSecond
          (innerInput P.encoding₁ (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)
          (innerInput P.encoding₂ (k₂.val • P.second.generator) (x₂.val • P.second.generator) m) s
        simulateQ primitiveImpl ((standardAfter P x₂ x₁.val m k₂ k₁ z.1.2 z.1.1).run z.2)) := by
      simp [ordinarySign, Suite.sign, hm, Suite.sampleSecrets, Suite.signWithNonces,
        Suite.oracleTranscript, Suite.publicKey, Suite.response, standardAfter,
        innerFirstThenSecond, StateT.run_bind, simulate_base_private, privateSample,
        Suite.combineForFirst, Suite.envelopeForFirst]
    have ht : simulateQ primitiveImpl ((standardSign P x₂ x₁.val m).run s) = (do
        let k₁ ← $ᵗ (Nonzero F₁)
        let k₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
        let z ← innerSecondThenFirst
          (innerInput P.encoding₁ (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)
          (innerInput P.encoding₂ (k₂.val • P.second.generator) (x₂.val • P.second.generator) m) s
        simulateQ primitiveImpl ((standardAfter P x₂ x₁.val m k₂ k₁ z.1.2 z.1.1).run z.2)) := by
      simp [standardSign, hm, StateT.run_bind, privateSample, innerSecondThenFirst]
    rw [ht, he]
    apply EvalDistEq.bind_right
    intro k₁
    refine ((Sampling.directNonzero_uniform RealEnvelope.n₂ (by decide)).bind_left _).trans ?_
    apply EvalDistEq.bind_right
    intro k₂
    exact (inner_commute
      (innerInput P.encoding₁ (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)
      (innerInput P.encoding₂ (k₂.val • P.second.generator) (x₂.val • P.second.generator) m) s).bind_left _
  · simp [standardSign, ordinarySign, Suite.sign, hm]

end DualCurveSecurity.FirstReduction
