module

public import DualCurveSecurity.HonestROM

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

noncomputable def honestPrefix (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (s : State) : ProbComp (Nonces × (Challenge × Challenge) × State) := do
  let k₂ ← $ᵗ (Nonzero F₂)
  let k₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  let z₁ ← simulateQ primitiveImpl ((answerFirst (innerInput P.encoding₁
    (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)).run s)
  let z₂ ← simulateQ primitiveImpl ((answerSecond (innerInput P.encoding₂
    (k₂.val • P.second.generator) (x₂ • P.second.generator) m)).run z₁.2)
  pure ((k₁, k₂), (z₁.1, z₂.1), z₂.2)

noncomputable def standardSign (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) : Run Envelope := do
  if ¬ inDomain m then return none
  let k₂ ← privateSample ($ᵗ (Nonzero F₂))
  let k₁ ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  let h₁ ← answerFirst (innerInput P.encoding₁ (k₁.val • P.first.generator)
    (x₁.val • P.first.generator) m)
  let h₂ ← answerSecond (innerInput P.encoding₂ (k₂.val • P.second.generator)
    (x₂ • P.second.generator) m)
  standardAfter P x₁ x₂ m k₁ k₂ h₁ h₂

/-- The hoisted challenge is moved past an independent prefix. On cache hits
it is discarded; on misses it is exactly the lazy ROM answer. -/
theorem honest_standard_projection (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((honestSign P x₁ x₂ m).run s) =ᵈ
      Prod.map id logCache <$> simulateQ primitiveImpl ((standardSign P x₁ x₂ m).run s) := by
  rw [honest_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp [hm, standardSign]
  · have hh : Prod.map id logCache <$>
        (do let e ← $ᵗ Challenge
            let k₂ ← $ᵗ (Nonzero F₂)
            simulateQ primitiveImpl ((honestTail P x₁ x₂ m e k₂).run s)) =
        (do let e ← $ᵗ Challenge
            let z ← honestPrefix P x₁ x₂ m s
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((honestAfterSecond P x₁ x₂ m e z.1.1 z.1.2 z.2.1.1 z.2.1.2).run z.2.2)) := by
      simp [honest_tail_factor, honestPrefix, map_bind]
    have ht : Prod.map id logCache <$>
        simulateQ primitiveImpl ((standardSign P x₁ x₂ m).run s) =
        (do let z ← honestPrefix P x₁ x₂ m s
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((standardAfter P x₁ x₂ m z.1.1 z.1.2 z.2.1.1 z.2.1.2).run z.2.2)) := by
      simp [standardSign, hm, StateT.run_bind, privateSample, honestPrefix, map_bind]
    rw [ite_eq_right hm, hh, ht]
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Challenge) (honestPrefix P x₁ x₂ m s) _).trans ?_
    apply EvalDistEq.bind_right
    intro z
    exact averaged_after_projection P x₁ x₂ m z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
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

theorem standard_ordinary (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : Nonzero F₂)
    (m : Message) (s : State) :
    simulateQ primitiveImpl ((standardSign P x₁ x₂.val m).run s) =ᵈ
      simulateQ primitiveImpl ((ordinarySign P (x₁, x₂) m).run s) := by
  by_cases hm : inDomain m
  · have he : simulateQ primitiveImpl ((ordinarySign P (x₁, x₂) m).run s) = (do
        let k₁ ← $ᵗ (Nonzero F₁)
        let k₂ ← $ᵗ (Nonzero F₂)
        let z₁ ← simulateQ primitiveImpl ((answerFirst (innerInput P.encoding₁
          (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)).run s)
        let z₂ ← simulateQ primitiveImpl ((answerSecond (innerInput P.encoding₂
          (k₂.val • P.second.generator) (x₂.val • P.second.generator) m)).run z₁.2)
        simulateQ primitiveImpl ((standardAfter P x₁ x₂.val m k₁ k₂ z₁.1 z₂.1).run z₂.2)) := by
      simp [ordinarySign, Suite.sign, hm, Suite.sampleSecrets, Suite.signWithNonces,
        Suite.oracleTranscript, Suite.publicKey, Suite.response, standardAfter,
        StateT.run_bind, simulate_base_private, privateSample]
    rw [he]
    have ht : simulateQ primitiveImpl ((standardSign P x₁ x₂.val m).run s) = (do
        let k₂ ← $ᵗ (Nonzero F₂)
        let k₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
        let z₁ ← simulateQ primitiveImpl ((answerFirst (innerInput P.encoding₁
          (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)).run s)
        let z₂ ← simulateQ primitiveImpl ((answerSecond (innerInput P.encoding₂
          (k₂.val • P.second.generator) (x₂.val • P.second.generator) m)).run z₁.2)
        simulateQ primitiveImpl ((standardAfter P x₁ x₂.val m k₁ k₂ z₁.1 z₂.1).run z₂.2)) := by
      simp [standardSign, hm, StateT.run_bind, privateSample]
    rw [ht]
    refine (EvalDistEq.bind_right _ (fun _ => (Sampling.directNonzero_uniform
      RealEnvelope.n₁ (by decide)).bind_left _)).trans ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · simp [standardSign, ordinarySign, Suite.sign, hm]

end DualCurveSecurity.SecondReduction
