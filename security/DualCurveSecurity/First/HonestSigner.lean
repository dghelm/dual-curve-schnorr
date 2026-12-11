module

public import DualCurveSecurity.First.Hazards

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁]

/-- The honest proof hybrid uses the cached challenge on a hit and recomputes
both responses. Every valid signing request is recorded, including cache hits.
Its unused fresh challenge on a hit is a proof-only independent draw. -/
def honestAfterFirst (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (k₁ : Nonzero F₁) (h₂ h₁ : Challenge) : Run Envelope := do
  let input := P.combineForFirst
    (x₂.val • P.second.generator) (x₁ • P.first.generator) h₂ h₁
  let before ← get
  match before.combine.lookup input with
  | none =>
    let ok ← program input e m
    if ok then return some (Suite.envelopeForFirst (k₂.val + RealEnvelope.reduce₂ e * x₂.val) (k₁.val + RealEnvelope.reduce₁ e * x₁) (e))
    else return none
  | some _ =>
    let cached ← answerCombine false input
    modify fun s => { s with signed := m :: s.signed }
    return some (Suite.envelopeForFirst (k₂.val + RealEnvelope.reduce₂ cached * x₂.val) (k₁.val + RealEnvelope.reduce₁ cached * x₁) (cached))

def honestTail (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) : Run Envelope := do
  let k₂ ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let h₂ ← answerSecond (innerInput P.encoding₂ (k₂.val • P.second.generator)
    (x₂.val • P.second.generator) m)
  let h₁ ← answerFirst (innerInput P.encoding₁ (k₁.val • P.first.generator)
    (x₁ • P.first.generator) m)
  honestAfterFirst P x₂ x₁ m e k₂ k₁ h₂ h₁

noncomputable def honestSign (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message) :
    Run Envelope := do
  if ¬ inDomain m then return none
  let e ← privateSample ($ᵗ Challenge)
  let k₁ ← privateSample ($ᵗ (Nonzero F₁))
  honestTail P x₂ x₁ m e k₁

theorem honest_tail_factor (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s : State) :
    simulateQ primitiveImpl ((honestTail P x₂ x₁ m e k₁).run s) = (do
      let k₂ ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
      let z₁ ← simulateQ primitiveImpl ((answerSecond
        (innerInput P.encoding₂ (k₂.val • P.second.generator) (x₂.val • P.second.generator) m)).run s)
      let z₂ ← simulateQ primitiveImpl ((answerFirst (innerInput P.encoding₁
        (k₁.val • P.first.generator) (x₁ • P.first.generator) m)).run z₁.2)
      simulateQ primitiveImpl ((honestAfterFirst P x₂ x₁ m e k₂ k₁ z₁.1 z₂.1).run z₂.2)) := by
  simp [honestTail, StateT.run_bind, privateSample]

theorem honest_sign_factor (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message) (s : State) :
    simulateQ primitiveImpl ((honestSign P x₂ x₁ m).run s) =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← $ᵗ Challenge
        let k₁ ← $ᵗ (Nonzero F₁)
        simulateQ primitiveImpl ((honestTail P x₂ x₁ m e k₁).run s)) := by
  by_cases hm : ¬ inDomain m <;> simp [honestSign, hm, StateT.run_bind, privateSample]

/-- Local domination on complete returned states, with no pre-state invariant
or success conditioning. Failed normalized steps contribute no off-fault mass. -/
theorem afterFirst_domination (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (k₁ : Nonzero F₁) (old : Bool) (h₂ h₁ : Challenge)
    (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((afterFirst P x₂ (x₁ • P.first.generator) m e k₂
      (k₁.val + RealEnvelope.reduce₁ e * x₁) old h₂ h₁).run s)}[Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((honestAfterFirst P x₂ x₁ m e k₂ k₁ h₂ h₁).run s)}[Q z] := by
  by_cases ho : old = true
  · simp [afterFirst, ho]
  · simp only [afterFirst, ho]
    let input := P.combineForFirst
      (x₂.val • P.second.generator) (x₁ • P.first.generator) h₂ h₁
    cases hc : s.combine.lookup input with
    | none =>
      have he : (honestAfterFirst P x₂ x₁ m e k₂ k₁ h₂ h₁).run s =
          (do
            let ok ← program input e m
            if ok then pure (some (Suite.envelopeForFirst (k₂.val + RealEnvelope.reduce₂ e * x₂.val) (k₁.val + RealEnvelope.reduce₁ e * x₁) (e)))
            else pure none).run s := by
        simp [honestAfterFirst, StateT.run_bind, hc, input]
      rw [he]
      exact prEvent_and_le_left _ _ _
    | some pair =>
      have hc' : (s.combine.lookup input).isSome = true := by simp [hc]
      simp [program, StateT.run_bind, hc', input]

theorem tail_domination (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₂ (x₁ • P.first.generator) m e
      (k₁.val • P.first.generator) (k₁.val + RealEnvelope.reduce₁ e * x₁)).run s)}[
        Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((honestTail P x₂ x₁ m e k₁).run s)}[Q z] := by
  rw [tail_factor, honest_tail_factor]
  apply prEvent_bind_mono_of_forall_le
  intro k₂
  apply prEvent_bind_mono_of_forall_le
  intro z₁
  apply prEvent_bind_mono_of_forall_le
  intro z₂
  exact afterFirst_domination P x₂ x₁ m e k₂ k₁ _ _ _ z₂.2 Q

theorem sign_domination (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message)
    (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x₂ x₁ m).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((honestSign P x₂ x₁ m).run s)}[Q z] := by
  rw [nonzero_sign_factor, honest_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp only [ite_eq_left hm]
    exact prEvent_and_le_left _ _ _
  · simp only [ite_eq_right hm]
    apply prEvent_bind_mono_of_forall_le
    intro e
    apply prEvent_bind_mono_of_forall_le
    intro k₁
    exact tail_domination P x₂ x₁ m e k₁ s Q

end DualCurveSecurity.FirstReduction
