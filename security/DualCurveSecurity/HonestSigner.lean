module

public import DualCurveSecurity.NonzeroResources

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- The honest proof hybrid uses the cached challenge on a hit and recomputes
both responses. Every valid signing request is recorded, including cache hits.
Its unused fresh challenge on a hit is a proof-only independent draw. -/
def honestAfterSecond (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (k₂ : Nonzero F₂) (h₁ h₂ : Challenge) : Run Envelope := do
  let input := combineInput P.encoding₁ P.encoding₂
    (x₁.val • P.first.generator) (x₂ • P.second.generator) h₁ h₂
  let before ← get
  match before.combine.lookup input with
  | none =>
    let ok ← program input e m
    if ok then return some (Suite.envelope
      ⟨k₁.val + RealEnvelope.reduce₁ e * x₁.val, k₂.val + RealEnvelope.reduce₂ e * x₂, e⟩)
    else return none
  | some _ =>
    let cached ← answerCombine false input
    modify fun s => { s with signed := m :: s.signed }
    return some (Suite.envelope
      ⟨k₁.val + RealEnvelope.reduce₁ cached * x₁.val, k₂.val + RealEnvelope.reduce₂ cached * x₂, cached⟩)

def honestTail (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) : Run Envelope := do
  let k₁ ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  let h₁ ← answerFirst (innerInput P.encoding₁ (k₁.val • P.first.generator)
    (x₁.val • P.first.generator) m)
  let h₂ ← answerSecond (innerInput P.encoding₂ (k₂.val • P.second.generator)
    (x₂ • P.second.generator) m)
  honestAfterSecond P x₁ x₂ m e k₁ k₂ h₁ h₂

noncomputable def honestSign (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) :
    Run Envelope := do
  if ¬ inDomain m then return none
  let e ← privateSample ($ᵗ Challenge)
  let k₂ ← privateSample ($ᵗ (Nonzero F₂))
  honestTail P x₁ x₂ m e k₂

theorem honest_tail_factor (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (s : State) :
    simulateQ primitiveImpl ((honestTail P x₁ x₂ m e k₂).run s) = (do
      let k₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      let z₁ ← simulateQ primitiveImpl ((answerFirst
        (innerInput P.encoding₁ (k₁.val • P.first.generator) (x₁.val • P.first.generator) m)).run s)
      let z₂ ← simulateQ primitiveImpl ((answerSecond (innerInput P.encoding₂
        (k₂.val • P.second.generator) (x₂ • P.second.generator) m)).run z₁.2)
      simulateQ primitiveImpl ((honestAfterSecond P x₁ x₂ m e k₁ k₂ z₁.1 z₂.1).run z₂.2)) := by
  simp [honestTail, StateT.run_bind, privateSample]

theorem honest_sign_factor (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) (s : State) :
    simulateQ primitiveImpl ((honestSign P x₁ x₂ m).run s) =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← $ᵗ Challenge
        let k₂ ← $ᵗ (Nonzero F₂)
        simulateQ primitiveImpl ((honestTail P x₁ x₂ m e k₂).run s)) := by
  by_cases hm : ¬ inDomain m <;> simp [honestSign, hm, StateT.run_bind, privateSample]

/-- Local domination on complete returned states, with no pre-state invariant
or success conditioning. Failed normalized steps contribute no off-fault mass. -/
theorem afterSecond_domination (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (k₂ : Nonzero F₂) (old : Bool) (h₁ h₂ : Challenge)
    (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((afterSecond P x₁ (x₂ • P.second.generator) m e k₁
      (k₂.val + RealEnvelope.reduce₂ e * x₂) old h₁ h₂).run s)}[Q z ∧ ¬ z.2.badSim] ≤
    Pr{let z ← simulateQ primitiveImpl ((honestAfterSecond P x₁ x₂ m e k₁ k₂ h₁ h₂).run s)}[Q z] := by
  by_cases ho : old = true
  · simp [afterSecond, ho]
  · simp only [afterSecond, ho]
    let input := combineInput P.encoding₁ P.encoding₂
      (x₁.val • P.first.generator) (x₂ • P.second.generator) h₁ h₂
    cases hc : s.combine.lookup input with
    | none =>
      have he : (honestAfterSecond P x₁ x₂ m e k₁ k₂ h₁ h₂).run s =
          (do
            let ok ← program input e m
            if ok then pure (some (Suite.envelope
              ⟨k₁.val + RealEnvelope.reduce₁ e * x₁.val, k₂.val + RealEnvelope.reduce₂ e * x₂, e⟩))
            else pure none).run s := by
        simp [honestAfterSecond, StateT.run_bind, hc, input]
      rw [he]
      exact prEvent_and_le_left _ _ _
    | some pair =>
      have hc' : (s.combine.lookup input).isSome = true := by simp [hc]
      simp [program, StateT.run_bind, hc', input]

theorem tail_domination (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x₁ (x₂ • P.second.generator) m e
      (k₂.val • P.second.generator) (k₂.val + RealEnvelope.reduce₂ e * x₂)).run s)}[
        Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((honestTail P x₁ x₂ m e k₂).run s)}[Q z] := by
  rw [tail_factor, honest_tail_factor]
  apply prEvent_bind_mono_of_forall_le
  intro k₁
  apply prEvent_bind_mono_of_forall_le
  intro z₁
  apply prEvent_bind_mono_of_forall_le
  intro z₂
  exact afterSecond_domination P x₁ x₂ m e k₁ k₂ _ _ _ z₂.2 Q

theorem sign_domination (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message)
    (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((honestSign P x₁ x₂ m).run s)}[Q z] := by
  rw [nonzero_sign_factor, honest_sign_factor]
  by_cases hm : ¬ inDomain m
  · simp only [ite_eq_left hm]
    exact prEvent_and_le_left _ _ _
  · simp only [ite_eq_right hm]
    apply prEvent_bind_mono_of_forall_le
    intro e
    apply prEvent_bind_mono_of_forall_le
    intro k₂
    exact tail_domination P x₁ x₂ m e k₂ s Q

end DualCurveSecurity.SecondReduction
