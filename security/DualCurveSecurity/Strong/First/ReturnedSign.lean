module

public import DualCurveSecurity.Strong.First.ReturnedProgram
public import DualCurveSecurity.First.Nonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem signTail_returnedGood (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (hy : y ≠ 0)
    (m : Message) (hm : inDomain m) (e : Challenge) (r₁ : A₁) (hr : r₁ ≠ 0) (s₁ : F₁)
    (hrecon : s₁ • P.first.generator - RealEnvelope.reduce₁ e • y = r₁)
    (s : State) (log : QueryLog SignSpec)
    (hs : ReturnedGood P (y, x₂.val • P.second.generator) s log)
    (z : Envelope × State) (hz : z ∈ support ((signTail P x₂ y m e r₁ s₁).run s)) :
    ReturnedGood P (y, x₂.val • P.second.generator) z.2 (log ++ [⟨m, z.1⟩]) := by
  have he : (signTail P x₂ y m e r₁ s₁).run s = (do
      let k₂ ← (liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide)) :
        OracleComp FocusSpec (Nonzero F₂))
      let z₁ ← (answerSecond (innerInput P.encoding₂ (k₂.val • P.second.generator)
        (x₂.val • P.second.generator) m)).run s
      let z₂ ← (answerFirst (innerInput P.encoding₁ r₁ y m)).run z₁.2
      (afterFirst P x₂ y m e k₂ s₁ (s.first.lookup (innerInput P.encoding₁ r₁ y m)).isSome
        z₁.1 z₂.1).run z₂.2) := by
    simp [signTail, StateT.run_bind, privateSample]
  rw [he] at hz
  obtain ⟨k₂, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₁, hz₁, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₂, hz₂, hz⟩ := mem_support_bind_peel _ _ hz
  have hg₁ := base_returnedGood P _ true (.inr (.inr (.inl _))) s log hs z₁ hz₁
  have hg₂ := base_returnedGood P _ true (.inr (.inl _)) z₁.2 log hg₁ z₂ hz₂
  unfold afterFirst at hz
  split at hz
  · simp at hz
    subst z
    exact hg₂.frame ⟨Extends.refl _, Extends.refl _, Extends.refl _⟩
      (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)
  · rw [StateT.run_bind] at hz
    obtain ⟨z₃, hz₃, hz⟩ := mem_support_bind_peel _ _ hz
    let sig : Signature F₁ F₂ := ⟨s₁, k₂.val + RealEnvelope.reduce₂ e * x₂.val, e⟩
    have h₁ : (P.reconstructed (y, x₂.val • P.second.generator) sig).2 =
        k₂.val • P.second.generator := by
      simp [sig, Suite.reconstructed, add_smul, mul_smul]
    have h₂ : (P.reconstructed (y, x₂.val • P.second.generator) sig).1 = r₁ := hrecon
    have hv : P.earlyValid (y, x₂.val • P.second.generator) m sig :=
      ⟨hy, P.second.smul_ne_zero x₂.property, hm, h₂ ▸ hr,
        h₁ ▸ P.second.smul_ne_zero k₂.property⟩
    have hf := (first_cache_result _ z₁.2 z₂ hz₂).1.second _ _
      (second_cache_result _ s z₁ hz₁).2
    have ht := (first_cache_result _ z₁.2 z₂ hz₂).2
    have hg := program_returnedGood P (y, x₂.val • P.second.generator) m sig z₂.1 z₁.1
      z₂.2 log hg₂ hv (by simpa only [h₂] using ht) (by simpa only [h₁] using hf) z₃ hz₃
    cases hk : z₃.1 <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        mem_support_pure_iff] at hz <;> subst z <;> simpa [hk, Suite.envelopeForFirst] using hg

theorem sign_returnedGood (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (hy : y ≠ 0)
    (m : Message) (s : State) (log : QueryLog SignSpec)
    (hs : ReturnedGood P (y, x₂.val • P.second.generator) s log)
    (z : Envelope × State) (hz : z ∈ support ((sign P x₂ y m).run s)) :
    ReturnedGood P (y, x₂.val • P.second.generator) z.2 (log ++ [⟨m, z.1⟩]) := by
  have he : (sign P x₂ y m).run s =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        let response ← (liftM ($ᵗ F₁) : OracleComp FocusSpec F₁)
        let r := response • P.first.generator - RealEnvelope.reduce₁ e • y
        if r = 0 then pure (none, { s with badSim := true })
        else (signTail P x₂ y m e r response).run s) := by
    by_cases hm : inDomain m
    · simp only [sign, hm, ↓reduceIte, not_true_eq_false,
        StateT.run_bind, privateSample, StateT.run_monadLift, bind_pure_comp, bind_map_left]
      apply bind_congr
      intro e
      apply bind_congr
      intro response
      by_cases hr : response • P.first.generator - RealEnvelope.reduce₁ e • y = 0 <;>
        simp [hr, signTail, afterFirst, StateT.run_bind, privateSample,
          Suite.envelopeForFirst, Suite.combineForFirst]
    · simp [sign, hm]
  rw [he] at hz
  split at hz
  · simp at hz
    subst z
    exact hs.frame (CacheExtends.refl _) (fun _ _ h => h)
      (fun _ h => List.mem_append_left _ h)
  · rename_i hm
    obtain ⟨e, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨response, _, hz⟩ := mem_support_bind_peel _ _ hz
    dsimp only at hz
    split at hz
    · rw [mem_support_pure_iff] at hz
      subst z
      exact hs.frame ⟨Extends.refl _, Extends.refl _, Extends.refl _⟩
        (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)
    · rename_i hr
      exact signTail_returnedGood P x₂ y hy m (Classical.not_not.mp hm) e _ hr response
        rfl s log hs z hz

end DualCurveSecurity.Strong.First
