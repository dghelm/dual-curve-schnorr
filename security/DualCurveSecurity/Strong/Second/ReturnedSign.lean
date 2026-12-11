module

public import DualCurveSecurity.Strong.Second.ReturnedProgram
public import DualCurveSecurity.SecondNonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
open DualCurveSecurity.SecondReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem signTail_returnedGood (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) (hm : inDomain m) (e : Challenge) (r₂ : A₂) (hr : r₂ ≠ 0) (s₂ : F₂)
    (hrecon : s₂ • P.second.generator - RealEnvelope.reduce₂ e • y = r₂)
    (s : State) (log : QueryLog SignSpec)
    (hs : ReturnedGood P (x₁.val • P.first.generator, y) s log)
    (z : Envelope × State) (hz : z ∈ support ((signTail P x₁ y m e r₂ s₂).run s)) :
    ReturnedGood P (x₁.val • P.first.generator, y) z.2 (log ++ [⟨m, z.1⟩]) := by
  have he : (signTail P x₁ y m e r₂ s₂).run s = (do
      let k₁ ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) :
        OracleComp FocusSpec (Nonzero F₁))
      let z₁ ← (answerFirst (innerInput P.encoding₁ (k₁.val • P.first.generator)
        (x₁.val • P.first.generator) m)).run s
      let z₂ ← (answerSecond (innerInput P.encoding₂ r₂ y m)).run z₁.2
      (afterSecond P x₁ y m e k₁ s₂ (s.second.lookup (innerInput P.encoding₂ r₂ y m)).isSome
        z₁.1 z₂.1).run z₂.2) := by
    simp [signTail, StateT.run_bind, privateSample]
  rw [he] at hz
  obtain ⟨k₁, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₁, hz₁, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₂, hz₂, hz⟩ := mem_support_bind_peel _ _ hz
  have hg₁ := base_returnedGood P _ true (.inr (.inl _)) s log hs z₁ hz₁
  have hg₂ := base_returnedGood P _ true (.inr (.inr (.inl _))) z₁.2 log hg₁ z₂ hz₂
  unfold afterSecond at hz
  split at hz
  · simp at hz
    subst z
    exact hg₂.frame ⟨Extends.refl _, Extends.refl _, Extends.refl _⟩
      (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)
  · rw [StateT.run_bind] at hz
    obtain ⟨z₃, hz₃, hz⟩ := mem_support_bind_peel _ _ hz
    let sig : Signature F₁ F₂ := ⟨k₁.val + RealEnvelope.reduce₁ e * x₁.val, s₂, e⟩
    have h₁ : (P.reconstructed (x₁.val • P.first.generator, y) sig).1 =
        k₁.val • P.first.generator := by
      simp [sig, Suite.reconstructed, add_smul, mul_smul]
    have h₂ : (P.reconstructed (x₁.val • P.first.generator, y) sig).2 = r₂ := hrecon
    have hv : P.earlyValid (x₁.val • P.first.generator, y) m sig :=
      ⟨P.first.smul_ne_zero x₁.property, hy, hm, h₁ ▸ P.first.smul_ne_zero k₁.property,
        h₂ ▸ hr⟩
    have hf := (second_cache_result _ z₁.2 z₂ hz₂).1.first _ _
      (first_cache_result _ s z₁ hz₁).2
    have ht := (second_cache_result _ z₁.2 z₂ hz₂).2
    have hg := program_returnedGood P (x₁.val • P.first.generator, y) m sig z₁.1 z₂.1
      z₂.2 log hg₂ hv (by simpa only [h₁] using hf) (by simpa only [h₂] using ht) z₃ hz₃
    cases hk : z₃.1 <;>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        mem_support_pure_iff] at hz <;> subst z <;> simpa [hk] using hg

theorem sign_returnedGood (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) (s : State) (log : QueryLog SignSpec)
    (hs : ReturnedGood P (x₁.val • P.first.generator, y) s log)
    (z : Envelope × State) (hz : z ∈ support ((sign P x₁ y m).run s)) :
    ReturnedGood P (x₁.val • P.first.generator, y) z.2 (log ++ [⟨m, z.1⟩]) := by
  have he : (sign P x₁ y m).run s =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        let response ← (liftM ($ᵗ F₂) : OracleComp FocusSpec F₂)
        let r := response • P.second.generator - RealEnvelope.reduce₂ e • y
        if r = 0 then pure (none, { s with badSim := true })
        else (signTail P x₁ y m e r response).run s) := by
    by_cases hm : inDomain m
    · simp only [sign, hm, ↓reduceIte, not_true_eq_false,
        StateT.run_bind, privateSample, StateT.run_monadLift, bind_pure_comp, bind_map_left]
      apply bind_congr
      intro e
      apply bind_congr
      intro response
      by_cases hr : response • P.second.generator - RealEnvelope.reduce₂ e • y = 0 <;>
        simp [hr, signTail, afterSecond, StateT.run_bind, privateSample]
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
      exact signTail_returnedGood P x₁ y hy m (Classical.not_not.mp hm) e _ hr response
        rfl s log hs z hz

end DualCurveSecurity.Strong.Second
