module

public import DualCurveSecurity.Source.Reduction.First.Source
public import DualCurveSecurity.Source.Reduction.Recorded

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem signTail_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (hy : y ≠ 0)
    (m : Message) (hm : Source.inDomain m) (e : Challenge) (r : A₁) (hr : r ≠ 0) (response : F₁)
    (hrecon : response • P.first.generator - RealEnvelope.reduce₁ e • y = r)
    (s : State) (hs : ReturnedGood P (y, x.val • P.second.generator) s)
    (z : Envelope × State) (hz : z ∈ support ((signTail P x y m e r response).run s)) :
    ReturnedGood P (y, x.val • P.second.generator) z.2 := by
  unfold signTail at hz
  simp only [StateT.run_bind, privateSample, StateT.run_monadLift, bind_pure_comp,
    bind_map_left, StateT.run_get, pure_bind] at hz
  obtain ⟨k, _, hz⟩ := mem_support_bind_peel _ _ hz
  split at hz
  · exact fail_returnedGood P _ m s hs z hz
  · obtain ⟨z₁, hz₁, hz⟩ := mem_support_bind_peel _ _ hz
    change z ∈ support (do
      let p ← (answerHash .first true (Source.innerInput P.encoding₁ r y m.2)).run z₁.2
      (program .first ⟨m, ⟨response, k.val + RealEnvelope.reduce₂ e * x.val, e⟩, p.1, z₁.1⟩).run p.2) at hz
    obtain ⟨z₂, hz₂, hz⟩ := mem_support_bind_peel _ _ hz
    have hg₁ := hash_returnedGood P _ .first true _ s hs z₁ hz₁
    have hg₂ := hash_returnedGood P _ .first true _ z₁.2 hg₁ z₂ hz₂
    let sig : Signature F₁ F₂ := ⟨response, k.val + RealEnvelope.reduce₂ e * x.val, e⟩
    have hcomp : (P.reconstructed (y, x.val • P.second.generator) sig).2 =
        k.val • P.second.generator := by
      simp [sig, Suite.reconstructed, add_smul, mul_smul]
    have htarget : (P.reconstructed (y, x.val • P.second.generator) sig).1 = r := hrecon
    have hv : Source.earlyValid P (y, x.val • P.second.generator) m sig :=
      ⟨hy, P.second.smul_ne_zero x.property, hm, htarget ▸ hr, hcomp ▸ P.second.smul_ne_zero k.property⟩
    have h₁ := answerHash_step .first true _ s z₁ hz₁
    have h₂ := answerHash_step .first true _ z₁.2 z₂ hz₂
    have hcompLookup := h₂.extends.lookup _ _ h₁.lookup
    have htargetLookup := h₂.lookup
    exact program_returnedGood P _ .first ⟨m, sig, z₂.1, z₁.1⟩ z₂.2 hg₂ hv
      (by simpa only [htarget] using htargetLookup) (by simpa only [hcomp] using hcompLookup)
      z hz

theorem sign_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (hy : y ≠ 0)
    (m : Message) : StateT.PreservesInv (sign P x y m) (ReturnedGood P (y, x.val • P.second.generator)) := by
  intro s hs z hz
  have he : (sign P x y m).run s =
      (if ¬ Source.inDomain m then (returnReply m none).run s else do
        let e ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        let response ← (liftM ($ᵗ F₁) : OracleComp FocusSpec F₁)
        let r := response • P.first.generator - RealEnvelope.reduce₁ e • y
        if r = 0 then (fail m).run s else (signTail P x y m e r response).run s) := by
    by_cases hm : Source.inDomain m
    · simp only [sign, hm, not_true_eq_false, hy, ↓reduceIte, StateT.run_bind,
        privateSample, StateT.run_monadLift, bind_pure_comp, bind_map_left]
      apply bind_congr
      intro e
      apply bind_congr
      intro response
      by_cases hr : response • P.first.generator - RealEnvelope.reduce₁ e • y = 0 <;> simp [hr]
    · simp [sign, hm]
  rw [he] at hz
  split at hz
  · exact returnReply_returnedGood P _ m none s hs z hz
  · rename_i hm
    obtain ⟨e, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨response, _, hz⟩ := mem_support_bind_peel _ _ hz
    dsimp only at hz
    split at hz
    · exact fail_returnedGood P _ m s hs z hz
    · rename_i hr
      exact signTail_returnedGood P x y hy m (Classical.not_not.mp hm) e _ hr response rfl s hs z hz

theorem handler_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (hy : y ≠ 0) :
    QueryImpl.PreservesInv (handler P x y) (ReturnedGood P (y, x.val • P.second.generator)) :=
  (base_returnedGood P _ .first true).add (fun m => sign_returnedGood P x y hy m)

end DualCurveSecurity.Source.Reduction.First
