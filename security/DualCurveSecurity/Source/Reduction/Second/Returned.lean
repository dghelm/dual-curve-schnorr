module

public import DualCurveSecurity.Source.Reduction.Second.Source
public import DualCurveSecurity.Source.Reduction.Recorded

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem signTail_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) (hm : Source.inDomain m) (e : Challenge) (r : A₂) (hr : r ≠ 0) (response : F₂)
    (hrecon : response • P.second.generator - RealEnvelope.reduce₂ e • y = r)
    (s : State) (hs : ReturnedGood P (x.val • P.first.generator, y) s)
    (z : Envelope × State) (hz : z ∈ support ((signTail P x y m e r response).run s)) :
    ReturnedGood P (x.val • P.first.generator, y) z.2 := by
  unfold signTail at hz
  simp only [StateT.run_bind, privateSample, StateT.run_monadLift, bind_pure_comp,
    bind_map_left, StateT.run_get, pure_bind] at hz
  obtain ⟨k, _, hz⟩ := mem_support_bind_peel _ _ hz
  split at hz
  · exact fail_returnedGood P _ m s hs z hz
  · obtain ⟨z₁, hz₁, hz⟩ := mem_support_bind_peel _ _ hz
    change z ∈ support (do
      let p ← (answerHash .second true (Source.innerInput P.encoding₂ r y m.2)).run z₁.2
      (program .second ⟨m, ⟨k.val + RealEnvelope.reduce₁ e * x.val, response, e⟩, z₁.1, p.1⟩).run p.2) at hz
    obtain ⟨z₂, hz₂, hz⟩ := mem_support_bind_peel _ _ hz
    have hg₁ := hash_returnedGood P _ .second true _ s hs z₁ hz₁
    have hg₂ := hash_returnedGood P _ .second true _ z₁.2 hg₁ z₂ hz₂
    let sig : Signature F₁ F₂ := ⟨k.val + RealEnvelope.reduce₁ e * x.val, response, e⟩
    have hcomp : (P.reconstructed (x.val • P.first.generator, y) sig).1 =
        k.val • P.first.generator := by
      simp [sig, Suite.reconstructed, add_smul, mul_smul]
    have htarget : (P.reconstructed (x.val • P.first.generator, y) sig).2 = r := hrecon
    have hv : Source.earlyValid P (x.val • P.first.generator, y) m sig :=
      ⟨P.first.smul_ne_zero x.property, hy, hm, hcomp ▸ P.first.smul_ne_zero k.property, htarget ▸ hr⟩
    have h₁ := answerHash_step .second true _ s z₁ hz₁
    have h₂ := answerHash_step .second true _ z₁.2 z₂ hz₂
    have hcompLookup := h₂.extends.lookup _ _ h₁.lookup
    have htargetLookup := h₂.lookup
    exact program_returnedGood P _ .second ⟨m, sig, z₁.1, z₂.1⟩ z₂.2 hg₂ hv
      (by simpa only [hcomp] using hcompLookup) (by simpa only [htarget] using htargetLookup)
      z hz

theorem sign_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) : StateT.PreservesInv (sign P x y m) (ReturnedGood P (x.val • P.first.generator, y)) := by
  intro s hs z hz
  have he : (sign P x y m).run s =
      (if ¬ Source.inDomain m then (returnReply m none).run s else do
        let e ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        let response ← (liftM ($ᵗ F₂) : OracleComp FocusSpec F₂)
        let r := response • P.second.generator - RealEnvelope.reduce₂ e • y
        if r = 0 then (fail m).run s else (signTail P x y m e r response).run s) := by
    by_cases hm : Source.inDomain m
    · simp only [sign, hm, not_true_eq_false, hy, ↓reduceIte, StateT.run_bind,
        privateSample, StateT.run_monadLift, bind_pure_comp, bind_map_left]
      apply bind_congr
      intro e
      apply bind_congr
      intro response
      by_cases hr : response • P.second.generator - RealEnvelope.reduce₂ e • y = 0 <;> simp [hr]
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

theorem handler_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (hy : y ≠ 0) :
    QueryImpl.PreservesInv (handler P x y) (ReturnedGood P (x.val • P.first.generator, y)) :=
  (base_returnedGood P _ .second true).add (fun m => sign_returnedGood P x y hy m)

end DualCurveSecurity.Source.Reduction.Second
