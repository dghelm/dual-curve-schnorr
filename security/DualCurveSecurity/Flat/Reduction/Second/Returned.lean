module

public import DualCurveSecurity.Flat.Reduction.Second.Source
public import DualCurveSecurity.Flat.Reduction.Recorded

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem signTail_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) (hm : Flat.inDomain m) (e : Challenge) (r : A₂) (hr : r ≠ 0) (response : F₂)
    (hrecon : response • P.second.generator - RealEnvelope.reduce₂ e • y = r)
    (s : State) (hs : ReturnedGood P (x.val • P.first.generator, y) s)
    (z : Envelope × State) (hz : z ∈ support ((signTail P x y m e r response).run s)) :
    ReturnedGood P (x.val • P.first.generator, y) z.2 := by
  unfold signTail at hz
  simp only [StateT.run_bind, privateSample, StateT.run_monadLift, bind_pure_comp,
    bind_map_left] at hz
  obtain ⟨k, _, hz⟩ := mem_support_bind_peel _ _ hz
  let sig : Signature F₁ F₂ := ⟨k.val + RealEnvelope.reduce₁ e * x.val, response, e⟩
  have hcomp : (P.reconstructed (x.val • P.first.generator, y) sig).1 =
      k.val • P.first.generator := by
    simp [sig, Suite.reconstructed, add_smul, mul_smul]
  have htarget : (P.reconstructed (x.val • P.first.generator, y) sig).2 = r := hrecon
  have hv : Flat.earlyValid P (x.val • P.first.generator, y) m sig :=
    ⟨P.first.smul_ne_zero x.property, hy, hm, hcomp ▸ P.first.smul_ne_zero k.property, htarget ▸ hr⟩
  exact program_returnedGood P _ m sig _ hv (by rw [hcomp,htarget]) s hs z hz

theorem sign_returnedGood (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) : StateT.PreservesInv (sign P x y m) (ReturnedGood P (x.val • P.first.generator, y)) := by
  intro s hs z hz
  have he : (sign P x y m).run s =
      (if ¬ Flat.inDomain m then (returnReply m none).run s else do
        let e ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        let response ← (liftM ($ᵗ F₂) : OracleComp FocusSpec F₂)
        let r := response • P.second.generator - RealEnvelope.reduce₂ e • y
        if r = 0 then (fail m).run s else (signTail P x y m e r response).run s) := by
    by_cases hm : Flat.inDomain m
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
  (base_returnedGood P _ true).add (fun m => sign_returnedGood P x y hy m)

end DualCurveSecurity.Flat.Reduction.Second
