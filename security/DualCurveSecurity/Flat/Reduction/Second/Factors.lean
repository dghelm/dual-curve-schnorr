module

public import DualCurveSecurity.Flat.Reduction.Second.Nonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

theorem tail_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r : A₂) (response : F₂) (s : State) :
    simulateQ primitiveImpl ((signTail P x y m e r response).run s) = (do
      let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      simulateQ primitiveImpl ((program (Flat.flatInput P (k.val • P.first.generator) r (x.val • P.first.generator) y m) e m
        (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨k.val + RealEnvelope.reduce₁ e*x.val,response,e⟩ : Signature F₁ F₂)))).run s)) := by
  simp [signTail,StateT.run_bind,privateSample]

theorem nonzero_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) : simulateQ primitiveImpl ((nonzeroSign P x target m).run s) =
      (if ¬ Flat.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let e ← $ᵗ Challenge
        let nonce ← $ᵗ (Nonzero F₂)
        simulateQ primitiveImpl ((signTail P x (target.val • P.second.generator) m e
          (nonce.val • P.second.generator) (nonce.val + RealEnvelope.reduce₂ e * target.val)).run s)) := by
  by_cases hm : ¬ Flat.inDomain m <;> simp [nonzeroSign, hm, StateT.run_bind, privateSample, signDispatch]

end DualCurveSecurity.Flat.Reduction.Second
