module

public import DualCurveSecurity.Source.Reduction.Second.Nonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

theorem tail_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r : A₂) (response : F₂) (s : State) :
    simulateQ primitiveImpl ((signTail P x y m e r response).run s) = (do
      let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      if (s.cache.lookup (Source.innerInput P.encoding₂ r y m.2)).isSome then
        simulateQ primitiveImpl ((fail m).run s)
      else
        let z₁ ← simulateQ primitiveImpl ((answerHash .second true
          (Source.innerInput P.encoding₁ (k.val • P.first.generator)
            (x.val • P.first.generator) m.2)).run s)
        let z₂ ← simulateQ primitiveImpl ((answerHash .second true
          (Source.innerInput P.encoding₂ r y m.2)).run z₁.2)
        simulateQ primitiveImpl ((program .second ⟨m, ⟨k.val + RealEnvelope.reduce₁ e * x.val, response, e⟩, z₁.1, z₂.1⟩).run z₂.2)) := by
  by_cases hold : (s.cache.lookup (Source.innerInput P.encoding₂ r y m.2)).isSome <;>
    simp [signTail, StateT.run_bind, privateSample, hold]

theorem nonzero_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) : simulateQ primitiveImpl ((nonzeroSign P x target m).run s) =
      (if ¬ Source.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let e ← $ᵗ Challenge
        let nonce ← $ᵗ (Nonzero F₂)
        simulateQ primitiveImpl ((signTail P x (target.val • P.second.generator) m e
          (nonce.val • P.second.generator) (nonce.val + RealEnvelope.reduce₂ e * target.val)).run s)) := by
  by_cases hm : ¬ Source.inDomain m <;> simp [nonzeroSign, hm, StateT.run_bind, privateSample, signDispatch]

end DualCurveSecurity.Source.Reduction.Second
