module

public import DualCurveSecurity.Source.Reduction.First.Nonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

theorem tail_factor (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r : A₁) (response : F₁) (s : State) :
    simulateQ primitiveImpl ((signTail P x y m e r response).run s) = (do
      let k ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
      if (s.cache.lookup (Source.innerInput P.encoding₁ r y m.2)).isSome then
        simulateQ primitiveImpl ((fail m).run s)
      else
        let z₁ ← simulateQ primitiveImpl ((answerHash .first true
          (Source.innerInput P.encoding₂ (k.val • P.second.generator)
            (x.val • P.second.generator) m.2)).run s)
        let z₂ ← simulateQ primitiveImpl ((answerHash .first true
          (Source.innerInput P.encoding₁ r y m.2)).run z₁.2)
        simulateQ primitiveImpl ((program .first ⟨m, ⟨response, k.val + RealEnvelope.reduce₂ e * x.val, e⟩, z₂.1, z₁.1⟩).run z₂.2)) := by
  by_cases hold : (s.cache.lookup (Source.innerInput P.encoding₁ r y m.2)).isSome <;>
    simp [signTail, StateT.run_bind, privateSample, hold]

theorem nonzero_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) (s : State) : simulateQ primitiveImpl ((nonzeroSign P x target m).run s) =
      (if ¬ Source.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let e ← $ᵗ Challenge
        let nonce ← $ᵗ (Nonzero F₁)
        simulateQ primitiveImpl ((signTail P x (target.val • P.first.generator) m e
          (nonce.val • P.first.generator) (nonce.val + RealEnvelope.reduce₁ e * target.val)).run s)) := by
  by_cases hm : ¬ Source.inDomain m <;> simp [nonzeroSign, hm, StateT.run_bind, privateSample, signDispatch]

end DualCurveSecurity.Source.Reduction.First
