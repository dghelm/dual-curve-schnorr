module

public import DualCurveSecurity.Flat.Reduction.First.Nonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

def nonceSignature (x : Nonzero F₂) (target : Nonzero F₁)
    (k : Nonzero F₂) (nonce : Nonzero F₁) (e : Challenge) : Signature F₁ F₂ := ⟨nonce.val + RealEnvelope.reduce₁ e * target.val, k.val + RealEnvelope.reduce₂ e * x.val, e⟩


def honestAfter (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁) (m : Message)
    (e : Challenge) (k : Nonzero F₂) (nonce : Nonzero F₁) : Run Envelope := do
  let input := Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m
  let before ← get
  match before.cache.lookup input with
  | none => program input e m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce e)))
  | some _ =>
    let cached ← answerHash false input
    returnReply m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce cached)))

def honestTail (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁) (m : Message)
    (e : Challenge) (nonce : Nonzero F₁) : Run Envelope := do
  let k ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  honestAfter P x target m e k nonce

noncomputable def honestSign (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) : Run Envelope := do
  if ¬ Flat.inDomain m then returnReply m none
  else
    let e ← privateSample ($ᵗ Challenge)
    let nonce ← privateSample ($ᵗ (Nonzero F₁))
    honestTail P x target m e nonce

theorem honest_tail_factor (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) (e : Challenge) (nonce : Nonzero F₁) (s : State) :
    simulateQ primitiveImpl ((honestTail P x target m e nonce).run s) = (do
      let k ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
      simulateQ primitiveImpl ((honestAfter P x target m e k nonce).run s)) := by
  simp [honestTail,StateT.run_bind,privateSample]

theorem honest_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) (s : State) : simulateQ primitiveImpl ((honestSign P x target m).run s) =
      (if ¬ Flat.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let e ← $ᵗ Challenge
        let nonce ← $ᵗ (Nonzero F₁)
        simulateQ primitiveImpl ((honestTail P x target m e nonce).run s)) := by
  by_cases hm : ¬ Flat.inDomain m <;> simp [honestSign, hm, StateT.run_bind, privateSample]

end DualCurveSecurity.Flat.Reduction.First
