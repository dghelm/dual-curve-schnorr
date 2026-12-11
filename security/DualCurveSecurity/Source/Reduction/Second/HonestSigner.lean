module

public import DualCurveSecurity.Source.Reduction.Second.Nonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

def nonceSignature (x : Nonzero F₁) (target : Nonzero F₂)
    (k : Nonzero F₁) (nonce : Nonzero F₂) (e : Challenge) : Signature F₁ F₂ := ⟨k.val + RealEnvelope.reduce₁ e * x.val, nonce.val + RealEnvelope.reduce₂ e * target.val, e⟩

/-- Proof-only honest signer: on a cache hit the raw challenge is reused and
both responses are recomputed. The pre-drawn unused challenge is private. -/
def honestAfter (_P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) (m : Message)
    (e : Challenge) (k : Nonzero F₁) (nonce : Nonzero F₂) (h₁ h₂ : Challenge) : Run Envelope := do
  let input := Source.combineInput h₁ h₂
  let before ← get
  match before.cache.lookup input with
  | none => program .second ⟨m, nonceSignature x target k nonce e, h₁, h₂⟩
  | some _ =>
    let cached ← answerHash .second false input
    returnReply m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂
      (nonceSignature x target k nonce cached)))

def honestTail (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) (m : Message)
    (e : Challenge) (nonce : Nonzero F₂) : Run Envelope := do
  let k ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  let h₁ ← answerHash .second true (Source.innerInput P.encoding₁ (k.val • P.first.generator)
    (x.val • P.first.generator) m.2)
  let h₂ ← answerHash .second true (Source.innerInput P.encoding₂ (nonce.val • P.second.generator)
    (target.val • P.second.generator) m.2)
  honestAfter P x target m e k nonce h₁ h₂

noncomputable def honestSign (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) : Run Envelope := do
  if ¬ Source.inDomain m then returnReply m none
  else
    let e ← privateSample ($ᵗ Challenge)
    let nonce ← privateSample ($ᵗ (Nonzero F₂))
    honestTail P x target m e nonce

theorem honest_tail_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (e : Challenge) (nonce : Nonzero F₂) (s : State) :
    simulateQ primitiveImpl ((honestTail P x target m e nonce).run s) = (do
      let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
      let z₁ ← simulateQ primitiveImpl ((answerHash .second true
        (Source.innerInput P.encoding₁ (k.val • P.first.generator)
          (x.val • P.first.generator) m.2)).run s)
      let z₂ ← simulateQ primitiveImpl ((answerHash .second true
        (Source.innerInput P.encoding₂ (nonce.val • P.second.generator)
          (target.val • P.second.generator) m.2)).run z₁.2)
      simulateQ primitiveImpl ((honestAfter P x target m e k nonce z₁.1 z₂.1).run z₂.2)) := by
  simp [honestTail, StateT.run_bind, privateSample]

theorem honest_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) : simulateQ primitiveImpl ((honestSign P x target m).run s) =
      (if ¬ Source.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let e ← $ᵗ Challenge
        let nonce ← $ᵗ (Nonzero F₂)
        simulateQ primitiveImpl ((honestTail P x target m e nonce).run s)) := by
  by_cases hm : ¬ Source.inDomain m <;> simp [honestSign, hm, StateT.run_bind, privateSample]

end DualCurveSecurity.Source.Reduction.Second
