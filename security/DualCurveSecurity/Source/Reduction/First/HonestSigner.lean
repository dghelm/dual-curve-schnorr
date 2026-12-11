module

public import DualCurveSecurity.Source.Reduction.First.Nonzero

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

def nonceSignature (x : Nonzero F₂) (target : Nonzero F₁)
    (k : Nonzero F₂) (nonce : Nonzero F₁) (e : Challenge) : Signature F₁ F₂ := ⟨nonce.val + RealEnvelope.reduce₁ e * target.val, k.val + RealEnvelope.reduce₂ e * x.val, e⟩

/-- Proof-only honest signer: on a cache hit the raw challenge is reused and
both responses are recomputed. The pre-drawn unused challenge is private. -/
def honestAfter (_P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁) (m : Message)
    (e : Challenge) (k : Nonzero F₂) (nonce : Nonzero F₁) (h₁ h₂ : Challenge) : Run Envelope := do
  let input := Source.combineInput h₁ h₂
  let before ← get
  match before.cache.lookup input with
  | none => program .first ⟨m, nonceSignature x target k nonce e, h₁, h₂⟩
  | some _ =>
    let cached ← answerHash .first false input
    returnReply m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂
      (nonceSignature x target k nonce cached)))

def honestTail (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁) (m : Message)
    (e : Challenge) (nonce : Nonzero F₁) : Run Envelope := do
  let k ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let h₁ ← answerHash .first true (Source.innerInput P.encoding₂ (k.val • P.second.generator)
    (x.val • P.second.generator) m.2)
  let h₂ ← answerHash .first true (Source.innerInput P.encoding₁ (nonce.val • P.first.generator)
    (target.val • P.first.generator) m.2)
  honestAfter P x target m e k nonce h₂ h₁

noncomputable def honestSign (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) : Run Envelope := do
  if ¬ Source.inDomain m then returnReply m none
  else
    let e ← privateSample ($ᵗ Challenge)
    let nonce ← privateSample ($ᵗ (Nonzero F₁))
    honestTail P x target m e nonce

theorem honest_tail_factor (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) (e : Challenge) (nonce : Nonzero F₁) (s : State) :
    simulateQ primitiveImpl ((honestTail P x target m e nonce).run s) = (do
      let k ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
      let z₁ ← simulateQ primitiveImpl ((answerHash .first true
        (Source.innerInput P.encoding₂ (k.val • P.second.generator)
          (x.val • P.second.generator) m.2)).run s)
      let z₂ ← simulateQ primitiveImpl ((answerHash .first true
        (Source.innerInput P.encoding₁ (nonce.val • P.first.generator)
          (target.val • P.first.generator) m.2)).run z₁.2)
      simulateQ primitiveImpl ((honestAfter P x target m e k nonce z₂.1 z₁.1).run z₂.2)) := by
  simp [honestTail, StateT.run_bind, privateSample]

theorem honest_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) (s : State) : simulateQ primitiveImpl ((honestSign P x target m).run s) =
      (if ¬ Source.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let e ← $ᵗ Challenge
        let nonce ← $ᵗ (Nonzero F₁)
        simulateQ primitiveImpl ((honestTail P x target m e nonce).run s)) := by
  by_cases hm : ¬ Source.inDomain m <;> simp [honestSign, hm, StateT.run_bind, privateSample]

end DualCurveSecurity.Source.Reduction.First
