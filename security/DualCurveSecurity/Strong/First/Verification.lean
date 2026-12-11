module

public import DualCurveSecurity.Strong.First.CacheFlow
public import DualCurveSecurity.Strong.Recorded
public import DualCurveSecurity.First.VerificationWitness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem verified_witness (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (start finish : State)
    (hs : (true, finish) ∈ support ((simulateQ (baseImpl false) (P.verify pk m bs)).run start)) :
    Nonempty (Verified P pk m bs finish) := by
  cases bs with
  | none => simp [Suite.verify] at hs
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Suite.verify, hd] at hs
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig
      · have he : simulateQ (baseImpl false) (P.verify pk m (some bytes)) = (do
            let h₁ ← answerFirst (innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m)
            let h₂ ← answerSecond (innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m)
            let e ← answerCombine false (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 h₁ h₂)
            pure (decide (e = sig.challenge))) := by
          simp [Suite.verify, hd, hv, Suite.oracleTranscript]
        rw [he, StateT.run_bind] at hs
        obtain ⟨z₁, hz₁, hs⟩ := mem_support_bind_peel _ _ hs
        rw [StateT.run_bind] at hs
        obtain ⟨z₂, hz₂, hs⟩ := mem_support_bind_peel _ _ hs
        rw [StateT.run_bind] at hs
        obtain ⟨z₃, hz₃, hs⟩ := mem_support_bind_peel _ _ hs
        rw [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hs
        have heq : z₃.1 = sig.challenge := of_decide_eq_true hs.1.symm
        have hfin : finish = z₃.2 := hs.2
        subst finish
        have h₁ := first_cache_result _ start z₁ hz₁
        have h₂ := second_cache_result _ z₁.2 z₂ hz₂
        have h₃ := answerCombine_result false _ z₂.2 z₃ hz₃
        have hflow := combine_cache false _ z₂.2 z₃ hz₃
        refine ⟨⟨bytes, rfl, sig, hd, hv, z₁.1, z₂.1, h₃.2.1, ?_, ?_, ?_⟩⟩
        · simpa only [heq] using h₃.2.2
        · exact hflow.first _ _ (h₂.1.first _ _ h₁.2)
        · exact hflow.second _ _ h₂.2
      · simp [Suite.verify, hd, hv] at hs

end DualCurveSecurity.Strong.First
