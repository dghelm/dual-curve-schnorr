module

public import DualCurveSecurity.First.OracleResults
public import DualCurveSecurity.Scheme

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstManaged
open DCS OracleSpec OracleComp

@[simp] theorem simulate_queryFirst (a : Bool) (b : Bytes) :
    simulateQ (baseImpl a) (query₁ b) = answerFirst b := by
  simp [query₁, HasQuery.query, baseImpl, hashImpl]
@[simp] theorem simulate_querySecond (a : Bool) (b : Bytes) :
    simulateQ (baseImpl a) (query₂ b) = answerSecond b := by
  simp [query₂, HasQuery.query, baseImpl, hashImpl]
@[simp] theorem simulate_queryCombine (a : Bool) (b : Bytes) :
    simulateQ (baseImpl a) (queryC b) = answerCombine a b := by
  simp [queryC, HasQuery.query, baseImpl, hashImpl]

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem firstField_combineInput (P : Suite A₁ A₂) (pk : A₁ × A₂)
    (h₁ h₂ : Challenge) (hp₁ : pk.1 ≠ 0) (hp₂ : pk.2 ≠ 0) :
    firstField (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 h₁ h₂) = h₁.bytes := by
  have hl : (P.encoding₁.encode pk.1 ++ P.encoding₂.encode pk.2).length = 100 := by
    simp [P.encoding₁.length pk.1 hp₁, P.encoding₂.length pk.2 hp₂]
  unfold firstField combineInput
  rw [← hl]
  simp [List.append_assoc, h₁.width]

structure VerificationWitness (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (bs : Envelope) (start finish : State) where
  bytes : Bytes
  envelope_eq : bs = some bytes
  signature : Signature F₁ F₂
  decoded : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes = .ok signature
  valid : P.earlyValid pk m signature
  firstDigest : Challenge
  secondDigest : Challenge
  last : finish.lastCombine = some
    (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 firstDigest secondDigest)
  cache : ∃ o, finish.combine.lookup
    (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 firstDigest secondDigest) =
      some (signature.challenge, o)
  events : finish.trace = start.trace ++
    [.inner (innerInput P.encoding₁ (P.reconstructed pk signature).1 pk.1 m) firstDigest.bytes,
     .combine firstDigest.bytes]

theorem verify_success_witness (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (bs : Envelope) (start finish : State)
    (hs : (true, finish) ∈ support ((simulateQ (baseImpl false) (P.verify pk m bs)).run start)) :
    Nonempty (VerificationWitness P pk m bs start finish) := by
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
        rw [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hs
        have heq : z₃.1 = sig.challenge := of_decide_eq_true hs.1.symm
        have hfin : finish = z₃.2 := hs.2
        subst finish
        have h₁ := answerFirst_trace _ start z₁ hz₁
        have h₂ := answerSecond_trace _ z₁.2 z₂ hz₂
        have h₃ := answerCombine_result false _ z₂.2 z₃ hz₃
        refine ⟨⟨bytes, rfl, sig, hd, hv, z₁.1, z₂.1, h₃.2.1, ?_, ?_⟩⟩
        · simpa only [heq] using h₃.2.2
        · rw [h₃.1, h₂, h₁, firstField_combineInput P pk z₁.1 z₂.1 hv.1 hv.2.1]
          simp only [List.append_assoc, List.singleton_append]
      · simp [Suite.verify, hd, hv] at hs

end DualCurveSecurity.FirstManaged
