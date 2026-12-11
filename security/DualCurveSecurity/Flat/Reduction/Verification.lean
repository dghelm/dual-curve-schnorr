module

public import DualCurveSecurity.Flat.Reduction.Equations

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

structure Verified (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) (s : State) where
  bytes : Bytes
  envelope_eq : bs = some bytes
  sig : Signature F₁ F₂
  decoded : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes = .ok sig
  valid : Flat.earlyValid P pk m sig
  last : s.lastCombine = some (Flat.flatInput P (P.reconstructed pk sig).1 (P.reconstructed pk sig).2 pk.1 pk.2 m)
  cache : ∃ o, s.cache.lookup (Flat.flatInput P (P.reconstructed pk sig).1 (P.reconstructed pk sig).2 pk.1 pk.2 m) =
    some (sig.challenge,o)

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
theorem HashStep.cell {adv b s z} (h : HashStep adv b s z) : ∃ o, z.2.cache.lookup b = some (z.1,o) := by
  cases h with
  | hit e o hc => exact ⟨o,hc⟩
  | miss e hc => exact ⟨_,Managed.Table.lookup_insert _ _ _⟩

theorem verify_success_witness (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (start finish : State)
    (hs : (true,finish) ∈ support ((simulateQ (baseImpl false) (Flat.verify P pk m bs)).run start)) :
    Nonempty (Verified P pk m bs finish) := by
  cases bs with
  | none => simp [Flat.verify] at hs
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Flat.verify,hd] at hs
    | ok sig =>
      by_cases hv : Flat.earlyValid P pk m sig
      · have he : simulateQ (baseImpl false) (Flat.verify P pk m (some bytes)) = (do
            let e ← answerHash false (Flat.flatInput P (P.reconstructed pk sig).1
              (P.reconstructed pk sig).2 pk.1 pk.2 m)
            pure (decide (e = sig.challenge))) := by
          simp [Flat.verify,hd,hv,Flat.oracleTranscript,Flat.queryHash,HasQuery.query,baseImpl]
          rfl
        rw [he,StateT.run_bind] at hs
        obtain ⟨z,hz,hs⟩ := mem_support_bind_peel _ _ hs
        rw [StateT.run_pure,mem_support_pure_iff,Prod.mk.injEq] at hs
        have heq : z.1 = sig.challenge := of_decide_eq_true hs.1.symm
        have hfinish : finish = z.2 := hs.2
        subst finish
        have step := answerHash_step false _ start z hz
        exact ⟨⟨bytes,rfl,sig,hd,hv,step.last,by simpa only [heq] using step.cell⟩⟩
      · simp [Flat.verify,hd,hv] at hs

end DualCurveSecurity.Flat.Reduction
