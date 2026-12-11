module

public import DualCurveSecurity.Source.Reduction.Transition
public import DualCurveSecurity.Source.Strong.Canonical

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

theorem HashStep.cell {side adv b s z} (h : HashStep side adv b s z) :
    ∃ o, z.2.cache.lookup b = some (z.1, o) := by
  cases h with
  | innerHit e o hb hc => exact ⟨o, hc⟩
  | combineHit e o hb hc => exact ⟨o, hc⟩
  | innerMiss e hb hc => exact ⟨.inner, Managed.Table.lookup_insert _ _ _⟩
  | combineMiss e hb hc => exact ⟨_, Managed.Table.lookup_insert _ _ _⟩

theorem HashStep.trace_inner {side adv b s z} (h : HashStep side adv b s z)
    (hb : b.length ≠ 64) : z.2.trace = s.trace ++ [.inner b z.1.bytes] := by
  cases h <;> simp_all [recordInner]

theorem HashStep.trace_combine {side adv b s z} (h : HashStep side adv b s z)
    (hb : b.length = 64) : z.2.trace = s.trace ++ [.combine (targetField side b)] := by
  cases h <;> simp_all [recordCombine, fresh64]

theorem HashStep.last64 {side adv b s z} (h : HashStep side adv b s z)
    (hb : b.length = 64) : z.2.lastCombine = some b := by
  cases h <;> simp_all [recordCombine, fresh64]

@[simp] theorem simulate_queryHash (side : Survivor) (adv : Bool) (b : Bytes) :
    simulateQ (baseImpl side adv) (Source.queryHash b) = answerHash side adv b := by
  simp [Source.queryHash, HasQuery.query, baseImpl]
  rfl

/-- Valid real-suite inner addresses are never 64 bytes. The two roles may
still overlap across different messages; this lemma does not separate them. -/
theorem inner_length_ne64 {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    (hw : 32 < w) (r p : A) (m : Bytes) (hr : r ≠ 0) (hp : p ≠ 0) :
    (Source.innerInput enc r p m).length ≠ 64 := by
  simp only [Source.innerInput, List.length_append, enc.length r hr, enc.length p hp]
  omega

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Actual final verification, with both inner replies taken from the ONE cache. -/
structure VerificationWitness (side : Survivor) (P : Parameters A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (bs : Envelope) (start finish : State) extends
    Source.Strong.Transcript P pk m bs finish.lookup where
  last : finish.lastCombine = some (Source.combineInput firstDigest secondDigest)
  cache : ∃ o, finish.cache.lookup (Source.combineInput firstDigest secondDigest) =
    some (sig.challenge, o)
  events : finish.trace = start.trace ++
    [.inner (Source.innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m.2) firstDigest.bytes,
     .inner (Source.innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m.2) secondDigest.bytes,
     .combine (targetField side (Source.combineInput firstDigest secondDigest))]

theorem verify_success_witness (side : Survivor) (P : Parameters A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (bs : Envelope) (start finish : State)
    (hs : (true, finish) ∈ support ((simulateQ (baseImpl side false) (Source.verify P pk m bs)).run start)) :
    Nonempty (VerificationWitness side P pk m bs start finish) := by
  cases bs with
  | none => simp [Source.verify] at hs
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Source.verify, hd] at hs
    | ok sig =>
      by_cases hv : Source.earlyValid P pk m sig
      · have he : simulateQ (baseImpl side false) (Source.verify P pk m (some bytes)) = (do
            let h₁ ← answerHash side false (Source.innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m.2)
            let h₂ ← answerHash side false (Source.innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m.2)
            let e ← answerHash side false (Source.combineInput h₁ h₂)
            pure (decide (e = sig.challenge))) := by
          simp [Source.verify, hd, hv, Source.oracleTranscript]
        rw [he, StateT.run_bind] at hs
        obtain ⟨z₁, hz₁, hs⟩ := mem_support_bind_peel _ _ hs
        rw [StateT.run_bind] at hs
        obtain ⟨z₂, hz₂, hs⟩ := mem_support_bind_peel _ _ hs
        rw [StateT.run_bind] at hs
        obtain ⟨z₃, hz₃, hs⟩ := mem_support_bind_peel _ _ hs
        rw [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hs
        have heq : z₃.1 = sig.challenge := of_decide_eq_true hs.1.symm
        have hfinish : finish = z₃.2 := hs.2
        subst finish
        have h₁ := answerHash_step side false _ start z₁ hz₁
        have h₂ := answerHash_step side false _ z₁.2 z₂ hz₂
        have h₃ := answerHash_step side false _ z₂.2 z₃ hz₃
        obtain ⟨o₁, ho₁⟩ := h₁.cell
        obtain ⟨o₂, ho₂⟩ := h₂.cell
        have hf₁ := h₃.extends _ _ (h₂.extends _ _ ho₁)
        have hf₂ := h₃.extends _ _ ho₂
        refine ⟨{
          toTranscript := ⟨bytes, rfl, sig, hd, hv, z₁.1, z₂.1, ?_, ?_⟩
          last := h₃.last64 (Source.combineInput_length _ _)
          cache := ?_
          events := ?_ }⟩
        · exact congrArg (Option.map Prod.fst) hf₁
        · exact congrArg (Option.map Prod.fst) hf₂
        · simpa only [heq] using h₃.cell
        · rw [h₃.trace_combine (Source.combineInput_length _ _),
            h₂.trace_inner (inner_length_ne64 _ (by decide) _ _ _ hv.2.2.2.2 hv.2.1),
            h₁.trace_inner (inner_length_ne64 _ (by decide) _ _ _ hv.2.2.2.1 hv.1)]
          simp only [List.append_assoc, List.singleton_append]
          rfl
      · simp [Source.verify, hd, hv] at hs

end DualCurveSecurity.Source.Reduction
