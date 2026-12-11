module

public import DualCurveSecurity.Source.Reduction.Second.HonestSigner
public import DualCurveSecurity.Source.Reduction.LogSign
public import DualCurveSecurity.Source.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Proof-only companion-first ordering. Its three calls all use the SINGLE
hash interface; final cache/reply-log projection is what is compared to VSRC. -/
noncomputable def compFirstSign (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) : OracleComp Source.Base Envelope := do
  if ¬ Source.inDomain m then pure none
  else
    let nonce ← (liftM ($ᵗ (Nonzero F₂)) : OracleComp Source.Base (Nonzero F₂))
    let k ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) : OracleComp Source.Base (Nonzero F₁))
    let h₁ ← Source.queryHash (Source.innerInput P.encoding₁ (k.val • P.first.generator)
      (x.val • P.first.generator) m.2)
    let h₂ ← Source.queryHash (Source.innerInput P.encoding₂ (nonce.val • P.second.generator)
      (target.val • P.second.generator) m.2)
    let e ← Source.queryHash (Source.combineInput h₁ h₂)
    pure (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce e)))

/-- This proof hybrid is used ONLY under primitive interpretation and
cache/reply-log projection. No focus or replay claim is made about it. -/
noncomputable def standardSign (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) : Run Envelope := recordedBase .second true m (compFirstSign P x target m)

def standardAfter (x : Nonzero F₁) (target : Nonzero F₂) (m : Message)
    (k : Nonzero F₁) (nonce : Nonzero F₂) (h₁ h₂ : Challenge) : Run Envelope := do
  let e ← answerHash .second true (Source.combineInput h₁ h₂)
  returnReply m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce e)))

theorem standard_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) : simulateQ primitiveImpl ((standardSign P x target m).run s) =
      (if ¬ Source.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let nonce ← $ᵗ (Nonzero F₂)
        let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
        let z₁ ← simulateQ primitiveImpl ((answerHash .second true
          (Source.innerInput P.encoding₁ (k.val • P.first.generator)
            (x.val • P.first.generator) m.2)).run s)
        let z₂ ← simulateQ primitiveImpl ((answerHash .second true
          (Source.innerInput P.encoding₂ (nonce.val • P.second.generator)
            (target.val • P.second.generator) m.2)).run z₁.2)
        simulateQ primitiveImpl ((standardAfter x target m k nonce z₁.1 z₂.1).run z₂.2)) := by
  by_cases hm : ¬ Source.inDomain m <;>
    simp [standardSign, recordedBase, compFirstSign, hm, standardAfter, StateT.run_bind,
      simulate_base_private, privateSample]

theorem averaged_after_projection (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (k : Nonzero F₁) (nonce : Nonzero F₂) (h₁ h₂ : Challenge) (s : State) :
    (do let e ← $ᵗ Challenge
        Prod.map id logCache <$> simulateQ primitiveImpl
          ((honestAfter P x target m e k nonce h₁ h₂).run s)) =ᵈ
      Prod.map id logCache <$> simulateQ primitiveImpl ((standardAfter x target m k nonce h₁ h₂).run s) := by
  let input := Source.combineInput h₁ h₂
  have hlen : input.length = 64 := Source.combineInput_length _ _
  cases hc : s.cache.lookup input with
  | none =>
    have hp (e : Challenge) : (honestAfter P x target m e k nonce h₁ h₂).run s =
        (program .second ⟨m, nonceSignature x target k nonce e, h₁, h₂⟩).run s := by
      simp [honestAfter, StateT.run_bind, hc, input]
    simp only [hp]
    simp [program, StoredReply.input, StoredReply.envelope, nonceSignature, standardAfter, answerHash, StateT.run_bind, hc, input, Source.combineInput_length,
      observe, returnReply_run, Functor.map_map, logCache]
    let : MeasurableSpace (Envelope × LogState) := ⊤
    apply EvalDistEq.of_evalDist_eq
    apply congrArg evalDist
    congr 1
    funext e
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact (romCache_insert s input e .signing).trans (romCache_insert s input e (.adversary s.focusCount s.trace.length)).symm
      · rfl
  | some cell =>
    have he : ∀ e, simulateQ primitiveImpl ((honestAfter P x target m e k nonce h₁ h₂).run s) =
        simulateQ primitiveImpl ((standardAfter x target m k nonce h₁ h₂).run s) := by
      intro e
      simp [honestAfter, standardAfter, StateT.run_bind, hc, input, answerHash, Source.combineInput_length]
    simp only [he]
    exact OracleComp.EvalDistEq.bind_const _ _

noncomputable def honestPrefix (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) : ProbComp ((Nonzero F₁ × Nonzero F₂) × (Challenge × Challenge) × State) := do
  let nonce ← $ᵗ (Nonzero F₂)
  let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  let z₁ ← simulateQ primitiveImpl ((answerHash .second true
    (Source.innerInput P.encoding₁ (k.val • P.first.generator) (x.val • P.first.generator) m.2)).run s)
  let z₂ ← simulateQ primitiveImpl ((answerHash .second true
    (Source.innerInput P.encoding₂ (nonce.val • P.second.generator) (target.val • P.second.generator) m.2)).run z₁.2)
  pure ((k, nonce), (z₁.1, z₂.1), z₂.2)

/-- Challenge hoisting is justified through an independent full prefix. The
prefix itself uses the shared cache; no role-independence premise occurs. -/
theorem honest_standard_projection (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((honestSign P x target m).run s) =ᵈ
      Prod.map id logCache <$> simulateQ primitiveImpl ((standardSign P x target m).run s) := by
  rw [honest_sign_factor, standard_sign_factor]
  split
  · exact EvalDistEq.refl _
  · have hh : Prod.map id logCache <$>
        (do let e ← $ᵗ Challenge
            let nonce ← $ᵗ (Nonzero F₂)
            simulateQ primitiveImpl ((honestTail P x target m e nonce).run s)) =
        (do let e ← $ᵗ Challenge
            let z ← honestPrefix P x target m s
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((honestAfter P x target m e z.1.1 z.1.2 z.2.1.1 z.2.1.2).run z.2.2)) := by
      simp [honest_tail_factor, honestPrefix, map_bind]
    have ht : Prod.map id logCache <$>
        (do let nonce ← $ᵗ (Nonzero F₂)
            let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
            let z₁ ← simulateQ primitiveImpl ((answerHash .second true
              (Source.innerInput P.encoding₁ (k.val • P.first.generator) (x.val • P.first.generator) m.2)).run s)
            let z₂ ← simulateQ primitiveImpl ((answerHash .second true
              (Source.innerInput P.encoding₂ (nonce.val • P.second.generator) (target.val • P.second.generator) m.2)).run z₁.2)
            simulateQ primitiveImpl ((standardAfter x target m k nonce z₁.1 z₂.1).run z₂.2)) =
        (do let z ← honestPrefix P x target m s
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((standardAfter x target m z.1.1 z.1.2 z.2.1.1 z.2.1.2).run z.2.2)) := by
      simp [honestPrefix, map_bind]
    rw [hh, ht]
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Challenge) (honestPrefix P x target m s) _).trans ?_
    apply EvalDistEq.bind_right
    intro z
    exact averaged_after_projection P x target m z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2

end DualCurveSecurity.Source.Reduction.Second
