module

public import DualCurveSecurity.Flat.Reduction.Second.HonestSigner
public import DualCurveSecurity.Flat.Reduction.LogSign
public import DualCurveSecurity.Flat.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Proof-only nonce order. This hybrid uses the one flat hash once. -/
noncomputable def compFirstSign (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) : OracleComp Flat.Base Envelope := do
  if ¬ Flat.inDomain m then pure none
  else
    let nonce ← (liftM ($ᵗ (Nonzero F₂)) : OracleComp Flat.Base (Nonzero F₂))
    let k ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) : OracleComp Flat.Base (Nonzero F₁))
    let e ← Flat.queryHash (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m)
    pure (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce e)))

noncomputable def standardSign (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) : Run Envelope := recordedBase true m (compFirstSign P x target m)

def standardAfter (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) (m : Message)
    (k : Nonzero F₁) (nonce : Nonzero F₂) : Run Envelope := do
  let e ← answerHash true (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m)
  returnReply m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce e)))

theorem standard_sign_factor (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) : simulateQ primitiveImpl ((standardSign P x target m).run s) =
      (if ¬ Flat.inDomain m then simulateQ primitiveImpl ((returnReply m none).run s) else do
        let nonce ← $ᵗ (Nonzero F₂)
        let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
        simulateQ primitiveImpl ((standardAfter P x target m k nonce).run s)) := by
  by_cases hm : ¬ Flat.inDomain m <;>
    simp [standardSign, recordedBase, compFirstSign, hm, standardAfter, StateT.run_bind,
      simulate_base_private, privateSample, Flat.queryHash,HasQuery.query]; rfl

theorem averaged_after_projection (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (k : Nonzero F₁) (nonce : Nonzero F₂) (s : State) :
    (do let e ← $ᵗ Challenge
        Prod.map id logCache <$> simulateQ primitiveImpl
          ((honestAfter P x target m e k nonce).run s)) =ᵈ
      Prod.map id logCache <$> simulateQ primitiveImpl ((standardAfter P x target m k nonce).run s) := by
  let input := Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m
  cases hc : s.cache.lookup input with
  | none =>
    have hp (e : Challenge) : (honestAfter P x target m e k nonce).run s =
        (program input e m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce e)))).run s := by
      simp [honestAfter, StateT.run_bind, hc, input]
    simp only [hp]
    simp [program, standardAfter, answerHash, StateT.run_bind, hc, input,
      observe, Source.Reduction.returnReply_run, Functor.map_map, logCache, programmed, record]
    let : MeasurableSpace (Envelope × LogState) := ⊤
    apply EvalDistEq.of_evalDist_eq
    apply congrArg evalDist
    congr 1
    funext e
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact (Source.Reduction.romCache_insert s input e .signing).trans (Source.Reduction.romCache_insert s input e (.adversary s.focusCount s.trace.length)).symm
      · rfl
  | some cell =>
    have he : ∀ e, simulateQ primitiveImpl ((honestAfter P x target m e k nonce).run s) =
        simulateQ primitiveImpl ((standardAfter P x target m k nonce).run s) := by
      intro e
      simp [honestAfter, standardAfter, StateT.run_bind, hc, input, answerHash]
    simp only [he]
    exact OracleComp.EvalDistEq.bind_const _ _

noncomputable def honestPrefix : ProbComp (Nonzero F₁ × Nonzero F₂) := do
  let nonce ← $ᵗ (Nonzero F₂)
  let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  pure (k, nonce)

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
            let z ← honestPrefix
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((honestAfter P x target m e z.1 z.2).run s)) := by
      simp [honest_tail_factor, honestPrefix, map_bind]
    have ht : Prod.map id logCache <$>
        (do let nonce ← $ᵗ (Nonzero F₂)
            let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
            simulateQ primitiveImpl ((standardAfter P x target m k nonce).run s)) =
        (do let z ← honestPrefix
            Prod.map id logCache <$> simulateQ primitiveImpl
              ((standardAfter P x target m z.1 z.2).run s)) := by
      simp [honestPrefix, map_bind]
    rw [hh, ht]
    refine (OracleComp.EvalDistEq.bind_bind_swap ($ᵗ Challenge) honestPrefix _).trans ?_
    apply EvalDistEq.bind_right
    intro z
    exact averaged_after_projection P x target m z.1 z.2 s

end DualCurveSecurity.Flat.Reduction.Second
