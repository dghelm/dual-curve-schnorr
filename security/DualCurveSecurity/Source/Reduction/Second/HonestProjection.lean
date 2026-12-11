module

public import DualCurveSecurity.Source.Reduction.Second.StandardSigner
public import DualCurveSecurity.Source.Reduction.ROMQueries

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Actual one-cache ROM behavior, including cross-role cache reuse. First's
inner-call reorder is justified by the lazy-oracle commutation theorem. -/
theorem compFirst_ROM (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (c : Source.HashSpec.QueryCache) :
    (simulateQ Source.HashSpec.romImpl (compFirstSign P x target m)).run c =ᵈ
      (simulateQ Source.HashSpec.romImpl (Source.sign P (x, target) m)).run c := by
  by_cases hm : Source.inDomain m
  · have hleft : (simulateQ Source.HashSpec.romImpl (compFirstSign P x target m)).run c = (do
        let nonce ← $ᵗ (Nonzero F₂)
        let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
        let z₁ ← (Source.HashSpec.randomOracle (Source.innerInput P.encoding₁ (k.val • P.first.generator) (x.val • P.first.generator) m.2)).run c
        let z₂ ← (Source.HashSpec.randomOracle (Source.innerInput P.encoding₂ (nonce.val • P.second.generator) (target.val • P.second.generator) m.2)).run z₁.2
        let zc ← (Source.HashSpec.randomOracle (Source.combineInput z₁.1 z₂.1)).run z₂.2
        pure (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce zc.1)), zc.2)) := by
      simp [compFirstSign, hm, StateT.run_bind]
    rw [hleft]
    refine (EvalDistEq.bind_right _ (fun _ =>
      (Sampling.directNonzero_uniform RealEnvelope.n₁ (by decide)).bind_left _)).trans ?_
    have hright : (simulateQ Source.HashSpec.romImpl (Source.sign P (x, target) m)).run c = (do
        let k ← $ᵗ (Nonzero F₁)
        let nonce ← $ᵗ (Nonzero F₂)
        let z₁ ← (Source.HashSpec.randomOracle (Source.innerInput P.encoding₁ (k.val • P.first.generator)
          (x.val • P.first.generator) m.2)).run c
        let z₂ ← (Source.HashSpec.randomOracle (Source.innerInput P.encoding₂ (nonce.val • P.second.generator)
          (target.val • P.second.generator) m.2)).run z₁.2
        let zc ← (Source.HashSpec.randomOracle (Source.combineInput z₁.1 z₂.1)).run z₂.2
        pure (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce zc.1)), zc.2)) := by
      simp [Source.sign, hm, Suite.sampleSecrets, Source.signWithNonces, Source.oracleTranscript,
        Suite.publicKey, Suite.response, Suite.envelope, nonceSignature, StateT.run_bind]
    rw [hright]
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · simp [compFirstSign, Source.sign, hm]

theorem standard_ordinary_projection (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((standardSign P x target m).run s) =ᵈ
      (logSign P (x, target) m).run (logCache s) := by
  rw [standardSign, recorded_base_projection]
  exact (compFirst_ROM P x target m s.romCache).map
    (fun z => (z.1, (z.2, s.replyLog ++ [⟨m, z.1⟩])))

theorem honest_sign_projection (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((honestSign P x target m).run s) =ᵈ
      (logSign P (x, target) m).run (logCache s) :=
  (honest_standard_projection P x target m s).trans (standard_ordinary_projection P x target m s)

end DualCurveSecurity.Source.Reduction.Second
