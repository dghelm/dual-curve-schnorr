module

public import DualCurveSecurity.Flat.Reduction.Second.StandardSigner
public import DualCurveSecurity.Flat.Reduction.LogSign

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Joint reply/cache law against the actual single flat random oracle. -/
theorem compFirst_ROM (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (c : Flat.HashSpec.QueryCache) :
    (simulateQ Flat.HashSpec.romImpl (compFirstSign P x target m)).run c =ᵈ
      (simulateQ Flat.HashSpec.romImpl (Flat.sign P (x, target) m)).run c := by
  by_cases hm : Flat.inDomain m
  · have hleft : (simulateQ Flat.HashSpec.romImpl (compFirstSign P x target m)).run c = (do
        let nonce ← $ᵗ (Nonzero F₂)
        let k ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
        let z ← (Flat.HashSpec.randomOracle (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m)).run c
        pure (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce z.1)), z.2)) := by
      simp [compFirstSign,hm,StateT.run_bind]
    rw [hleft]
    refine (EvalDistEq.bind_right _ (fun _ =>
      (Sampling.directNonzero_uniform RealEnvelope.n₁ (by decide)).bind_left _)).trans ?_
    have hright : (simulateQ Flat.HashSpec.romImpl (Flat.sign P (x, target) m)).run c = (do
        let k ← $ᵗ (Nonzero F₁)
        let nonce ← $ᵗ (Nonzero F₂)
        let z ← (Flat.HashSpec.randomOracle (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m)).run c
        pure (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (nonceSignature x target k nonce z.1)), z.2)) := by
      simp [Flat.sign, hm, Suite.sampleSecrets, Flat.signWithNonces, Flat.oracleTranscript,
        Suite.publicKey, Suite.response, Suite.envelope, nonceSignature, StateT.run_bind]
    rw [hright]
    exact EvalDistEq.bind_bind_swap _ _ _
  · simp [compFirstSign,Flat.sign,hm]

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

end DualCurveSecurity.Flat.Reduction.Second
