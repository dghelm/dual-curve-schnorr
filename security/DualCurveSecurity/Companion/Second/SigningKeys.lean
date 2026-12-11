module

public import DualCurveSecurity.Companion.SigningKeys
public import DualCurveSecurity.Companion.Second.Session

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
open DualCurveSecurity.SecondReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Both fixed-width honest key slots are retained in each programmed input. -/
def HonestInput (P : Suite A₁ A₂) (pk : A₁ × A₂) (input : Bytes) : Prop :=
  ∃ h₁ h₂, input = combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 h₁ h₂

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_signingKeys (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (m : Message) (e : Challenge) (r₂ : A₂) (s₂ : F₂) :
    StateT.PreservesInv (signTail P x₁ y m e r₂ s₂) (SigningKeys (HonestInput P (x₁.val • P.first.generator, y))) := by
  intro s hs z hz
  have he : (signTail P x₁ y m e r₂ s₂).run s = (do
      let k₁ ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) :
        OracleComp FocusSpec (Nonzero F₁))
      let z₁ ← (answerFirst (innerInput P.encoding₁ (k₁.val • P.first.generator)
        (x₁.val • P.first.generator) m)).run s
      let z₂ ← (answerSecond (innerInput P.encoding₂ r₂ y m)).run z₁.2
      (afterSecond P x₁ y m e k₁ s₂ (s.second.lookup (innerInput P.encoding₂ r₂ y m)).isSome
        z₁.1 z₂.1).run z₂.2) := by
    simp [signTail, StateT.run_bind, privateSample]
  rw [he] at hz
  obtain ⟨k₁, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₁, hz₁, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₂, hz₂, hz⟩ := mem_support_bind_peel _ _ hz
  have hs₁ := answerFirst_signingKeys _ _ s hs z₁ hz₁
  have hs₂ := answerSecond_signingKeys _ _ z₁.2 hs₁ z₂ hz₂
  unfold afterSecond at hz
  split at hz
  · simp at hz
    subst z
    exact hs₂
  · rw [StateT.run_bind] at hz
    obtain ⟨z₃, hz₃, hz⟩ := mem_support_bind_peel _ _ hz
    have hg := hs₂.program_preserves (combineInput P.encoding₁ P.encoding₂
      (x₁.val • P.first.generator) y z₁.1 z₂.1) e m ⟨z₁.1, z₂.1, rfl⟩ z₃ hz₃
    split at hz <;> simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz <;>
      subst z <;> exact hg

omit [DecidableEq A₁] in
theorem sign_signingKeys (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (m : Message) : StateT.PreservesInv (sign P x₁ y m) (SigningKeys (HonestInput P (x₁.val • P.first.generator, y))) := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  ·
    apply StateT.preservesInv_bind _ _ (SigningKeys (HonestInput P (x₁.val • P.first.generator, y))) (privateSample_inv _ _)
    intro e
    apply StateT.preservesInv_bind _ _ (SigningKeys (HonestInput P (x₁.val • P.first.generator, y))) (privateSample_inv _ _)
    intro s₂
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ (SigningKeys (HonestInput P (x₁.val • P.first.generator, y)))
        (modify_inv (SigningKeys (HonestInput P (x₁.val • P.first.generator, y))) (fun s => { s with badSim := true }) (fun _ hs => hs))
      intro _
      exact StateT.preservesInv_pure _ _
    ·
      exact signTail_signingKeys P x₁ y m e _ s₂

omit [DecidableEq A₁] in
theorem session_signingKeys (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (sessionImpl P x₁ y)
      (SigningKeys (HonestInput P (x₁.val • P.first.generator, y))) :=
  ((base_signingKeys _ true).add (fun m => sign_signingKeys P x₁ y m)).add
    (base_signingKeys _ false)

end DualCurveSecurity.Companion.Second
