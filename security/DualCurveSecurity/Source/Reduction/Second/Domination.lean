module

public import DualCurveSecurity.Source.Reduction.Second.HonestSigner
public import DualCurveSecurity.Source.Reduction.Second.Factors
public import DualCurveSecurity.SamplingDomination

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Comparison of COMPLETE post-states, including actual reply logs. -/
theorem after_domination (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) (m : Message)
    (e : Challenge) (k : Nonzero F₁) (nonce : Nonzero F₂) (h₁ h₂ : Challenge)
    (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((program .second
      ⟨m, nonceSignature x target k nonce e, h₁, h₂⟩).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((honestAfter P x target m e k nonce h₁ h₂).run s)}[Q z] := by
  cases hc : s.cache.lookup (Source.combineInput h₁ h₂) with
  | none =>
    have he : (honestAfter P x target m e k nonce h₁ h₂).run s =
        (program .second ⟨m, nonceSignature x target k nonce e, h₁, h₂⟩).run s := by
      simp [honestAfter, StateT.run_bind, hc]
    rw [he]
    exact prEvent_and_le_left _ _ _
  | some cell =>
    rw [program_hit .second s _ (by simpa [StoredReply.input] using show (s.cache.lookup (Source.combineInput h₁ h₂)).isSome by simp [hc]), fail_run]
    simp

theorem tail_domination (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) (m : Message)
    (e : Challenge) (nonce : Nonzero F₂) (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x (target.val • P.second.generator) m e
      (nonce.val • P.second.generator) (nonce.val + RealEnvelope.reduce₂ e * target.val)).run s)}[
        Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((honestTail P x target m e nonce).run s)}[Q z] := by
  rw [tail_factor, honest_tail_factor]
  apply prEvent_bind_mono_of_forall_le
  intro k
  split
  · simp [fail_run]
  · apply prEvent_bind_mono_of_forall_le
    intro z₁
    apply prEvent_bind_mono_of_forall_le
    intro z₂
    exact after_domination P x target m e k nonce z₁.1 z₂.1 z₂.2 Q

theorem sign_domination (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) (m : Message)
    (s : State) (Q : Envelope × State → Prop) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x target m).run s)}[Q z ∧ ¬ z.2.badSim] ≤
      Pr{let z ← simulateQ primitiveImpl ((honestSign P x target m).run s)}[Q z] := by
  rw [nonzero_sign_factor, honest_sign_factor]
  split
  · exact prEvent_and_le_left _ _ _
  · apply prEvent_bind_mono_of_forall_le
    intro e
    apply prEvent_bind_mono_of_forall_le
    intro nonce
    exact tail_domination P x target m e nonce s Q

end DualCurveSecurity.Source.Reduction.Second
