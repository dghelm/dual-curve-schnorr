module

public import DualCurveSecurity.First.VerificationOrigin
public import DualCurveSecurity.First.SigningExclusion

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec ENNReal

def VerifierCell (s : State) : Prop :=
  ∃ b e, s.lastCombine = some b ∧ s.combine.lookup b = some (e, .verification)

theorem combine_guess (s : State) (hs : NoVerify s) (b : Bytes) (e : Challenge) :
    Pr{let z ← simulateQ FirstReduction.primitiveImpl ((answerCombine false b).run s)}[
      z.1 = e ∧ VerifierCell z.2] ≤ (2^256 : ℝ≥0∞)⁻¹ := by
  cases hc : s.combine.lookup b with
  | none => exact (prEvent_and_le_left _ _ _).trans (le_of_eq (verification_miss s b e hc))
  | some entry =>
    rw [answerCombine_hit false s b entry.1 entry.2 hc]
    have hn : ¬ VerifierCell (recordCombine s b) := by
      rintro ⟨x, f, hx, hf⟩
      have hb : b = x := Option.some.inj hx
      subst x
      exact hs b f hf
    simp [hn]

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Blind final-verification guesses are charged once, after the complete
adaptive interaction and both verifier inner queries. -/
theorem verify_guess (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (s : State) (hs : NoVerify s) :
    Pr{let z ← (simulateQ FirstReduction.primitiveImpl
      ((simulateQ (baseImpl false) (P.verify pk m bs)).run s))}[
        z.1 = true ∧ VerifierCell z.2] ≤ (2^256 : ℝ≥0∞)⁻¹ := by
  cases bs with
  | none => simp [Suite.verify]
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Suite.verify, hd]
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig
      · have he : simulateQ (baseImpl false) (P.verify pk m (some bytes)) = (do
            let h₁ ← answerFirst (innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m)
            let h₂ ← answerSecond (innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m)
            let e ← answerCombine false (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 h₁ h₂)
            pure (decide (e = sig.challenge))) := by
          simp [Suite.verify, hd, hv, Suite.oracleTranscript]
        rw [he]
        simp only [StateT.run_bind, simulateQ_bind]
        apply prEvent_bind_le_of_forall_le_of_support
        intro z₁ hz₁
        have hs₁ := answerFirst_noVerify _ s hs z₁
          (support_simulateQ_subset FirstReduction.primitiveImpl _ hz₁)
        apply prEvent_bind_le_of_forall_le_of_support
        intro z₂ hz₂
        have hs₂ := answerSecond_noVerify _ z₁.2 hs₁ z₂
          (support_simulateQ_subset FirstReduction.primitiveImpl _ hz₂)
        simpa only [StateT.run_pure, simulateQ_pure, prEvent_norm, decide_eq_true_eq] using combine_guess z₂.2 hs₂
          (combineInput P.encoding₁ P.encoding₂ pk.1 pk.2 z₁.1 z₂.1) sig.challenge
      · simp [Suite.verify, hd, hv]

end DualCurveSecurity.FirstManaged
