module

public import DualCurveSecurity.Source.Reduction.VerificationOrigin
public import DualCurveSecurity.Source.Reduction.Verification
public import DualCurveSecurity.Source.Reduction.Freshness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp ENNReal

def FreshVerifierCell (s : State) : Prop :=
  ∃ b e, s.lastCombine = some b ∧ s.cache.lookup b = some (e, .verification)

theorem combine_guess (side : Survivor) (s : State) (hs : NoVerify s)
    (b : Bytes) (hb : b.length = 64) (e : Challenge) :
    Pr{let z ← simulateQ primitiveImpl ((answerHash side false b).run s)}[
      z.1 = e ∧ FreshVerifierCell z.2] ≤ (2^256 : ℝ≥0∞)⁻¹ := by
  cases hc : s.cache.lookup b with
  | none =>
    rw [answerHash_64_miss side false b s hb hc]
    simp only [simulateQ_bind, simulateQ_pure, primitive_spy, pure_bind, Bool.false_eq_true,
      ↓reduceIte, primitive_sample]
    refine (prEvent_and_le_left _ _ _).trans ?_
    simp only [prEvent_norm]
    exact le_of_eq (by
      simp [SampleableType.prEvent_uniformSample_eq_singleton, challenge_card]
      norm_num)
  | some entry =>
    rw [answerHash_64_hit side false b s entry.1 entry.2 hb hc]
    have hn : ¬ FreshVerifierCell (recordCombine side s b) := by
      rintro ⟨x, f, hx, hf⟩
      have he : b = x := Option.some.inj hx
      subst x
      exact hs b f hf
    simp [hn]

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The only fresh final-combiner guess costs ONE raw challenge atom.
Both final inner calls have non-64 addresses at the real suite's widths. -/
theorem verify_guess (side : Survivor) (P : Parameters A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (bs : Envelope) (s : State) (hs : NoVerify s) :
    Pr{let z ← simulateQ primitiveImpl ((simulateQ (baseImpl side false)
      (Source.verify P pk m bs)).run s)}[z.1 = true ∧ FreshVerifierCell z.2] ≤
        (2^256 : ℝ≥0∞)⁻¹ := by
  cases bs with
  | none => simp [Source.verify]
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Source.verify, hd]
    | ok sig =>
      by_cases hv : Source.earlyValid P pk m sig
      · have he : simulateQ (baseImpl side false) (Source.verify P pk m (some bytes)) = (do
            let h₁ ← answerHash side false (Source.innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m.2)
            let h₂ ← answerHash side false (Source.innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m.2)
            let e ← answerHash side false (Source.combineInput h₁ h₂)
            pure (decide (e = sig.challenge))) := by
          simp [Source.verify, hd, hv, Source.oracleTranscript, Source.queryHash, HasQuery.query, baseImpl]
          rfl
        rw [he]
        simp only [StateT.run_bind, simulateQ_bind]
        apply prEvent_bind_le_of_forall_le_of_support
        intro z₁ hz₁
        have hs₁ := hash_noVerify side false _
          (Or.inr (inner_length_ne64 P.encoding₁ (by decide) _ _ _ hv.2.2.2.1 hv.1)) s hs z₁
          (support_simulateQ_subset primitiveImpl _ hz₁)
        apply prEvent_bind_le_of_forall_le_of_support
        intro z₂ hz₂
        have hs₂ := hash_noVerify side false _
          (Or.inr (inner_length_ne64 P.encoding₂ (by decide) _ _ _ hv.2.2.2.2 hv.2.1)) z₁.2 hs₁ z₂
          (support_simulateQ_subset primitiveImpl _ hz₂)
        simpa only [StateT.run_pure, simulateQ_pure, prEvent_norm, decide_eq_true_eq] using
          combine_guess side z₂.2 hs₂ (Source.combineInput z₁.1 z₂.1) (by simp) sig.challenge
      · simp [Source.verify, hd, hv]

end DualCurveSecurity.Source.Reduction
