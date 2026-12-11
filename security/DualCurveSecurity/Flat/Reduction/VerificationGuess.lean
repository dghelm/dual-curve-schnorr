module

public import DualCurveSecurity.Flat.Reduction.Invariants
public import DualCurveSecurity.Flat.Reduction.Verification
public import DualCurveSecurity.Freshness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp ENNReal

def FreshVerifierCell (s : State) : Prop :=
  ∃ b e, s.lastCombine = some b ∧ s.cache.lookup b = some (e, .verification)

theorem combine_guess (s : State) (hs : NoVerify s)
    (b : Bytes) (e : Challenge) :
    Pr{let z ← simulateQ primitiveImpl ((answerHash false b).run s)}[
      z.1 = e ∧ FreshVerifierCell z.2] ≤ (2^256 : ℝ≥0∞)⁻¹ := by
  cases hc : s.cache.lookup b with
  | none =>
    rw [hash_miss false b s hc]
    simp only [simulateQ_bind, simulateQ_pure, Source.Reduction.primitive_spy, pure_bind, Bool.false_eq_true,
      ↓reduceIte, Source.Reduction.primitive_sample]
    refine (prEvent_and_le_left _ _ _).trans ?_
    simp only [prEvent_norm]
    exact le_of_eq (by
      simp [Finset.filter_eq', challenge_card]
      norm_num)
  | some entry =>
    rw [hash_hit false b s entry.1 entry.2 hc]
    have hn : ¬ FreshVerifierCell (record s b) := by
      rintro ⟨x, f, hx, hf⟩
      have he : b = x := Option.some.inj hx
      subst x
      exact hs b f hf
    simp [hn]

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- A fresh final flat cell costs one raw challenge atom. -/
theorem verify_guess (P : Parameters A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (bs : Envelope) (s : State) (hs : NoVerify s) :
    Pr{let z ← simulateQ primitiveImpl ((simulateQ (baseImpl false)
      (Flat.verify P pk m bs)).run s)}[z.1 = true ∧ FreshVerifierCell z.2] ≤
        (2^256 : ℝ≥0∞)⁻¹ := by
  cases bs with
  | none => simp [Flat.verify]
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Flat.verify, hd]
    | ok sig =>
      by_cases hv : Flat.earlyValid P pk m sig
      · have he : simulateQ (baseImpl false) (Flat.verify P pk m (some bytes)) = (do
            let e ← answerHash false (Flat.flatInput P (P.reconstructed pk sig).1
              (P.reconstructed pk sig).2 pk.1 pk.2 m)
            pure (decide (e = sig.challenge))) := by
          simp [Flat.verify, hd, hv, Flat.oracleTranscript, Flat.queryHash, HasQuery.query, baseImpl]
          rfl
        rw [he]
        simp only [StateT.run_bind, simulateQ_bind]
        simpa only [StateT.run_pure, simulateQ_pure, prEvent_norm, decide_eq_true_eq] using
          combine_guess s hs (Flat.flatInput P (P.reconstructed pk sig).1
            (P.reconstructed pk sig).2 pk.1 pk.2 m) sig.challenge
      · simp [Flat.verify, hd, hv]

end DualCurveSecurity.Flat.Reduction
