module

public import DualCurveSecurity.Source.Reduction.First.Factors
public import DualCurveSecurity.Source.Reduction.PairHazard
public import DualCurveSecurity.Source.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem tail_oracle_bad (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r : A₁) (response : F₁) (s : State)
    (ht : TargetCount (safetyView s)) (hs : oracleBad s = false) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x y m e r response).run s)}[oracleBad z.2] ≤
      hazardSum challengeWeight s.trace.length 3 := by
  rw [tail_factor]
  apply prEvent_bind_le_of_forall_le
  intro k
  split
  · rw [(fail_flags m).event_zero s oracleBad (fun _ _ h => h.oracleBad_eq) hs]
    exact zero_le
  · exact pair_bad .first true
      (Source.innerInput P.encoding₂ (k.val • P.second.generator) (x.val • P.second.generator) m.2)
      (Source.innerInput P.encoding₁ r y m.2)
      (fun h₁ h₂ => program .first ⟨m, ⟨response, k.val + RealEnvelope.reduce₂ e * x.val, e⟩, h₂, h₁⟩)
      (fun _ _ => program_flags _ _) s ht hs

omit [DecidableEq A₂] in
theorem sign_oracle_bad (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (m : Message)
    (s : State) (ht : TargetCount (safetyView s)) (hs : oracleBad s = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x y m).run s)}[oracleBad z.2] ≤
      hazardSum challengeWeight s.trace.length 3 := by
  by_cases hy : y = 0
  · by_cases hm : Source.inDomain m <;>
      simp [sign, hm, hy, fail_run, returnReply_run, oracleBad, Bool.or_eq_false_iff.mp hs]
  · rw [sign_factor P x y hy]
    split
    · rw [(returnReply_flags m none).event_zero s oracleBad (fun _ _ h => h.oracleBad_eq) hs]
      exact zero_le
    · apply prEvent_bind_le_of_forall_le
      intro e
      apply prEvent_bind_le_of_forall_le
      intro z
      cases z with
      | none =>
        change Pr{let z ← simulateQ primitiveImpl ((fail m).run s)}[oracleBad z.2] ≤ _
        rw [(fail_flags m).event_zero s oracleBad (fun _ _ h => h.oracleBad_eq) hs]
        exact zero_le
      | some r => exact tail_oracle_bad P x y m e r.1 r.2 s ht hs

theorem verify_oracle_bad (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (s : State) (ht : TargetCount (safetyView s)) (hs : oracleBad s = false) :
    Pr{let z ← simulateQ primitiveImpl ((simulateQ (baseImpl .first false)
      (Source.verify P pk m bs)).run s)}[oracleBad z.2] ≤ hazardSum challengeWeight s.trace.length 3 := by
  obtain ⟨hc, hl⟩ := Bool.or_eq_false_iff.mp hs
  cases bs with
  | none => simp [Source.verify, oracleBad, hc, hl]
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp [Source.verify, hd, oracleBad, hc, hl]
    | ok sig =>
      by_cases hv : Source.earlyValid P pk m sig
      · have he : simulateQ primitiveImpl ((simulateQ (baseImpl .first false)
            (Source.verify P pk m (some bytes))).run s) = (do
            let z₁ ← simulateQ primitiveImpl ((answerHash .first false
              (Source.innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m.2)).run s)
            let z₂ ← simulateQ primitiveImpl ((answerHash .first false
              (Source.innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m.2)).run z₁.2)
            simulateQ primitiveImpl ((do
              let e ← answerHash .first false (Source.combineInput z₁.1 z₂.1)
              pure (decide (e = sig.challenge))).run z₂.2)) := by
          simp [Source.verify, hd, hv, Source.oracleTranscript, StateT.run_bind]
        rw [he]
        let after : Challenge → Challenge → Run Bool := fun h₁ h₂ => do
          let e ← answerHash .first false (Source.combineInput h₁ h₂)
          pure (decide (e = sig.challenge))
        have hf : ∀ h₁ h₂, FlagsFrame (after h₁ h₂) := fun h₁ h₂ =>
          (hash64_flags .first false _ (Source.combineInput_length h₁ h₂)).bind (fun _ => FlagsFrame.pure _)
        exact pair_bad .first false
          (Source.innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m.2)
          (Source.innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m.2) after hf s ht hs
      · simp [Source.verify, hd, hv, oracleBad, hc, hl]

end DualCurveSecurity.Source.Reduction.First
