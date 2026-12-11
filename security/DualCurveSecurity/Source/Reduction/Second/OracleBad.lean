module

public import DualCurveSecurity.Source.Reduction.Second.Marker
public import DualCurveSecurity.Source.Reduction.Second.Session
public import DualCurveSecurity.Source.Reduction.Second.EvaluationGrowth
public import DualCurveSecurity.Accumulation

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem session_target_count (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (primitiveImpl.mapStateTBase (sessionImpl P x y))
      (fun s => TargetCount (safetyView s)) := by
  intro q s hs z hz
  have hr := support_simulateQ_subset primitiveImpl _ hz
  cases q with
  | inl q => exact handler_invariant targetCountRules P x y q s hs z hr
  | inr r => exact simulateQ_run_preservesInv _ _ (base_invariant targetCountRules .second false) _ s hs z hr

/-- ONE birthday telescope accounts simultaneously for both collision and late
flags. Arbitrary prior digest fields are fixed targets before each fresh draw. -/
theorem session_oracle_bad_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (x : Nonzero F₁) (y : A₂)
    (qa qs : Nat) (ha : IsQueryBoundP (adv.main (x.val • P.first.generator, y) x.val) Source.hashQuery qa)
    (hs : IsQueryBoundP (adv.main (x.val • P.first.generator, y) x.val) Source.signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x y))
      (session P adv (x.val • P.first.generator, y) x.val)).run {}}[oracleBad z.2] ≤
      ((qa + 3*qs + 3 : Nat) : ℝ≥0∞) * ((qa + 3*qs + 2 : Nat) : ℝ≥0∞) /
        (2 * (2^256 : ℝ≥0∞)) := by
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x y)
  have hcnt : ∀ a s z, TargetCount (safetyView s) → ¬ oracleBad s = true →
      z ∈ support ((impl a).run s) → evaluations z.2 ≤ evaluations s +
        ((if sessionHash a then 1 else 0) + 3*(if sessionTriple a then 1 else 0)) := by
    intro a s z _ _ hz
    have hr := support_simulateQ_subset primitiveImpl _ hz
    cases a with
    | inl q => exact handler_evaluation_grow P x y q s z hr
    | inr r => exact verify_evaluation_grow P r.1 r.2.1 r.2.2 s z hr
  have hstep : ∀ a s, TargetCount (safetyView s) → ¬ oracleBad s = true →
      Pr{let z ← (impl a).run s}[oracleBad z.2 = true] ≤
        hazardSum challengeWeight (evaluations s)
          ((if sessionHash a then 1 else 0) + 3*(if sessionTriple a then 1 else 0)) := by
    intro a s ht hb
    have hclear := Bool.eq_false_iff.mpr hb
    rcases a with ((n | b) | m) | r
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz he => by
        have hp : StateT.PreservesInv (sessionImpl P x y (.inl (.inl (.inl n)))) (fun s => oracleBad s = false) :=
          by
            change StateT.PreservesInv (liftM (HasQuery.query (spec := FocusSpec) (.inl n) : OracleComp FocusSpec _)) _
            exact StateT.preservesInv_monadLift _ _
        have heq := hp s hclear z (support_simulateQ_subset primitiveImpl _ hz)
        exact Bool.false_ne_true (heq.symm.trans he))]
      exact zero_le
    · change Pr{let z ← simulateQ primitiveImpl ((answerHash .second true b).run s)}[oracleBad z.2] ≤
        hazardSum challengeWeight s.trace.length 1
      simpa only [hazardSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.add_zero, challengeWeight] using hash_oracle_bad .second true b s ht hclear
    · exact sign_oracle_bad P x y m s ht hclear
    · exact verify_oracle_bad P r.1 r.2.1 r.2.2 s ht hclear
  have h := weighted_hazard impl (sessionHash (A₁ := A₁) (A₂ := A₂))
    (sessionTriple (A₁ := A₁) (A₂ := A₂)) evaluations (fun s => TargetCount (safetyView s))
    (fun s => oracleBad s = true) challengeWeight challengeWeight_mono
    (session_target_count P x y) hcnt hstep (session P adv (x.val • P.first.generator, y) x.val)
    qa (qs+1) (session_hash_bound P adv _ _ qa ha) (session_triple_bound P adv _ _ qs hs)
    {} targetCount_empty (by decide)
  have hN : qa + 3*(qs+1) = qa + 3*qs + 3 := by omega
  change _ ≤ hazardSum challengeWeight 0 (qa + 3*(qs+1)) at h
  rw [hN] at h
  have he : hazardSum challengeWeight 0 (qa+3*qs+3) =
      ((qa+3*qs+3 : Nat) : ℝ≥0∞) * ((qa+3*qs+2 : Nat) : ℝ≥0∞) / (2*(2^256 : ℝ≥0∞)) := by
    simpa only [hazardSum, challengeWeight, Nat.zero_add,
      show qa+3*qs+3-1 = qa+3*qs+2 by omega] using
      DualCurveSecurity.SecondReduction.birthday_sum (qa+3*qs+3)
  rw [he] at h
  exact h

theorem main_oracle_bad_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[oracleBad out.state] ≤
      ((qa+3*qs+3 : Nat) : ℝ≥0∞) * ((qa+3*qs+2 : Nat) : ℝ≥0∞) / (2*(2^256 : ℝ≥0∞)) := by
  rw [main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_oracle_bad_bound P adv x y qa qs (ha _ _) (hs _ _)

end DualCurveSecurity.Source.Reduction.Second
