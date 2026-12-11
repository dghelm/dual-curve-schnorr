module

public import DualCurveSecurity.Source.Reduction.Growth
public import VCVio.OracleComp.QueryTracking.QueryBound.Hazard
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp ENNReal

/-- Sum of per-event hazards from a chosen counter. The source application
counts every trace event, including cache hits and successful programs. -/
noncomputable def hazardSum (w : Nat → ℝ≥0∞) (r n : Nat) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, w (r + i)

theorem hazardSum_add (w : Nat → ℝ≥0∞) (r a b : Nat) :
    hazardSum w r a + hazardSum w (r + a) b = hazardSum w r (a + b) := by
  unfold hazardSum
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem hazardSum_mono_start (w : Nat → ℝ≥0∞) (hw : Monotone w) {r s n : Nat}
    (h : r ≤ s) : hazardSum w r n ≤ hazardSum w s n := by
  exact Finset.sum_le_sum (fun i _ => hw (by omega))

/-- Weighted adaptive birthday telescope. A hash query may add one event,
a Sign request three. Grouping the signing substeps does not introduce a factor
of three in the FINAL birthday bound. No successful-path conditioning occurs. -/
theorem weighted_hazard {ι V : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT State ProbComp))
    (p q : spec.Domain → Prop) [DecidablePred p] [DecidablePred q]
    (rank : State → Nat) (inv bad : State → Prop) (w : Nat → ℝ≥0∞) (hw : Monotone w)
    (hinv : QueryImpl.PreservesInv impl inv)
    (hcnt : ∀ a s z, inv s → ¬ bad s → z ∈ support ((impl a).run s) →
      rank z.2 ≤ rank s + ((if p a then 1 else 0) + 3 * (if q a then 1 else 0)))
    (hstep : ∀ a s, inv s → ¬ bad s →
      Pr{let z ← (impl a).run s}[bad z.2] ≤
        hazardSum w (rank s) ((if p a then 1 else 0) + 3 * (if q a then 1 else 0)))
    (oa : OracleComp spec V) (na nb : Nat) (ha : IsQueryBoundP oa p na) (hb : IsQueryBoundP oa q nb)
    (s : State) (hs : inv s) (hsafe : ¬ bad s) :
    Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤ hazardSum w (rank s) (na + 3 * nb) := by
  induction oa using OracleComp.inductionOn generalizing na nb s with
  | pure v =>
    simp only [simulateQ_pure, StateT.run_pure]
    rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz => by
      rw [mem_support_pure_iff] at hz
      exact hz ▸ hsafe)]
    exact zero_le
  | query_bind a next ih =>
    rw [isQueryBoundP_query_bind_iff] at ha hb
    let c := (if p a then 1 else 0) + 3 * (if q a then 1 else 0)
    let n := (if p a then na - 1 else na) + 3 * (if q a then nb - 1 else nb)
    have hbudget : c + n = na + 3 * nb := by
      dsimp [c, n]
      by_cases hp : p a <;> by_cases hq : q a <;> simp_all only [↓reduceIte,
        not_true_eq_false, not_false_eq_true, false_or, true_or] <;> omega
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => bad z.2) _
      (ε := hazardSum w (rank s + c) n) (fun z hz hbz => ?_)).trans ?_
    · exact (ih z.1 _ _ (ha.2 z.1) (hb.2 z.1) z.2 (hinv a s hs z hz) hbz).trans
        (hazardSum_mono_start w hw (hcnt a s z hs hsafe hz))
    · have h := add_le_add (hstep a s hs hsafe) (le_refl (hazardSum w (rank s + c) n))
      change _ ≤ hazardSum w (rank s) c + hazardSum w (rank s + c) n at h
      rw [hazardSum_add, hbudget] at h
      exact h

end DualCurveSecurity.Source.Reduction
