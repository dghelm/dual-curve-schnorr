module

public import DualCurveSecurity.Flat.Reduction.Equations
public import DualCurveSecurity.Source.Reduction.RunBudget

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
export Source.Reduction (RunBudget nonzero_budget challenge_budget field₁_budget field₂_budget
  primitive_budget lifted_fin_budget returnReply_budget fail_budget)

theorem hash_budget (adv : Bool) (b : Bytes) : RunBudget (answerHash adv b) 2 := by
  intro s
  cases hc : s.cache.lookup b with
  | some cell =>
    rw [hash_hit adv b s cell.1 cell.2 hc,isQueryBoundP_map_iff]
    exact (Source.Reduction.spy_query_budget _).mono (by omega)
  | none =>
    rw [hash_miss adv b s hc]
    apply isQueryBoundP_bind (n := 1) (m := 1) (Source.Reduction.spy_query_budget _)
    intro u _
    cases adv
    · simp only [Bool.false_eq_true,↓reduceIte,bind_pure_comp,isQueryBoundP_map_iff]
      change IsQueryBoundP (challengeEquiv.symm <$> (liftM ($ᵗ (Fin (256^32))) : OracleComp FocusSpec _)) (fun _ => True) 1
      simpa only [isQueryBoundP_map_iff] using lifted_fin_budget (256^32)
    · simp [Source.Reduction.focused,HasQuery.query]

theorem program_budget (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) :
    RunBudget (program b e m reply) 1 := by
  intro s
  cases hc : s.cache.lookup b with
  | some cell => rw [program_hit b e m reply s (by simp [hc])]; exact (fail_budget m).mono (by omega) s
  | none => rw [program_miss b e m reply s hc,isQueryBoundP_map_iff]; exact Source.Reduction.spy_query_budget _

theorem base_budget (adv : Bool) (q : Flat.Base.Domain) : RunBudget (baseImpl adv q) 2 := by
  rcases q with n | b
  · intro s
    change IsQueryBoundP ((fun u => (u,s)) <$> (HasQuery.query (spec := FocusSpec) (.inl n))) (fun _ => True) 2
    simp [HasQuery.query]
  · exact hash_budget adv b

end DualCurveSecurity.Flat.Reduction
