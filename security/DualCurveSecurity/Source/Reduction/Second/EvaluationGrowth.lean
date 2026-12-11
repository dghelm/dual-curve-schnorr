module

public import DualCurveSecurity.Source.Reduction.Second.Source
public import DualCurveSecurity.Source.Reduction.EvaluationGrowth

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_evaluation_grow (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r : A₂) (response : F₂) : Grow evaluations (signTail P x y m e r response) 3 := by
  unfold signTail
  apply Grow.then (Grow.lift _ _) (by omega)
  intro k
  apply Grow.then (Grow.get _) (by omega)
  intro before
  split
  · exact (fail_evaluation_grow m).mono (by omega)
  · apply Grow.then (hash_evaluation_grow _ _ _) (by omega)
    intro h
    apply Grow.then (hash_evaluation_grow _ _ _) (by omega)
    intro h'
    exact program_evaluation_grow _ _

omit [DecidableEq A₁] in
theorem sign_evaluation_grow (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message) :
    Grow evaluations (sign P x y m) 3 := by
  unfold sign
  split
  · exact (returnReply_evaluation_grow m none).mono (by omega)
  · split
    · exact (fail_evaluation_grow m).mono (by omega)
    · apply Grow.then (Grow.lift _ _) (by omega)
      intro e
      apply Grow.then (Grow.lift _ _) (by omega)
      intro response
      dsimp only
      split
      · exact (fail_evaluation_grow m).mono (by omega)
      · exact signTail_evaluation_grow P x y m e _ response

omit [DecidableEq A₁] in
theorem handler_evaluation_grow (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (q : Source.SigningBase.Domain) : Grow evaluations (handler P x y q)
      ((if Source.hashQuery q then 1 else 0) + 3 * (if Source.signQuery q then 1 else 0)) := by
  rcases q with (n | b) | m
  · exact Grow.lift _ _
  · exact hash_evaluation_grow _ _ b
  · exact sign_evaluation_grow P x y m

theorem verify_evaluation_grow (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    Grow evaluations (simulateQ (baseImpl .second false) (Source.verify P pk m bs)) 3 := by
  cases bs with
  | none => simp only [Source.verify, simulateQ_pure]; exact Grow.pure _ _ _
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp only [Source.verify, hd, simulateQ_pure]; exact Grow.pure _ _ _
    | ok sig =>
      by_cases hv : Source.earlyValid P pk m sig
      · simp only [Source.verify, hd, ite_eq_left hv, Source.oracleTranscript,
          simulateQ_bind, simulateQ_pure, simulate_queryHash, bind_assoc]
        apply Grow.then (hash_evaluation_grow _ _ _) (by omega)
        intro h
        apply Grow.then (hash_evaluation_grow _ _ _) (by omega)
        intro h'
        exact Grow.then (hash_evaluation_grow _ _ _) (by omega) (fun _ => Grow.pure _ _ _)
      · simp only [Source.verify, hd, ite_eq_right hv, simulateQ_pure]
        exact Grow.pure _ _ _

omit [DecidableEq A₁] in
theorem source_evaluation_size {V : Type} (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (oa : OracleComp Source.SigningBase V) (qa qs : Nat)
    (ha : IsQueryBoundP oa Source.hashQuery qa) (hs : IsQueryBoundP oa Source.signQuery qs)
    (s : State) (z : V × State) (hz : z ∈ support ((simulateQ (handler P x y) oa).run s)) :
    evaluations z.2 ≤ evaluations s + qa + 3 * qs :=
  cost_le_two_budgets evaluations (handler P x y) Source.hashQuery Source.signQuery
    (fun q s z hz => by simpa only [Nat.add_assoc] using handler_evaluation_grow P x y q s z hz) oa qa qs ha hs s z hz

/-- Exact total-evaluation cap, counting the two Sign inner misses, the fresh
programmed combiner cell and all three final Verify evaluations. -/
theorem main_evaluation_size (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) :
    evaluations out.state ≤ qa + 3 * qs + 3 := by
  rw [main] at hout
  obtain ⟨x, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  rw [finish] at hout
  obtain ⟨v, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  have hi := source_evaluation_size P x y _ qa qs (ha _ _) (hs _ _) {} r hr
  have hv' := verify_evaluation_grow P _ r.1.2.1 r.1.2.2 r.2 v hv
  change evaluations r.2 ≤ 0 + qa + 3 * qs at hi
  change evaluations v.2 ≤ qa + 3 * qs + 3
  omega

end DualCurveSecurity.Source.Reduction.Second
