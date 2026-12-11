module

public import DualCurveSecurity.First.RunGrowth
public import DualCurveSecurity.First.Budget

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

abbrev signQuery : SigningBase.Domain → Prop
  | .inr _ => True
  | _ => False
abbrev firstQuery : SigningBase.Domain → Prop
  | .inl (.inr (.inl _)) => True
  | _ => False
abbrev combineQuery : SigningBase.Domain → Prop
  | .inl (.inr (.inr (.inr _))) => True
  | _ => False
instance : DecidablePred signQuery := fun q => by
  rcases q with q | m <;> dsimp [signQuery] <;> infer_instance
instance : DecidablePred firstQuery := fun q => by
  rcases q with (q | (b | (b | b))) | m <;> dsimp [firstQuery] <;> infer_instance
instance : DecidablePred combineQuery := fun q => by
  rcases q with (q | (b | (b | b))) | m <;> dsimp [combineQuery] <;> infer_instance
abbrev innerCharged (q : SigningBase.Domain) : Prop := firstQuery q ∨ signQuery q
abbrev combineCharged (q : SigningBase.Domain) : Prop := combineQuery q ∨ signQuery q

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem sign_grow (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) :
    Grow (sign P x₂ y m) 1 1 := by
  unfold sign
  split
  · exact Grow.pure _ _ _
  · apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro e
    apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro s₁
    dsimp only
    split
    · refine Grow.then (a := 0) (b := 0) ?_ (by omega) (by omega) ?_
      · apply Grow.modify
        intro t
        exact SizeBounds.refl t _ _
      · intro _
        exact Grow.pure _ _ _
    · apply Grow.then (privateSample_grow _) (by omega) (by omega)
      intro k₂
      apply Grow.then Grow.get (by omega) (by omega)
      intro before
      apply Grow.then (second_grow _) (by omega) (by omega)
      intro h₂
      apply Grow.then (first_grow _) (by omega) (by omega)
      intro h₁
      split
      · refine Grow.then (a := 0) (b := 0) ?_ (by omega) (by omega) ?_
        · apply Grow.modify
          intro t
          exact SizeBounds.refl t _ _
        · intro _
          exact Grow.pure _ _ _
      · apply Grow.then (program_grow _ _ _) (by omega) (by omega)
        intro ok
        split <;> exact Grow.pure _ _ _

omit [DecidableEq A₂] in
theorem handler_grow (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SigningBase.Domain) : Grow (handler P x₂ y q)
      (if innerCharged q then 1 else 0) (if combineCharged q then 1 else 0) := by
  rcases q with (q | (b | (b | b))) | m
  · exact Grow.lift _
  · exact first_grow b
  · exact second_grow b
  · exact combine_grow true b
  · exact sign_grow P x₂ y m

theorem verify_grow (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    Grow (simulateQ (baseImpl false) (P.verify pk m bs)) 1 1 := by
  cases bs with
  | none => simp only [Suite.verify, simulateQ_pure]; exact Grow.pure _ _ _
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp only [Suite.verify, hd, simulateQ_pure]; exact Grow.pure _ _ _
    | ok sig =>
      by_cases hv : P.earlyValid pk m sig
      · simp only [Suite.verify, hd, ite_eq_left hv, Suite.oracleTranscript,
          simulateQ_bind, simulateQ_pure, simulate_querySecond,
          simulate_queryFirst, simulate_queryCombine, bind_assoc]
        apply Grow.then (first_grow _) (by omega) (by omega)
        intro h₂
        apply Grow.then (second_grow _) (by omega) (by omega)
        intro h₁
        exact Grow.then (combine_grow false _) (by omega) (by omega) (fun _ => Grow.pure _ _ _)
      · simp only [Suite.verify, hd, ite_eq_right hv, simulateQ_pure]
        exact Grow.pure _ _ _

omit [DecidableEq A₂] in
theorem source_inner_size (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp SigningBase (Message × Envelope)) (q : Nat)
    (hq : IsQueryBoundP oa innerCharged q) (s : State) (z : (Message × Envelope) × State)
    (hz : z ∈ support ((simulateQ (handler P x₂ y) oa).run s)) :
    z.2.first.values.length ≤ s.first.values.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.first.values.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.1
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.1

omit [DecidableEq A₂] in
theorem source_combine_size (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (oa : OracleComp SigningBase (Message × Envelope)) (q : Nat)
    (hq : IsQueryBoundP oa combineCharged q) (s : State) (z : (Message × Envelope) × State)
    (hz : z ∈ support ((simulateQ (handler P x₂ y) oa).run s)) :
    z.2.combineFields.length ≤ s.combineFields.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.combineFields.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.2.2
  · simpa [ht] using (handler_grow P x₂ y t st w hw).2.2.2

theorem main_sizes (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (qa₁ qaC qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (out : Output A₁) (hout : out ∈ support (main P adv y)) :
    out.state.first.values.length ≤ qa₁ + qs + 1 ∧
      out.state.combineFields.length ≤ qaC + qs + 1 := by
  rw [main] at hout
  obtain ⟨x₂, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨last, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  change last.2.first.values.length ≤ qa₁ + qs + 1 ∧
    last.2.combineFields.length ≤ qaC + qs + 1
  have hi := source_inner_size P x₂ y _ _ ((ha₁ _ _).or (hs _ _)) {} r hr
  have hc := source_combine_size P x₂ y _ _ ((haC _ _).or (hs _ _)) {} r hr
  have hg := verify_grow P _ r.1.1 r.1.2 r.2 last hv
  change r.2.first.values.length ≤ 0 + (qa₁ + qs) at hi
  change r.2.combineFields.length ≤ 0 + (qaC + qs) at hc
  exact ⟨by have := hg.2.1; omega, by have := hg.2.2.2; omega⟩

end DualCurveSecurity.FirstReduction
