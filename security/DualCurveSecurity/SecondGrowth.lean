module

public import DualCurveSecurity.RunGrowth
public import DualCurveSecurity.SecondBudget

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

abbrev signQuery : SigningBase.Domain → Prop
  | .inr _ => True
  | _ => False
abbrev secondQuery : SigningBase.Domain → Prop
  | .inl (.inr (.inr (.inl _))) => True
  | _ => False
abbrev combineQuery : SigningBase.Domain → Prop
  | .inl (.inr (.inr (.inr _))) => True
  | _ => False
instance : DecidablePred signQuery := fun q => by
  rcases q with q | m <;> dsimp [signQuery] <;> infer_instance
instance : DecidablePred secondQuery := fun q => by
  rcases q with (q | (b | (b | b))) | m <;> dsimp [secondQuery] <;> infer_instance
instance : DecidablePred combineQuery := fun q => by
  rcases q with (q | (b | (b | b))) | m <;> dsimp [combineQuery] <;> infer_instance
abbrev innerCharged (q : SigningBase.Domain) : Prop := secondQuery q ∨ signQuery q
abbrev combineCharged (q : SigningBase.Domain) : Prop := combineQuery q ∨ signQuery q

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] in
theorem sign_grow (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) :
    Grow (sign P x₁ y m) 1 1 := by
  unfold sign
  split
  · exact Grow.pure _ _ _
  · apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro e
    apply Grow.then (privateSample_grow _) (by omega) (by omega)
    intro s₂
    dsimp only
    split
    · refine Grow.then (a := 0) (b := 0) ?_ (by omega) (by omega) ?_
      · apply Grow.modify
        intro t
        exact SizeBounds.refl t _ _
      · intro _
        exact Grow.pure _ _ _
    · apply Grow.then (privateSample_grow _) (by omega) (by omega)
      intro k₁
      apply Grow.then Grow.get (by omega) (by omega)
      intro before
      apply Grow.then (first_grow _) (by omega) (by omega)
      intro h₁
      apply Grow.then (second_grow _) (by omega) (by omega)
      intro h₂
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

omit [DecidableEq A₁] in
theorem handler_grow (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SigningBase.Domain) : Grow (handler P x₁ y q)
      (if innerCharged q then 1 else 0) (if combineCharged q then 1 else 0) := by
  rcases q with (q | (b | (b | b))) | m
  · exact Grow.lift _
  · exact first_grow b
  · exact second_grow b
  · exact combine_grow true b
  · exact sign_grow P x₁ y m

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
          simulateQ_bind, simulateQ_pure, simulate_queryFirst,
          simulate_querySecond, simulate_queryCombine, bind_assoc]
        apply Grow.then (first_grow _) (by omega) (by omega)
        intro h₁
        apply Grow.then (second_grow _) (by omega) (by omega)
        intro h₂
        exact Grow.then (combine_grow false _) (by omega) (by omega) (fun _ => Grow.pure _ _ _)
      · simp only [Suite.verify, hd, ite_eq_right hv, simulateQ_pure]
        exact Grow.pure _ _ _

omit [DecidableEq A₁] in
theorem source_inner_size (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (oa : OracleComp SigningBase (Message × Envelope)) (q : Nat)
    (hq : IsQueryBoundP oa innerCharged q) (s : State) (z : (Message × Envelope) × State)
    (hz : z ∈ support ((simulateQ (handler P x₁ y) oa).run s)) :
    z.2.second.values.length ≤ s.second.values.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.second.values.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.1
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.1

omit [DecidableEq A₁] in
theorem source_combine_size (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (oa : OracleComp SigningBase (Message × Envelope)) (q : Nat)
    (hq : IsQueryBoundP oa combineCharged q) (s : State) (z : (Message × Envelope) × State)
    (hz : z ∈ support ((simulateQ (handler P x₁ y) oa).run s)) :
    z.2.combineFields.length ≤ s.combineFields.length + q := by
  apply hq.cost_le_of_mem_support_run_simulateQ (fun t : State => t.combineFields.length)
    (fun t ht st w hw => ?_) (fun t ht st w hw => ?_) s z hz
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.2.2
  · simpa [ht] using (handler_grow P x₁ y t st w hw).2.2.2

theorem main_sizes (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (qa₂ qaC qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) :
    out.state.second.values.length ≤ qa₂ + qs + 1 ∧
      out.state.combineFields.length ≤ qaC + qs + 1 := by
  rw [main] at hout
  obtain ⟨x₁, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨last, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  change last.2.second.values.length ≤ qa₂ + qs + 1 ∧
    last.2.combineFields.length ≤ qaC + qs + 1
  have hi := source_inner_size P x₁ y _ _ ((ha₂ _ _).or (hs _ _)) {} r hr
  have hc := source_combine_size P x₁ y _ _ ((haC _ _).or (hs _ _)) {} r hr
  have hg := verify_grow P _ r.1.1 r.1.2 r.2 last hv
  change r.2.second.values.length ≤ 0 + (qa₂ + qs) at hi
  change r.2.combineFields.length ≤ 0 + (qaC + qs) at hc
  exact ⟨by have := hg.2.1; omega, by have := hg.2.2.2; omega⟩

end DualCurveSecurity.SecondReduction
