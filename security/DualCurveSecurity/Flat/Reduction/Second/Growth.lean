module

public import DualCurveSecurity.Flat.Reduction.Second.Source
public import DualCurveSecurity.Flat.Reduction.Second.Budget
public import DualCurveSecurity.Flat.Reduction.Growth

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
open Source.Reduction (Grow returnReply_grow fail_grow)
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_grow (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r : A₂) (response : F₂) : Grow definitions (signTail P x y m e r response) 1 := by
  unfold signTail
  apply _root_.DualCurveSecurity.Source.Reduction.Grow.then (Source.Reduction.Grow.lift definitions _) (by omega)
  intro k
  exact program_grow _ _ _ _

omit [DecidableEq A₁] in
theorem sign_grow (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message) :
    Grow definitions (sign P x y m) 1 := by
  unfold sign
  split
  · exact (returnReply_grow m none).mono (by omega)
  · split
    · exact (fail_grow m).mono (by omega)
    · apply _root_.DualCurveSecurity.Source.Reduction.Grow.then (Source.Reduction.Grow.lift definitions _) (by omega)
      intro e
      apply _root_.DualCurveSecurity.Source.Reduction.Grow.then (Source.Reduction.Grow.lift definitions _) (by omega)
      intro response
      dsimp only
      split
      · exact (fail_grow m).mono (by omega)
      · exact signTail_grow P x y m e _ response

omit [DecidableEq A₁] in
theorem handler_grow (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (q : Flat.SigningBase.Domain) (s : State) (z : Flat.SigningBase.Range q × State)
    (hz : z ∈ support ((handler P x y q).run s)) :
    definitions z.2 ≤ definitions s + if Flat.hashQuery q ∨ Flat.signQuery q then 1 else 0 := by
  rcases q with (n | b) | m
  · exact Source.Reduction.Grow.lift definitions _ s z hz
  · exact hash_grow true b s z hz
  · exact sign_grow P x y m s z hz

theorem verify_grow (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    Grow definitions (simulateQ (baseImpl false) (Flat.verify P pk m bs)) 1 := by
  cases bs with
  | none => simp only [Flat.verify,simulateQ_pure]; exact Source.Reduction.Grow.pure _ _ _
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error err => simp only [Flat.verify,hd,simulateQ_pure]; exact Source.Reduction.Grow.pure _ _ _
    | ok sig =>
      by_cases hv : Flat.earlyValid P pk m sig
      · have he : simulateQ (baseImpl false) (Flat.verify P pk m (some bytes)) = (do
            let e ← answerHash false (Flat.flatInput P (P.reconstructed pk sig).1
              (P.reconstructed pk sig).2 pk.1 pk.2 m)
            pure (decide (e = sig.challenge))) := by
          simp [Flat.verify,hd,hv,Flat.oracleTranscript,Flat.queryHash,HasQuery.query,baseImpl]
          rfl
        rw [he]
        exact _root_.DualCurveSecurity.Source.Reduction.Grow.then (hash_grow _ _) (by omega)
          (fun _ => Source.Reduction.Grow.pure _ _ _)
      · simp only [Flat.verify,hd,ite_eq_right hv,simulateQ_pure]; exact Source.Reduction.Grow.pure _ _ _

/-- Counts every defined flat cell, including one possible program per Sign
and the ONE final verifier. There are no other signing-internal hash calls. -/
theorem main_definition_size (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) : definitions out.state ≤ qa+qs+1 := by
  rw [main] at hout
  obtain ⟨x,_,hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r,hr,hout⟩ := mem_support_bind_peel _ _ hout
  rw [finish] at hout
  obtain ⟨v,hv,hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  have hbudget := (ha (x.val • P.first.generator,y) x.val).or (hs (x.val • P.first.generator,y) x.val)
  have hd := hbudget.cost_le_of_mem_support_run_simulateQ definitions (impl := handler P x y)
    (fun q hq s z hz => by simpa only [hq,↓reduceIte] using handler_grow P x y q s z hz)
    (fun q hq s z hz => by simpa only [hq,↓reduceIte,Nat.add_zero] using handler_grow P x y q s z hz)
    {} r hr
  have hf := verify_grow P _ _ _ r.2 v hv
  change definitions v.2 ≤ _
  change definitions r.2 ≤ 0+(qa+qs) at hd
  omega

end DualCurveSecurity.Flat.Reduction.Second
