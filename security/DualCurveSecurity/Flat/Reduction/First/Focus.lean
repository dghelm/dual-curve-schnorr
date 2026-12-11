module

public import DualCurveSecurity.Flat.Reduction.First.Source
public import DualCurveSecurity.Flat.Reduction.Provenance

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.First
open DCS OracleSpec OracleComp Source.Reduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_focus (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r : A₁) (response : F₁) : FocusPreserves .second (signTail P x y m e r response) := by
  unfold signTail
  apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
  intro k
  exact program_focus_preserves _ _ _ _

omit [DecidableEq A₂] in
theorem sign_focus (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (m : Message) :
    FocusPreserves .second (sign P x y m) := by
  unfold sign
  split
  · exact passive_traced_preserves (returnReply_passive m none) (returnReply_traced .second m none)
  · split
    · exact passive_traced_preserves (fail_passive m) (fail_traced .second m)
    · apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
      intro e
      apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
      intro response
      dsimp only
      split
      · exact passive_traced_preserves (fail_passive m) (fail_traced .second m)
      · exact signTail_focus P x y m e _ response

omit [DecidableEq A₂] in
theorem handler_focus (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁) (q : Flat.SigningBase.Domain) :
    FocusPreserves .second (handler P x y q) := by
  cases q with
  | inl q => exact Flat.Reduction.base_focus_preserves true q
  | inr m => exact sign_focus P x y m

def mainRun (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) : Run (Option (Candidate A₁)) := do
  let x ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let r ← simulateQ (handler P x y) (adv.main (y, x.val • P.second.generator) x.val)
  let v ← simulateQ (baseImpl false) (Flat.verify P (y,r.1) r.2.1 r.2.2)
  let s ← get
  pure (select P (y,r.1) r.2.1 r.2.2 v s)

theorem main_eq_run (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    main P adv y = (fun z => Output.mk z.1 z.2) <$> (mainRun P adv y).run {} := by
  simp [main,mainRun,finish,StateT.run_bind,privateSample]

/-- Concrete cache provenance holds through all private randomness and programs. -/
theorem main_focus_good (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁)
    (out : Output A₁) (log : QueryLog FocusSpec) (h : (out,log) ∈ support (main P adv y).withQueryLog) :
    FocusGood .second out.state log := by
  have hp : FocusPreserves .second (mainRun P adv y) := by
    unfold mainRun
    apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
    intro x
    apply (simulateQ_focus_preserves _ (handler_focus P x y) _).bind
    intro r
    apply (simulateQ_focus_preserves _ (Flat.Reduction.base_focus_preserves false) _).bind
    intro v
    apply FocusPreserves.get.bind
    intro s
    exact FocusPreserves.pure _
  rw [main_eq_run,logged_map,support_map] at h
  obtain ⟨z,hz,he⟩ := h
  have hg := hp {} [] focusGood_empty z hz
  have hout : out = ⟨z.1.1,z.1.2⟩ := (congrArg Prod.fst he).symm
  have hlog : log = z.2 := (congrArg Prod.snd he).symm
  subst out
  subst log
  simpa only [List.nil_append] using hg

end DualCurveSecurity.Flat.Reduction.First
