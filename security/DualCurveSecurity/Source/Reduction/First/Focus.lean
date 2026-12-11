module

public import DualCurveSecurity.Source.Reduction.First.Invariants
public import DualCurveSecurity.Source.Reduction.FocusOps

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_focus_preserves (P : Parameters A₁ A₂) (x : Nonzero F₂)
    (y : A₁) (m : Message) (e : Challenge) (r : A₁) (response : F₁) :
    FocusPreserves .first (signTail P x y m e r response) := by
  unfold signTail
  apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
  intro k
  apply FocusPreserves.get.bind
  intro before
  split
  · exact passive_traced_preserves (fail_passive m) (fail_traced _ m)
  · apply (answerHash_focus_preserves _ _ _).bind
    intro h
    apply (answerHash_focus_preserves _ _ _).bind
    intro h'
    exact passive_traced_preserves (program_passive _ _) (program_traced _ _)

omit [DecidableEq A₂] in
theorem sign_focus_preserves (P : Parameters A₁ A₂) (x : Nonzero F₂)
    (y : A₁) (m : Message) : FocusPreserves .first (sign P x y m) := by
  unfold sign
  split
  · exact passive_traced_preserves (returnReply_passive m none) (returnReply_traced _ m none)
  · split
    · exact passive_traced_preserves (fail_passive m) (fail_traced _ m)
    · apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
      intro e
      apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
      intro response
      dsimp only
      split
      · exact passive_traced_preserves (fail_passive m) (fail_traced _ m)
      · exact signTail_focus_preserves P x y m e _ response

omit [DecidableEq A₂] in
theorem handler_focus_preserves (P : Parameters A₁ A₂) (x : Nonzero F₂) (y : A₁)
    (q : Source.SigningBase.Domain) : FocusPreserves .first (handler P x y q) := by
  rcases q with q | m
  · exact base_focus_preserves _ _ q
  · exact sign_focus_preserves P x y m

def mainRun (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) : Run (Option (Candidate A₁)) := do
  let x ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let pk := (y, x.val • P.second.generator)
  let (other, m, bs) ← simulateQ (handler P x y) (adv.main pk x.val)
  let verified ← simulateQ (baseImpl .first false) (Source.verify P (y, other) m bs)
  let s ← get
  pure (select P (y, other) m bs verified s)

theorem main_eq_run (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    main P adv y = (fun z => Output.mk z.1 z.2) <$> (mainRun P adv y).run {} := by
  simp [main, finish, mainRun, StateT.run_bind, privateSample, map_bind]

theorem mainRun_focus_preserves (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    FocusPreserves .first (mainRun P adv y) := by
  unfold mainRun
  apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
  intro x
  apply (simulateQ_focus_preserves _ (handler_focus_preserves P x y) _).bind
  rintro ⟨other, m, bs⟩
  apply (simulateQ_focus_preserves _ (base_focus_preserves _ false) _).bind
  intro verified
  apply FocusPreserves.get.bind
  intro s
  exact FocusPreserves.pure _

/-- Every selected cache origin is tied to the actual focused query and its reply. -/
theorem main_focus_good (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁)
    (out : Output A₁) (log : QueryLog FocusSpec)
    (h : (out, log) ∈ support (main P adv y).withQueryLog) : FocusGood .first out.state log := by
  rw [main_eq_run, logged_map, support_map] at h
  obtain ⟨z, hz, h⟩ := h
  cases h
  simpa only [List.nil_append, id_eq] using
    mainRun_focus_preserves P adv y {} [] focusGood_empty z hz

theorem main_trace (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁)
    (out : Output A₁) (log : QueryLog FocusSpec)
    (h : (out, log) ∈ support (main P adv y).withQueryLog) :
    out.state.trace = projectLog .first log := (main_focus_good P adv y out log h).1

theorem main_path_trace (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁)
    (path : PFunctor.FreeM.Path (main P adv y)) :
    (PFunctor.FreeM.output (main P adv y) path).state.trace =
      projectLog .first (PFunctor.FreeM.Path.trace (main P adv y) path).toList := by
  apply main_trace P adv y
  exact replayPathResult_mem_support_replayFirstRun (main P adv y) path
    (mem_support_replayFirstPath _ _)

end DualCurveSecurity.Source.Reduction.First
