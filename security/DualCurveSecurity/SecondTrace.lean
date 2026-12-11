module

public import DualCurveSecurity.SecondInvariants
public import DualCurveSecurity.TraceBridge
public import DualCurveSecurity.SecondFork

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] in
theorem sign_traced (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) :
    Traced (sign P x₁ y m) := by
  unfold sign
  split
  · exact Traced.pure _
  · apply (privateSample_traced _).bind
    intro e
    apply (privateSample_traced _).bind
    intro s₂
    dsimp only
    split
    · apply Traced.bind
      · apply Traced.modify
        intro _
        rfl
      · intro _
        exact Traced.pure _
    · apply (privateSample_traced _).bind
      intro k₁
      apply Traced.get.bind
      intro before
      apply (answerFirst_traced _).bind
      intro h₁
      apply (answerSecond_traced _).bind
      intro h₂
      split
      · apply Traced.bind
        · apply Traced.modify
          intro _
          rfl
        · intro _
          exact Traced.pure _
      · apply (program_traced _ _ _).bind
        intro ok
        split <;> exact Traced.pure _

omit [DecidableEq A₁] in
theorem handler_traced (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SigningBase.Domain) : Traced (handler P x₁ y q) := by
  rcases q with q | m
  · exact baseImpl_traced true q
  · exact sign_traced P x₁ y m

/-- State-transformer expression of the concrete source program, used to
compose structural trace invariants. -/
def mainRun (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) : Run (Option (Candidate A₂)) := do
  let x₁ ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  let pk := (x₁.val • P.first.generator, y)
  let (m, bs) ← simulateQ (handler P x₁ y) (adv.main pk x₁.val)
  let verified ← simulateQ (baseImpl false) (P.verify pk m bs)
  let s ← get
  pure (select P pk m bs verified s)

theorem mainRun_traced (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    Traced (mainRun P adv y) := by
  unfold mainRun
  apply (privateSample_traced _).bind
  intro x₁
  apply (simulateQ_traced _ (handler_traced P x₁ y) _).bind
  rintro ⟨m, bs⟩
  apply (simulateQ_traced _ (baseImpl_traced false) _).bind
  intro verified
  apply Traced.get.bind
  intro s
  exact Traced.pure _

theorem main_eq_run (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    main P adv y = (fun z => Output.mk z.1 z.2) <$> (mainRun P adv y).run {} := by
  simp [main, mainRun, StateT.run_bind, privateSample, map_bind]

/-- The required whole-program projection: every inner evaluation, repeat,
combiner call and successful programming event appears in the primitive path's
administrative log, in exactly the same order as the managed fixing trace. -/
theorem main_trace (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (log : QueryLog FocusSpec)
    (h : (out, log) ∈ support (main P adv y).withQueryLog) :
    out.state.trace = projectLog log := by
  rw [main_eq_run, logged_map, support_map] at h
  obtain ⟨z, hz, h⟩ := h
  cases h
  simpa only [List.nil_append, id_eq] using mainRun_traced P adv y {} z hz

theorem main_path_trace (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (path : PFunctor.FreeM.Path (main P adv y)) :
    (PFunctor.FreeM.output (main P adv y) path).state.trace =
      projectLog (PFunctor.FreeM.Path.trace (main P adv y) path).toList := by
  apply main_trace P adv y
  exact replayPathResult_mem_support_replayFirstRun (main P adv y) path
    (mem_support_replayFirstPath _ _)

/-- A successful actual contextual fork retains one common fixing-trace
prefix. This supplies common-prefix evidence rather than merely transporting
independent per-branch invariants. -/
theorem fork_common_prefix (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) (left right : Output A₂)
    (hs : some (left, right) ∈ support (fork P adv qb y)) :
    ∃ (n : Fin (qb + 1))
      (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor)
        (.inr (.inr ())) (main P adv y) n)
      (a b : occ.Completion),
      left = PFunctor.FreeM.output (main P adv y) a.path ∧
      right = PFunctor.FreeM.output (main P adv y) b.path ∧
      selector qb left = some n ∧ selector qb right = some n ∧
      a.answer ≠ b.answer ∧
      ∀ k, k < (projectLog occ.before.toList).length →
        left.state.trace[k]? = right.state.trace[k]? := by
  obtain ⟨path, n, located, second, _, hc₁, _, hne, hc₂, hl, hr⟩ :=
    contextFork_success (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb) hs
  have hl' : left = PFunctor.FreeM.output (main P adv y) located.completion.path := by
    simpa only [located.path_eq] using hl
  refine ⟨n, located.occurrence, located.completion, second, hl', hr,
    hl ▸ hc₁, hr ▸ hc₂, hne, ?_⟩
  intro k hk
  rw [hl', hr, main_path_trace, main_path_trace]
  exact completion_prefix_eq located.occurrence located.completion second k hk

end DualCurveSecurity.SecondReduction
