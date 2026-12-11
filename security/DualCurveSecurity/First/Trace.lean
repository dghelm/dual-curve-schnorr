module

public import DualCurveSecurity.First.Invariants
public import DualCurveSecurity.First.TraceBridge
public import DualCurveSecurity.First.Fork

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem sign_traced (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) :
    Traced (sign P x₂ y m) := by
  unfold sign
  split
  · exact Traced.pure _
  · apply (privateSample_traced _).bind
    intro e
    apply (privateSample_traced _).bind
    intro s₁
    dsimp only
    split
    · apply Traced.bind
      · apply Traced.modify
        intro _
        rfl
      · intro _
        exact Traced.pure _
    · apply (privateSample_traced _).bind
      intro k₂
      apply Traced.get.bind
      intro before
      apply (answerSecond_traced _).bind
      intro h₂
      apply (answerFirst_traced _).bind
      intro h₁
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

omit [DecidableEq A₂] in
theorem handler_traced (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SigningBase.Domain) : Traced (handler P x₂ y q) := by
  rcases q with q | m
  · exact baseImpl_traced true q
  · exact sign_traced P x₂ y m

/-- State-transformer expression of the concrete source program, used to
compose structural trace invariants. -/
def mainRun (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (y : A₁) : Run (Option (Candidate A₁)) := do
  let x₂ ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let pk := (y, x₂.val • P.second.generator)
  let (m, bs) ← simulateQ (handler P x₂ y) (adv.main pk x₂.val)
  let verified ← simulateQ (baseImpl false) (P.verify pk m bs)
  let s ← get
  pure (select P pk m bs verified s)

theorem mainRun_traced (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) :
    Traced (mainRun P adv y) := by
  unfold mainRun
  apply (privateSample_traced _).bind
  intro x₂
  apply (simulateQ_traced _ (handler_traced P x₂ y) _).bind
  rintro ⟨m, bs⟩
  apply (simulateQ_traced _ (baseImpl_traced false) _).bind
  intro verified
  apply Traced.get.bind
  intro s
  exact Traced.pure _

theorem main_eq_run (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) :
    main P adv y = (fun z => DualCurveSecurity.SecondReduction.Output.mk z.1 z.2) <$> (mainRun P adv y).run {} := by
  simp [main, mainRun, StateT.run_bind, privateSample, map_bind]

/-- The required whole-program projection: every inner evaluation, repeat,
combiner call and successful programming event appears in the primitive path's
administrative log, in exactly the same order as the managed fixing trace. -/
theorem main_trace (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (out : Output A₁) (log : QueryLog FocusSpec)
    (h : (out, log) ∈ support (main P adv y).withQueryLog) :
    out.state.trace = projectLog log := by
  rw [main_eq_run, logged_map, support_map] at h
  obtain ⟨z, hz, h⟩ := h
  cases h
  simpa only [List.nil_append, id_eq] using mainRun_traced P adv y {} z hz

theorem main_path_trace (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁)
    (path : PFunctor.FreeM.Path (main P adv y)) :
    (PFunctor.FreeM.output (main P adv y) path).state.trace =
      projectLog (PFunctor.FreeM.Path.trace (main P adv y) path).toList := by
  apply main_trace P adv y
  exact replayPathResult_mem_support_replayFirstRun (main P adv y) path
    (mem_support_replayFirstPath _ _)

/-- The rich residue fork retains one actual occurrence, the common prefix,
and a residue difference before any extraction step. -/
theorem fork_common_prefix (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) (left right : Output A₁)
    (hs : some (left, right) ∈ support (fork P adv qb y)) :
    ∃ (n : Fin (qb+1))
      (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor)
        (.inr (.inr ())) (main P adv y) n)
      (a b : occ.Completion),
      left = PFunctor.FreeM.output (main P adv y) a.path ∧
      right = PFunctor.FreeM.output (main P adv y) b.path ∧
      selector qb left = some n ∧ selector qb right = some n ∧
      RealEnvelope.reduce₁ a.answer ≠ RealEnvelope.reduce₁ b.answer ∧
      ∀ k, k < (projectLog occ.before.toList).length →
        left.state.trace[k]? = right.state.trace[k]? := by
  rw [fork, support_map] at hs
  obtain ⟨r, hr, he⟩ := hs
  cases r with
  | none => cases he
  | some w =>
    have hout := Option.some.inj he
    have hl : left = PFunctor.FreeM.output (main P adv y) w.view.first.path :=
      (congrArg Prod.fst hout).symm
    have hright : right = PFunctor.FreeM.output (main P adv y) w.view.second.path :=
      (congrArg Prod.snd hout).symm
    obtain ⟨hw, hres⟩ := richFork_success P adv qb y w hr
    have hsuccess := contextForkWitness_success (main P adv y) (fun _ => qb)
      (.inr (.inr ())) (selector qb) hw
    refine ⟨w.label, w.view.occurrence, w.view.first, w.view.second,
      hl, hright, hl ▸ hsuccess.2.2.1, hright ▸ hsuccess.2.2.2, hres, ?_⟩
    intro k hk
    rw [hl, hright, main_path_trace, main_path_trace]
    exact completion_prefix_eq w.view.occurrence w.view.first w.view.second k hk

end DualCurveSecurity.FirstReduction
