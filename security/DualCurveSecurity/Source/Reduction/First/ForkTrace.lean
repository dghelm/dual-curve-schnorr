module

public import DualCurveSecurity.Source.Reduction.First.SelectedWitness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
attribute [local implicit_reducible] PFunctor.Idx

theorem richFork_success (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁)
    (w : ContextForkWitness (main P adv y) (fun _ => qb) (.inr (.inr ())))
    (hw : some w ∈ support (richFork P adv qb y)) :
    some w ∈ support (contextForkWitness (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)) ∧
      RealEnvelope.reduce₁ w.view.firstAnswer ≠ RealEnvelope.reduce₁ w.view.secondAnswer := by
  rw [richFork, ResidueFork.residueFork, support_map] at hw
  obtain ⟨r, hr, he⟩ := hw
  obtain ⟨rfl, hp⟩ := Option.filter_eq_some_iff.mp he
  exact ⟨hr, of_decide_eq_true hp⟩

theorem fork_common_prefix (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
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
      ∀ k, k < (projectLog .first occ.before.toList).length →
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



end DualCurveSecurity.Source.Reduction.First
