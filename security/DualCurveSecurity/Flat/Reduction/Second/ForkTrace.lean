module

public import DualCurveSecurity.Flat.Reduction.Second.SelectedWitness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
attribute [local implicit_reducible] PFunctor.Idx

theorem fork_common_occurrence (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) (left right : Output A₂)
    (hs : some (left, right) ∈ support (fork P adv qb y)) :
    ∃ (n : Fin (qb + 1))
      (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor)
        (.inr (.inr ())) (main P adv y) n)
      (a b : occ.Completion),
      left = PFunctor.FreeM.output (main P adv y) a.path ∧
      right = PFunctor.FreeM.output (main P adv y) b.path ∧
      selector qb left = some n ∧ selector qb right = some n ∧
      a.answer ≠ b.answer := by
  obtain ⟨path, n, located, second, _, hc₁, _, hne, hc₂, hl, hr⟩ :=
    contextFork_success (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb) hs
  have hl' : left = PFunctor.FreeM.output (main P adv y) located.completion.path := by
    simpa only [located.path_eq] using hl
  exact ⟨n,located.occurrence,located.completion,second,hl',hr,
    hl ▸ hc₁,hr ▸ hc₂,hne⟩

end DualCurveSecurity.Flat.Reduction.Second
