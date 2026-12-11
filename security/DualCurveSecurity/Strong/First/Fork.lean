module

public import DualCurveSecurity.Companion.First.Certified

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Strong.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]
attribute [local implicit_reducible] PFunctor.Idx

noncomputable def acceptance (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁) : ℝ≥0∞ :=
  Pr{let out ← main P adv y}[(selector qb out).isSome]

/-- The merged Lemma F supplies the first-residue penalty. Actual source
reachability is a separate structural theorem, discharged before the solver bound. -/

theorem fork_probability (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁)
    (hr : PathCfReachable (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)) :
    acceptance P adv qb y * (acceptance P adv qb y / (qb + 1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let r ← fork P adv qb y}[r.isSome] := by
  have h := ResidueFork.le_prEvent_secp256k1_residueFork (main P adv y) (fun _ => qb)
    (.inr (.inr ())) (selector qb) (Equiv.refl Challenge) hr
  have hφ : RealEnvelope.reduce₁ ∘ Equiv.refl Challenge = RealEnvelope.reduce₁ := rfl
  rw [hφ] at h
  simpa only [acceptance, fork, richFork, prEvent_map, Option.isSome_map] using h


theorem richFork_success (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁)
    (w : ContextForkWitness (main P adv y) (fun _ => qb) (.inr (.inr ())))
    (hw : some w ∈ support (richFork P adv qb y)) :
    some w ∈ support (contextForkWitness (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)) ∧
      RealEnvelope.reduce₁ w.view.firstAnswer ≠ RealEnvelope.reduce₁ w.view.secondAnswer := by
  rw [richFork, ResidueFork.residueFork, support_map] at hw
  obtain ⟨r, hr, he⟩ := hw
  obtain ⟨rfl, hp⟩ := Option.filter_eq_some_iff.mp he
  exact ⟨hr, of_decide_eq_true hp⟩

/-- The residue filter and output erasure consume no additional oracle query. -/

theorem fork_query_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) (y : A₁)
    (charged : FocusSpec.Domain → Prop) [DecidablePred charged] (N : Nat)
    (hN : IsQueryBoundP (main P adv y) charged N) :
    IsQueryBoundP (fork P adv qb y) charged (N+N) := by
  have h := isQueryBoundP_contextFork charged (main P adv y) (fun _ => qb)
    (.inr (.inr ())) (selector qb) N hN
  change IsQueryBoundP (Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs <$>
    contextForkWitness (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)) charged (N+N) at h
  rw [isQueryBoundP_map_iff] at h
  simpa only [fork, richFork, ResidueFork.residueFork, isQueryBoundP_map_iff] using h


end DualCurveSecurity.Strong.First
