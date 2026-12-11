module

public import DualCurveSecurity.Flat.Broken.Fork
public import DualCurveSecurity.Flat.Reduction.Second.Budget

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Broken.Second
open DCS OracleSpec OracleComp ENNReal Reduction
open DualCurveSecurity.Broken (ordinary serviceQuery forkOutputs_raw forkOutputs_residue)
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Instantiate the open session with the same setup, signing handler and final
verification as the flat second-component companion solver. -/
def session (P : Parameters A₁ A₂) (y : A₂) :
    Session FocusSpec A₁ A₂ .second (Nonzero F₁) State (Output A₂) where
  setup := liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  publicInput x := ((x.val • P.first.generator, y), x.val)
  handler x := Reduction.Second.handler P x y
  initial := {}
  finish _ := Reduction.Second.finish P y

variable (P : Parameters A₁ A₂) (adv : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)

/-- Forward each companion-DL request on both executions of the fork. -/
def solver (qb : Nat) : A₂ → OracleComp (unifSpec + DLSpec A₁ A₂ .second) F₂ :=
  Broken.solver (session P) adv (.inr (.inr ())) qb (selector qb)
    (fun _ _ => true) primitiveImpl extractSecond

/-- Resolve only at the relative experiment boundary; both executions use
the same focused-answer filter as the companion-game theorem. -/
theorem relative_eq (qb : Nat) :
    Flat.relativeDLExperiment P .second (solver P adv qb) =
      P.dlExperiment .second (Reduction.Second.solver P (resolvedAdversary P .second adv) qb) := by
  rw [solver, Broken.relative_eq]
  apply congrArg (P.dlExperiment .second)
  funext y
  exact congrArg (fun f => extractSecond <$> simulateQ primitiveImpl f)
    (forkOutputs_raw (base := FocusSpec) (.inr (.inr ())) qb (selector qb)
      (Reduction.Second.main P (resolvedAdversary P .second adv) y))

theorem service_budget (qb qO : Nat)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) (y : A₂) :
    IsQueryBoundP (solver P adv qb y) serviceQuery (2*qO) := by
  unfold solver
  apply Broken.service_budget
  exact hO

theorem draw_budget (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N) (y : A₂) :
    IsQueryBoundP (solver P adv qb y) (ordinary fun _ => True) (2*(4*N+3)) := by
  rw [show 4*N+3 = 1+(N*4+2) by omega]
  apply Broken.draw_budget (session P) adv _ _ _ _ _ _ N 1 4 2 hN y
  · have h := nonzero_budget RealEnvelope.n₁ (by decide) ({} : State)
    change IsQueryBoundP ((fun a => (a, ({} : State))) <$> (session P y).setup) _ 1 at h
    exact (isQueryBoundP_map_iff ..).mp h
  · exact fun x q st => Reduction.Second.handler_budget P x y q st
  · intro _ r st
    simpa only [session, Reduction.Second.finish, bind_pure_comp, isQueryBoundP_map_iff] using
      Reduction.Second.verify_budget P (r.1, y) r.2.1 r.2.2 st
  · exact primitive_budget

end DualCurveSecurity.Flat.Broken.Second
