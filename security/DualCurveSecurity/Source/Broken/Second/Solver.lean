module

public import DualCurveSecurity.Source.Broken.Fork
public import DualCurveSecurity.Source.Reduction.Second.Budget

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Broken.Second
open DCS OracleSpec OracleComp ENNReal Reduction
open DualCurveSecurity.Broken (resolve relative_eq_resolved ordinary serviceQuery forkOutputs_raw forkOutputs_residue)
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Instantiate the open session with the same setup, signing handler and final
verification as the merged second-component companion solver. -/
def session (P : Parameters A₁ A₂) (y : A₂) :
    Session FocusSpec A₁ A₂ .second (Nonzero F₁) State (Output A₂) where
  setup := liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  publicInput x := ((x.val • P.first.generator, y), x.val)
  handler x := Reduction.Second.handler P x y
  initial := {}
  finish _ := Reduction.Second.finish P y

variable (P : Parameters A₁ A₂) (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)

/-- Forward each companion-DL request on both executions of the fork. -/
def solver (qb : Nat) (y : A₂) : OracleComp (unifSpec + DLSpec A₁ A₂ .second) F₂ :=
  (session P y).solve adv (.inr (.inr ())) qb (selector qb)
    (fun _ _ => true) primitiveImpl extractSecond

/-- Resolve only at the relative experiment boundary; both executions use
the same focused-answer filter as the companion-game theorem. -/
theorem relative_eq (qb : Nat) :
    Source.relativeDLExperiment P .second (solver P adv qb) =
      P.dlExperiment .second (Reduction.Second.solver P (resolvedAdversary P .second adv) qb) := by
  rw [Source.relativeDLExperiment, relative_eq_resolved]
  apply congrArg (P.dlExperiment .second)
  funext y
  rw [solver, Session.resolve_solve, Reduction.Second.solver]
  exact congrArg (fun f => extractSecond <$> simulateQ primitiveImpl f)
    (forkOutputs_raw (base := FocusSpec) (.inr (.inr ())) qb (selector qb)
      (Reduction.Second.main P (resolvedAdversary P .second adv) y))

theorem service_budget (qb qO : Nat)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) (y : A₂) :
    IsQueryBoundP (solver P adv qb y) serviceQuery (2*qO) :=
  (session P y).service_budget _ _ _ _ _ _ _ qO hO

theorem draw_budget (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N) (y : A₂) :
    IsQueryBoundP (solver P adv qb y) (ordinary fun _ => True) (2*(8*N+7)) := by
  rw [show 8*N+7 = 1+(N*8+6) by omega]
  apply (session P y).draw_budget _ _ _ _ _ _ _ N 1 8 6 hN
  · have h := nonzero_budget RealEnvelope.n₁ (by decide) ({} : State)
    change IsQueryBoundP ((fun a => (a, ({} : State))) <$> (session P y).setup) _ 1 at h
    exact (isQueryBoundP_map_iff ..).mp h
  · exact fun x q st => Reduction.Second.handler_budget P x y q st
  · intro _ r st
    simpa only [session, Reduction.Second.finish, bind_pure_comp, isQueryBoundP_map_iff] using
      Reduction.Second.verify_budget P (r.1, y) r.2.1 r.2.2 st
  · exact primitive_budget

end DualCurveSecurity.Source.Broken.Second
