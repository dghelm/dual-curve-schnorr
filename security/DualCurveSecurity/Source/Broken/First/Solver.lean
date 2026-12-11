module

public import DualCurveSecurity.Source.Broken.Fork
public import DualCurveSecurity.Source.Reduction.First.Budget

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Broken.First
open DCS OracleSpec OracleComp ENNReal Reduction
open DualCurveSecurity.Broken (resolve relative_eq_resolved ordinary serviceQuery forkOutputs_raw forkOutputs_residue)
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Instantiate the open session with the same setup, signing handler and final
verification as the merged first-component companion solver. -/
def session (P : Parameters A₁ A₂) (y : A₁) :
    Session FocusSpec A₁ A₂ .first (Nonzero F₂) State (Output A₁) where
  setup := liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  publicInput x := ((y, x.val • P.second.generator), x.val)
  handler x := Reduction.First.handler P x y
  initial := {}
  finish _ := Reduction.First.finish P y

variable (P : Parameters A₁ A₂) (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)

/-- Forward each companion-DL request on both executions of the fork. -/
def solver (qb : Nat) (y : A₁) : OracleComp (unifSpec + DLSpec A₁ A₂ .first) F₁ :=
  (session P y).solve adv (.inr (.inr ())) qb (selector qb)
    (fun a b => decide (RealEnvelope.reduce₁ a ≠ RealEnvelope.reduce₁ b)) primitiveImpl extractFirst

/-- Resolve only at the relative experiment boundary; both executions use
the same focused-answer filter as the companion-game theorem. -/
theorem relative_eq (qb : Nat) :
    Source.relativeDLExperiment P .first (solver P adv qb) =
      P.dlExperiment .first (Reduction.First.solver P (resolvedAdversary P .first adv) qb) := by
  rw [Source.relativeDLExperiment, relative_eq_resolved]
  apply congrArg (P.dlExperiment .first)
  funext y
  rw [solver, Session.resolve_solve, Reduction.First.solver]
  exact congrArg (fun f => extractFirst <$> simulateQ primitiveImpl f)
    (forkOutputs_residue (base := FocusSpec) (.inr (.inr ())) qb (selector qb) RealEnvelope.reduce₁
      (Reduction.First.main P (resolvedAdversary P .first adv) y))

theorem service_budget (qb qO : Nat)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) (y : A₁) :
    IsQueryBoundP (solver P adv qb y) serviceQuery (2*qO) :=
  (session P y).service_budget _ _ _ _ _ _ _ qO hO

theorem draw_budget (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N) (y : A₁) :
    IsQueryBoundP (solver P adv qb y) (ordinary fun _ => True) (2*(8*N+7)) := by
  rw [show 8*N+7 = 1+(N*8+6) by omega]
  apply (session P y).draw_budget _ _ _ _ _ _ _ N 1 8 6 hN
  · have h := nonzero_budget RealEnvelope.n₂ (by decide) ({} : State)
    change IsQueryBoundP ((fun a => (a, ({} : State))) <$> (session P y).setup) _ 1 at h
    exact (isQueryBoundP_map_iff ..).mp h
  · exact fun x q st => Reduction.First.handler_budget P x y q st
  · intro _ r st
    simpa only [session, Reduction.First.finish, bind_pure_comp, isQueryBoundP_map_iff] using
      Reduction.First.verify_budget P (y, r.1) r.2.1 r.2.2 st
  · exact primitive_budget

end DualCurveSecurity.Source.Broken.First
