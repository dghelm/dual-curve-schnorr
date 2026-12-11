module

public import DualCurveSecurity.Flat.Broken.Games
public import DualCurveSecurity.Source.Broken.Fork

/-! The flat and source variants use the same request and result types. Reuse the
fork interpreter by passing the unchanged adversary program. The caller supplies
the setup, ordinary handler and final verifier for the flat signing session. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Broken
open DCS OracleComp OracleSpec
open DualCurveSecurity.Broken (ordinary serviceQuery forkOutputs)

variable {A₁ A₂ : Type} {side : Survivor} {ι key state out : Type} {base : OracleSpec ι}

abbrev Session (base : OracleSpec ι) (A₁ A₂ : Type) (side : Survivor) (key state out : Type) :=
  Source.Broken.Session base A₁ A₂ side key state out

variable (sessions : SurvivingPoint A₁ A₂ side → Session base A₁ A₂ side key state out)
variable (adv : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side)
variable [DecidableEq ι] [∀ q, DecidableEq (base.Range q)]
variable [DecidableEq (CompanionPoint A₁ A₂ side)] [DecidableEq (CompanionScalar side)]
variable (focus : ι) (slots : Nat) (select : out → Option (Fin (slots + 1)))
variable (keep : base.Range focus → base.Range focus → Bool)
variable (impl : QueryImpl base ProbComp) (extract : Option (out × out) → SurvivingScalar side)

/-- Run both fork executions with the companion service exposed to the solver. -/
def solver (y : SurvivingPoint A₁ A₂ side) :
    OracleComp (unifSpec + DLSpec A₁ A₂ side) (SurvivingScalar side) :=
  (sessions y).solve ⟨adv.main⟩ focus slots select keep impl extract

theorem service_budget (qO : Nat)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) (y : SurvivingPoint A₁ A₂ side) :
    IsQueryBoundP (solver sessions adv focus slots select keep impl extract y) serviceQuery (2 * qO) :=
  (sessions y).service_budget ⟨adv.main⟩ _ _ _ _ _ _ qO hO

theorem draw_budget (N setupCost stepCost finishCost : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (y : SurvivingPoint A₁ A₂ side)
    (hsetup : IsQueryBoundP (sessions y).setup (fun _ => True) setupCost)
    (hstep : ∀ k q st, IsQueryBoundP (((sessions y).handler k q).run st) (fun _ => True) stepCost)
    (hfinish : ∀ k a st, IsQueryBoundP ((sessions y).finish k a st) (fun _ => True) finishCost)
    (himpl : ∀ q, IsQueryBoundP (impl q) (fun _ => True) 1) :
    IsQueryBoundP (solver sessions adv focus slots select keep impl extract y) (ordinary fun _ => True)
      (2 * (setupCost + (N * stepCost + finishCost))) :=
  (sessions y).draw_budget ⟨adv.main⟩ _ _ _ _ _ _ N setupCost stepCost finishCost
    hN hsetup hstep hfinish himpl

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable [AddCommGroup A₁] [AddCommGroup A₂] [Module F₁ A₁] [Module F₂ A₂]

/-- Interpreting DL queries at the relative experiment boundary commutes with
the fork, including its selector, answer filter, and extraction. -/
theorem relative_eq (P : Parameters A₁ A₂) :
    Flat.relativeDLExperiment P side (solver sessions adv focus slots select keep impl extract) =
      P.dlExperiment side (fun y => extract <$> simulateQ impl (forkOutputs focus slots select keep
        ((sessions y).runCompanion ⟨(resolvedAdversary P side adv).main⟩))) :=
  Source.Broken.relative_experiment ⟨adv.main⟩ focus slots select keep impl extract P sessions

end DualCurveSecurity.Flat.Broken
