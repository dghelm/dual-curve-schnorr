module

public import DualCurveSecurity.Source.Broken.Games
public import DualCurveSecurity.Broken.Source

/-! Forward the companion-DL service through a VSRC signing session and its fork.
The ordinary handler has access to the single hash of `Source.SigningBase`.
Setup, final verification and extraction cannot issue a service call. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Broken
open DCS OracleComp OracleSpec
open DualCurveSecurity.Broken hiding resolvedAdversary broken_eq_companion

variable {A₁ A₂ : Type} {side : Survivor}
variable {ι key state out : Type} {base : OracleSpec ι}

/-- The ordinary pieces of one run, for a fixed surviving public point. The caller
supplies the selector and extractor separately, so EUF and SUF can use the same run. -/
structure Session (base : OracleSpec ι) (A₁ A₂ : Type) (side : Survivor)
    (key state out : Type) where
  setup : OracleComp base key
  publicInput : key → (A₁ × A₂) × CompanionScalar side
  handler : key → QueryImpl Source.SigningBase (StateT state (OracleComp base))
  initial : state
  finish : key → (CompanionPoint A₁ A₂ side × Message × Envelope) → state → OracleComp base out

variable (s : Session base A₁ A₂ side key state out)
variable (adv : Source.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side)

def Session.run : OracleComp (base + DLSpec A₁ A₂ side) out :=
  source s.setup s.handler (fun k => adv.main (s.publicInput k).1 (s.publicInput k).2)
    s.initial s.finish

/-- Ordinary companion session used on the interpreted side of the game hop. -/
def Session.runCompanion (a : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    OracleComp base out := do
  let k ← s.setup
  let (result, st) ← (simulateQ (s.handler k) (a.main (s.publicInput k).1 (s.publicInput k).2)).run s.initial
  s.finish k result st

variable [DecidableEq ι] [∀ q, DecidableEq (base.Range q)]
variable [DecidableEq (CompanionPoint A₁ A₂ side)] [DecidableEq (CompanionScalar side)]
variable (focus : ι) (slots : Nat) (select : out → Option (Fin (slots+1)))
variable (keep : base.Range focus → base.Range focus → Bool)
variable (impl : QueryImpl base ProbComp) (extract : Option (out × out) → SurvivingScalar side)

/-- Each run issues the adversary's DL queries to the solver's own oracle.
The filter sees both actual focused answers before projecting the two outputs. -/
def Session.solve : OracleComp (unifSpec + DLSpec A₁ A₂ side) (SurvivingScalar side) :=
  extract <$> simulateQ (forwardPrimitives impl)
    (forkOutputs (.inl focus) slots select keep (s.run adv))

section Interpretation
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable [AddCommGroup A₁] [AddCommGroup A₂] [Module F₁ A₁] [Module F₂ A₂]
variable (P : Parameters A₁ A₂)

omit [DecidableEq ι] [∀ q, DecidableEq (base.Range q)]
  [DecidableEq (CompanionPoint A₁ A₂ side)] [DecidableEq (CompanionScalar side)] in
theorem Session.resolve_run : resolve (P.companionLog side) (s.run adv) =
    s.runCompanion (resolvedAdversary P side adv) := resolve_source ..

theorem Session.resolve_solve :
    resolve (P.companionLog side) (s.solve adv focus slots select keep impl extract) =
      extract <$> simulateQ impl (forkOutputs focus slots select keep
        (s.runCompanion (resolvedAdversary P side adv))) := by
  rw [solve, resolve_map, resolve_primitives, resolve_forkOutputs, resolve_run]

/-- Interpret the forwarded service at the relative-DL experiment boundary.
The choice of session can depend on the surviving public instance. -/
theorem relative_experiment (sessions : SurvivingPoint A₁ A₂ side → Session base A₁ A₂ side key state out) :
    Source.relativeDLExperiment P side
        (fun y => (sessions y).solve adv focus slots select keep impl extract) =
      P.dlExperiment side (fun y => extract <$> simulateQ impl (forkOutputs focus slots select keep
        ((sessions y).runCompanion (resolvedAdversary P side adv)))) := by
  rw [Source.relativeDLExperiment, relative_eq_resolved]
  exact congrArg (P.dlExperiment side) (funext fun y => (sessions y).resolve_solve ..)

end Interpretation

theorem Session.service_budget (qO : Nat)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    IsQueryBoundP (s.solve adv focus slots select keep impl extract) serviceQuery (2 * qO) := by
  rw [solve, isQueryBoundP_map_iff, two_mul]
  apply primitive_service_budget
  apply forkOutputs_budget
  exact source_service_budget _ _ _ _ _ _ (fun k => hO _ _)

/-- An ordinary-query bound on the adversary suffices for primitive-draw
accounting. Forwarded DL calls contribute zero even when the adversary issues
them between ordinary queries. The concrete handler supplies its per-step cost. -/
theorem Session.draw_budget (N setupCost stepCost finishCost : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary fun _ => True) N)
    (hsetup : IsQueryBoundP s.setup (fun _ => True) setupCost)
    (hstep : ∀ k q st, IsQueryBoundP ((s.handler k q).run st) (fun _ => True) stepCost)
    (hfinish : ∀ k a st, IsQueryBoundP (s.finish k a st) (fun _ => True) finishCost)
    (himpl : ∀ q, IsQueryBoundP (impl q) (fun _ => True) 1) :
    IsQueryBoundP (s.solve adv focus slots select keep impl extract) (ordinary fun _ => True)
      (2 * (setupCost + (N * stepCost + finishCost))) := by
  rw [solve, isQueryBoundP_map_iff, two_mul]
  apply primitive_draw_budget impl himpl
  apply forkOutputs_budget
  unfold run source
  apply isQueryBoundP_bind (embed_budget _ _ hsetup)
  intro k _
  apply isQueryBoundP_bind (n := N * stepCost)
  · apply (hN (s.publicInput k).1 (s.publicInput k).2).simulateQ_run_of_step_le
    · rintro (q|q) hq st
      · exact embed_budget _ _ (hstep k q st)
      · exact False.elim hq
    · rintro (q|q) hq st
      · exact False.elim (hq trivial)
      · change IsQueryBoundP ((fun a => (a,st)) <$>
          (liftM ((base + DLSpec A₁ A₂ side).query (.inr q)) :
            OracleComp (base + DLSpec A₁ A₂ side) _)) _ 0
        rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ 0).2 False.elim
  · exact fun z _ => embed_budget _ _ (hfinish k z.1 z.2)

end DualCurveSecurity.Source.Broken
