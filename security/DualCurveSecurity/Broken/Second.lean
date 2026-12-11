module

public import DualCurveSecurity.Broken.Source
public import DualCurveSecurity.Companion.Second.Corollaries

/-! C₂ forwards logarithms in the companion secp256k1 group. Signing uses the
honest pair, and final verification uses the adversary's chosen companion point. -/

@[expose] public section
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
namespace DualCurveSecurity.Broken.Second
open DCS OracleSpec OracleComp Managed SecondReduction

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def main (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) : OracleComp (FocusSpec + DLSpec A₁ A₂ .second) (Output A₂) :=
  source (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) : OracleComp FocusSpec (Nonzero F₁))
    (fun x => handler P x y) (fun x => adv.main (x.val • P.first.generator, y) x.val) {}
    fun x (other, m, bs) s => do
      let (verified, t) ← (simulateQ (baseImpl false) (P.verify (other, y) m bs)).run s
      pure ⟨Companion.Second.select P (other, y) m bs
        (verified && (decide (other ≠ x.val • P.first.generator) || !t.signed.contains m)) t, t⟩

def solver (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) : OracleComp (unifSpec + DLSpec A₁ A₂ .second) F₂ :=
  extract <$> simulateQ (forwardPrimitives primitiveImpl)
    (forkOutputs (.inl (.inr (.inr ()))) qb (selector qb) (fun _ _ => true) (main P adv y))

theorem resolve_main (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) : resolve (P.companionLog .second) (main P adv y) =
      Companion.Second.main P (resolvedAdversary P .second adv) y := by
  rw [main, resolve_source]
  rfl

theorem resolve_solver (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) : resolve (P.companionLog .second) (solver P adv qb y) =
      Companion.Second.solver P (resolvedAdversary P .second adv) qb y := by
  rw [solver, resolve_map, resolve_primitives, resolve_forkOutputs, resolve_main]
  exact congrArg (fun f => extract <$> simulateQ primitiveImpl f)
    (forkOutputs_raw (base := FocusSpec) (.inr (.inr ())) qb (selector qb)
      (Companion.Second.main P (resolvedAdversary P .second adv) y))

theorem relative_experiment (P : Suite A₁ A₂)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) :
    P.relativeDLExperiment .second (solver P adv qb) =
      P.dlExperiment .second (Companion.Second.solver P (resolvedAdversary P .second adv) qb) := by
  rw [relative_eq_resolved]
  exact congrArg (P.dlExperiment .second) (funext (resolve_solver P adv qb))

theorem service_budget (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb qO : Nat) (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) (y : A₂) :
    IsQueryBoundP (solver P adv qb y) serviceQuery (2 * qO) := by
  rw [solver, isQueryBoundP_map_iff, two_mul]
  apply primitive_service_budget
  apply forkOutputs_budget
  exact source_service_budget _ _ _ _ _ qO (fun k => hO _ _)

theorem draw_budget (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb N : Nat) (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) (y : A₂) :
    IsQueryBoundP (solver P adv qb y) (ordinary fun _ => True) (2 * (7 * N + 6)) := by
  rw [solver, isQueryBoundP_map_iff, two_mul]
  apply primitive_draw_budget primitiveImpl primitive_budget
  apply forkOutputs_budget
  unfold main
  apply source_draw_budget _ _ _ _ _ N (fun x => hN _ _)
  · have hn := nonzero_budget RealEnvelope.n₁ (by decide) ({} : Managed.State)
    change IsQueryBoundP ((fun a => (a, ({} : Managed.State))) <$>
      (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) : OracleComp FocusSpec _)) _ 1 at hn
    exact (isQueryBoundP_map_iff ..).mp hn
  · exact fun x q st => handler_budget P x y q st
  · rintro x ⟨other, m, bs⟩ st
    simpa only [bind_pure_comp, isQueryBoundP_map_iff] using verify_budget P (other, y) m bs st

end DualCurveSecurity.Broken.Second
