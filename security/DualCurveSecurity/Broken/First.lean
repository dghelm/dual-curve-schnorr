module

public import DualCurveSecurity.Broken.Source
public import DualCurveSecurity.Companion.First.Corollaries

/-! C₁ forwards logarithms in the companion P-521 group. Signing uses the
honest pair, and final verification uses the adversary's chosen companion point. -/

@[expose] public section
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
namespace DualCurveSecurity.Broken.First
open DCS OracleSpec OracleComp FirstManaged FirstReduction

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def main (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) : OracleComp (FocusSpec + DLSpec A₁ A₂ .first) (Output A₁) :=
  source (liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide)) : OracleComp FocusSpec (Nonzero F₂))
    (fun x => handler P x y) (fun x => adv.main (y, x.val • P.second.generator) x.val) {}
    fun x (other, m, bs) s => do
      let (verified, t) ← (simulateQ (baseImpl false) (P.verify (y, other) m bs)).run s
      pure ⟨Companion.First.select P (y, other) m bs
        (verified && (decide (other ≠ x.val • P.second.generator) || !t.signed.contains m)) t, t⟩

def solver (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) : OracleComp (unifSpec + DLSpec A₁ A₂ .first) F₁ :=
  extract <$> simulateQ (forwardPrimitives primitiveImpl)
    (forkOutputs (.inl (.inr (.inr ()))) qb (selector qb)
      (fun a b => decide (RealEnvelope.reduce₁ a ≠ RealEnvelope.reduce₁ b)) (main P adv y))

theorem resolve_main (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) : resolve (P.companionLog .first) (main P adv y) =
      Companion.First.main P (resolvedAdversary P .first adv) y := by
  rw [main, resolve_source]
  rfl

theorem resolve_solver (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) : resolve (P.companionLog .first) (solver P adv qb y) =
      Companion.First.solver P (resolvedAdversary P .first adv) qb y := by
  rw [solver, resolve_map, resolve_primitives, resolve_forkOutputs, resolve_main]
  exact congrArg (fun f => extract <$> simulateQ primitiveImpl f)
    (forkOutputs_residue (base := FocusSpec) (.inr (.inr ())) qb (selector qb) RealEnvelope.reduce₁
      (Companion.First.main P (resolvedAdversary P .first adv) y))

theorem relative_experiment (P : Suite A₁ A₂)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) :
    P.relativeDLExperiment .first (solver P adv qb) =
      P.dlExperiment .first (Companion.First.solver P (resolvedAdversary P .first adv) qb) := by
  rw [relative_eq_resolved]
  exact congrArg (P.dlExperiment .first) (funext (resolve_solver P adv qb))

theorem service_budget (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb qO : Nat) (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) (y : A₁) :
    IsQueryBoundP (solver P adv qb y) serviceQuery (2 * qO) := by
  rw [solver, isQueryBoundP_map_iff, two_mul]
  apply primitive_service_budget
  apply forkOutputs_budget
  exact source_service_budget _ _ _ _ _ qO (fun k => hO _ _)

theorem draw_budget (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb N : Nat) (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) (y : A₁) :
    IsQueryBoundP (solver P adv qb y) (ordinary fun _ => True) (2 * (7 * N + 6)) := by
  rw [solver, isQueryBoundP_map_iff, two_mul]
  apply primitive_draw_budget primitiveImpl primitive_budget
  apply forkOutputs_budget
  unfold main
  apply source_draw_budget _ _ _ _ _ N (fun x => hN _ _)
  · have hn := nonzero_budget RealEnvelope.n₂ (by decide) ({} : FirstManaged.State)
    change IsQueryBoundP ((fun a => (a, ({} : FirstManaged.State))) <$>
      (liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide)) : OracleComp FocusSpec _)) _ 1 at hn
    exact (isQueryBoundP_map_iff ..).mp hn
  · exact fun x q st => handler_budget P x y q st
  · rintro x ⟨other, m, bs⟩ st
    simpa only [bind_pure_comp, isQueryBoundP_map_iff] using verify_budget P (y, other) m bs st

end DualCurveSecurity.Broken.First
