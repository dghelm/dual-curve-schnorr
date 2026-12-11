module

public import DualCurveSecurity.Games
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-! Resolve a deterministic service in a program that shares its other oracle interface
with the caller. Resolution is used on the experiment side of the reduction. -/

@[expose] public section
namespace DualCurveSecurity.Broken
set_option linter.concreteInstances false
open OracleSpec OracleComp DCS

variable {ι κ α : Type} {base : OracleSpec ι} {service : OracleSpec κ}

/-- Interpret the right-hand queries by their fixed answers and retain every left-hand query. -/
def resolve (answer : (q : κ) → service.Range q)
    (program : OracleComp (base + service) α) : OracleComp base α :=
  simulateQ (base.passthrough + fun q => pure (answer q)) program

theorem resolve_bind {β : Type} (answer : (q : κ) → service.Range q)
    (t : OracleComp (base + service) α) (k : α → OracleComp (base + service) β) :
    resolve answer (t >>= k) = (resolve answer t >>= fun x => resolve answer (k x)) :=
  simulateQ_bind _ _ _

theorem resolve_map {β : Type} (answer : (q : κ) → service.Range q)
    (t : OracleComp (base + service) α) (f : α → β) :
    resolve answer (f <$> t) = f <$> resolve answer t := simulateQ_map _ _ _

/-- Lift a resource predicate from the ordinary interface to the combined one. -/
def ordinary (p : ι → Prop) : ι ⊕ κ → Prop := Sum.elim p (fun _ => False)

instance (p : ι → Prop) [DecidablePred p] : DecidablePred (ordinary (κ := κ) p)
  | .inl q => inferInstanceAs (Decidable (p q))
  | .inr _ => isFalse id

theorem resolve_bound (answer : (q : κ) → service.Range q) (p : ι → Prop) [DecidablePred p]
    {program : OracleComp (base + service) α} {n : Nat}
    (h : IsQueryBoundP program (ordinary p) n) :
    IsQueryBoundP (resolve answer program) p n := by
  apply h.simulateQ_of_step
  · rintro (q | q) hq
    · change IsQueryBoundP (liftM (base.query q) : OracleComp base _) p 1
      simp [isQueryBoundP_query_iff]
    · exact False.elim hq
  · rintro (q | q) hq
    · change IsQueryBoundP (liftM (base.query q) : OracleComp base _) p 0
      change ¬p q at hq
      simp [isQueryBoundP_query_iff, hq]
    · change IsQueryBoundP (pure (answer q) : OracleComp base _) p 0
      simp

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The adversary seen in the game hop to the companion-key experiment. -/
noncomputable def resolvedAdversary (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side :=
  ⟨fun pk x => resolve (P.companionLog side) (adv.main pk x)⟩

theorem broken_eq_companion (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    P.brokenExperiment side adv = P.companionExperiment side (resolvedAdversary P side adv) := rfl

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem relative_eq_resolved (P : Suite A₁ A₂) (side : Survivor)
    (solve : SurvivingPoint A₁ A₂ side →
      OracleComp (unifSpec + DLSpec A₁ A₂ side) (SurvivingScalar side)) :
    P.relativeDLExperiment side solve =
      P.dlExperiment side (fun y => resolve (P.companionLog side) (solve y)) := rfl

end DualCurveSecurity.Broken
