module

public import DualCurveSecurity.Companion.First.Certified

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Strong.First.ForkExtraction
public import DualCurveSecurity.Strong.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem fork_success_le_solver (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (qb : Nat) (x : Nonzero F₁) :
    Pr{let r ← fork P adv qb (x.val • P.first.generator)}[r.isSome] ≤
      Pr{let s ← solver P adv qb (x.val • P.first.generator)}[s = x.val] := by
  rw [solver, prEvent_map, primitive_prEvent]
  apply prEvent_mono_of_support
  intro result hr hp
  cases result with
  | none => cases hp
  | some pair => exact fork_extract_secret P adv qb x pair.1 pair.2 hr


theorem solver_bound_at_key (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (qb : Nat) (x : Nonzero F₁) :
    acceptance P adv qb (x.val • P.first.generator) *
      (acceptance P adv qb (x.val • P.first.generator) / (qb + 1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let s ← solver P adv qb (x.val • P.first.generator)}[s = x.val] :=
  (source_fork_probability P adv qb _).trans (fork_success_le_solver P adv qb x)


noncomputable def selectionExperiment (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (qb : Nat) : ProbComp Bool := do
  let x ← $ᵗ (Nonzero F₁)
  let out ← simulateQ primitiveImpl (main P adv (x.val • P.first.generator))
  pure (selector qb out).isSome


noncomputable def sourceAcceptance (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (qb : Nat) : ℝ≥0∞ :=
  Pr{let b ← selectionExperiment P adv qb}[b = true]

/-- The ordinary nonzero-instance DL game is won with the contextual-fork
quadratic bound in the concrete simulator's selection probability. No abstract
extractor, reachability premise, or companion hardness assumption is used. This
is T2+T3; Strong.First.Theorem supplies T1 and composes the complete accepted-game bound. -/

theorem solver_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) (qb : Nat) :
    sourceAcceptance P adv qb *
      (sourceAcceptance P adv qb / (qb + 1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv qb)}[b = true] := by
  let : MeasurableSpace (Nonzero F₁) := ⊤
  have ha : sourceAcceptance P adv qb =
      ∫⁻ x : Nonzero F₁, acceptance P adv qb (x.val • P.first.generator) ∂𝒟[$ᵗ (Nonzero F₁)] := by
    simp [sourceAcceptance, selectionExperiment, acceptance, prEvent_bind_of_discrete,
      prEvent_norm, primitive_prEvent]
  have hb : Pr{let b ← P.dlExperiment .first (solver P adv qb)}[b = true] =
      ∫⁻ x : Nonzero F₁, Pr{let s ← solver P adv qb (x.val • P.first.generator)}[s = x.val]
        ∂𝒟[$ᵗ (Nonzero F₁)] := by
    simp [Suite.dlExperiment, prEvent_bind_of_discrete, prEvent_norm]
  rw [ha, hb]
  exact ENNReal.lintegral_mul_div_sub_le Measurable.of_discrete.aemeasurable _ _
    (Filter.Eventually.of_forall (fun x => prEvent_le_one _))
    (Filter.Eventually.of_forall (fun x => solver_bound_at_key P adv qb x))


end DualCurveSecurity.Strong.First
