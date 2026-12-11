module

public import DualCurveSecurity.Companion.Second.Certified

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Strong.Second.ForkExtraction
public import DualCurveSecurity.PrimitiveSemantics
public import ToMathlib.MeasureTheory.Integral.Quadratic
public import DualCurveSecurity.Strong.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed ENNReal MeasureTheory


theorem fork_success_le_solver (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (x : Nonzero F₂) :
    Pr{let r ← fork P adv qb (x.val • P.second.generator)}[r.isSome] ≤
      Pr{let s ← solver P adv qb (x.val • P.second.generator)}[s = x.val] := by
  rw [solver, prEvent_map, primitive_prEvent]
  apply prEvent_mono_of_support
  intro result hr hp
  cases result with
  | none => cases hp
  | some pair => exact fork_extract_secret P adv qb x pair.1 pair.2 hr

theorem solver_bound_at_key (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (x : Nonzero F₂) :
    acceptance P adv qb (x.val • P.second.generator) *
      (acceptance P adv qb (x.val • P.second.generator) / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let s ← solver P adv qb (x.val • P.second.generator)}[s = x.val] :=
  (source_fork_probability P adv qb _).trans (fork_success_le_solver P adv qb x)

noncomputable def selectionExperiment (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) : ProbComp Bool := do
  let x ← $ᵗ (Nonzero F₂)
  let out ← simulateQ primitiveImpl (main P adv (x.val • P.second.generator))
  pure (selector qb out).isSome

noncomputable def sourceAcceptance (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) : ℝ≥0∞ :=
  Pr{let b ← selectionExperiment P adv qb}[b = true]

/-- The ordinary nonzero-instance DL game is won with the contextual-fork
quadratic bound in the concrete simulator's selection probability. No abstract
extractor, reachability premise, or companion hardness assumption is used. This
is T2+T3; Strong.Second.Theorem supplies the accepted K-game T1 bridge. -/
theorem solver_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) :
    sourceAcceptance P adv qb *
      (sourceAcceptance P adv qb / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := by
  let : MeasurableSpace (Nonzero F₂) := ⊤
  have ha : sourceAcceptance P adv qb =
      ∫⁻ x : Nonzero F₂, acceptance P adv qb (x.val • P.second.generator) ∂𝒟[$ᵗ (Nonzero F₂)] := by
    simp [sourceAcceptance, selectionExperiment, acceptance, prEvent_bind_of_discrete,
      prEvent_norm, primitive_prEvent]
  have hb : Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] =
      ∫⁻ x : Nonzero F₂, Pr{let s ← solver P adv qb (x.val • P.second.generator)}[s = x.val]
        ∂𝒟[$ᵗ (Nonzero F₂)] := by
    simp [Suite.dlExperiment, prEvent_bind_of_discrete, prEvent_norm]
  rw [ha, hb]
  exact ENNReal.lintegral_mul_div_sub_le Measurable.of_discrete.aemeasurable _ _
    (Filter.Eventually.of_forall (fun x => prEvent_le_one _))
    (Filter.Eventually.of_forall (fun x => solver_bound_at_key P adv qb x))


end DualCurveSecurity.Strong.Second
