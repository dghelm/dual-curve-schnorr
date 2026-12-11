module

public import DualCurveSecurity.Strong.BrokenSecond
public import DualCurveSecurity.OrderPrimality

/-! SUF-B₂ in the accepted broken-companion game, relative to the companion-DL oracle. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.BrokenSecond
open DualCurveSecurity.Broken
open DCS OracleSpec OracleComp SecondReduction Managed ENNReal

section

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
theorem strong_broken_eq_companion (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Strong.brokenExperiment P side adv = Strong.companionExperiment P side (resolvedAdversary P side adv) := rfl

variable (P : Suite A₁ A₂) (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second)

noncomputable def selectionExperiment (qb : Nat) : ProbComp Bool := do
  let x ← $ᵗ (Nonzero F₂)
  let out ← resolve (P.companionLog .second) (simulateQ (forwardPrimitives primitiveImpl)
    (main P adv (x.val • P.second.generator)))
  pure (selector qb out).isSome

/-- Probability of selecting an occurrence with the service interpreted by the experiment. -/
noncomputable def sourceAcceptance (qb : Nat) : ℝ≥0∞ :=
  Pr{let b ← selectionExperiment P adv qb}[b = true]

theorem sourceAcceptance_eq (qb : Nat) : sourceAcceptance P adv qb =
    Strong.Second.sourceAcceptance P (resolvedAdversary P .second adv) qb := by
  have step (x : Nonzero F₂) := resolve_main P adv (x.val • P.second.generator)
  simp only [sourceAcceptance, selectionExperiment, Strong.Second.sourceAcceptance,
    Strong.Second.selectionExperiment, resolve_primitives, step]

/-- T1 for the accepted broken-companion game. -/
theorem broken_le_selection (qa₁ qa₂ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary FirstReduction.firstQuery) qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) (hslots : qaC ≤ qb + 1) :
    Suite.advantage (Strong.brokenExperiment P .second adv) ≤ sourceAcceptance P adv qb + errorStrong₂ qa₁ qa₂ qaC qs := by
  rw [strong_broken_eq_companion, sourceAcceptance_eq]
  exact Strong.Second.companion_le_selection P _ qa₁ qa₂ qaC qs qb
    (fun pk x => resolve_bound _ _ (ha₁ pk x))
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x)) hslots

/-- T2+T3 for the actual solver with a companion-DL query interface. -/
theorem solver_bound (qb : Nat) :
    sourceAcceptance P adv qb * (sourceAcceptance P adv qb / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv qb)}[b = true] := by
  rw [sourceAcceptance_eq, relative_experiment]
  exact Strong.Second.solver_bound P _ qb

theorem theorem_suf_B₂ (qa₁ qa₂ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary FirstReduction.firstQuery) qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) (hslots : qaC ≤ qb + 1) :
    let a := Suite.advantage (Strong.brokenExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    a * (a / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv qb)}[b = true] := by
  rw [strong_broken_eq_companion, relative_experiment]
  exact Strong.Second.theorem_suf_K₂ P _ qa₁ qa₂ qaC qs qb
    (fun pk x => resolve_bound _ _ (ha₁ pk x))
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x)) hslots

theorem theorem_suf_B₂_queries (qa₁ qa₂ qaC qs : Nat) (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary FirstReduction.firstQuery) qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) :
    let a := Suite.advantage (Strong.brokenExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv (qaC - 1))}[b = true] := by
  rw [strong_broken_eq_companion, relative_experiment]
  exact Strong.Second.theorem_suf_K₂_queries P _ qa₁ qa₂ qaC qs hpos
    (fun pk x => resolve_bound _ _ (ha₁ pk x))
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_suf_B₂_zero_queries (qa₁ qa₂ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary FirstReduction.firstQuery) qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) :
    Suite.advantage (Strong.brokenExperiment P .second adv) ≤ errorStrong₂ qa₁ qa₂ 0 qs := by
  rw [strong_broken_eq_companion]
  exact Strong.Second.theorem_suf_K₂_zero_queries P _ qa₁ qa₂ qs
    (fun pk x => resolve_bound _ _ (ha₁ pk x))
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_suf_B₂_with_budget (qa₁ qa₂ qaC qs N qO : Nat) (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary FirstReduction.firstQuery) qa₁)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Suite.advantage (Strong.brokenExperiment P .second adv) - errorStrong₂ qa₁ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv (qaC - 1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (ordinary fun _ => True) (2 * (7 * N + 6)) ∧
        IsQueryBoundP (solver P adv (qaC - 1) y) serviceQuery (2 * qO) :=
  ⟨theorem_suf_B₂_queries P adv qa₁ qa₂ qaC qs hpos ha₁ ha₂ haC hs,
    fun y => ⟨draw_budget P adv _ N hN y, service_budget P adv _ qO hO y⟩⟩

end

open OrderPrimality

theorem theorem_suf_B₂_queries_certified :
    type_of% (@theorem_suf_B₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₂_zero_queries_certified :
    type_of% (@theorem_suf_B₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_suf_B₂_with_budget_certified :
    type_of% (@theorem_suf_B₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_suf_B₂_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Strong.BrokenSecond
