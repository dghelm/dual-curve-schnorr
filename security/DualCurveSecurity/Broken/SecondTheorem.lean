module

public import DualCurveSecurity.Broken.Second
public import DualCurveSecurity.OrderPrimality

/-! Theorem C₂ in the accepted broken-companion game, relative to the companion-DL oracle. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Broken.Second
open DCS OracleSpec OracleComp SecondReduction Managed ENNReal

section

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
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
    Companion.Second.sourceAcceptance P (resolvedAdversary P .second adv) qb := by
  have step (x : Nonzero F₂) := resolve_main P adv (x.val • P.second.generator)
  simp only [sourceAcceptance, selectionExperiment, Companion.Second.sourceAcceptance,
    Companion.Second.selectionExperiment, resolve_primitives, step]

/-- T1 for the accepted broken-companion game. -/
theorem broken_le_selection (qa₂ qaC qs qb : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) (hslots : qaC ≤ qb + 1) :
    Suite.advantage (P.brokenExperiment .second adv) ≤ sourceAcceptance P adv qb + error₂ qa₂ qaC qs := by
  rw [broken_eq_companion, sourceAcceptance_eq]
  exact Companion.Second.companion_le_selection P _ qa₂ qaC qs qb
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x)) hslots

/-- T2+T3 for the actual solver with a companion-DL query interface. -/
theorem solver_bound (qb : Nat) :
    sourceAcceptance P adv qb * (sourceAcceptance P adv qb / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv qb)}[b = true] := by
  rw [sourceAcceptance_eq, relative_experiment]
  exact Companion.Second.solver_bound P _ qb

theorem theorem_C₂ (qa₂ qaC qs qb : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) (hslots : qaC ≤ qb + 1) :
    let a := Suite.advantage (P.brokenExperiment .second adv) - error₂ qa₂ qaC qs
    a * (a / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv qb)}[b = true] := by
  rw [broken_eq_companion, relative_experiment]
  exact Companion.Second.theorem_B₂ P _ qa₂ qaC qs qb
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x)) hslots

theorem theorem_C₂_queries (qa₂ qaC qs : Nat) (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) :
    let a := Suite.advantage (P.brokenExperiment .second adv) - error₂ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv (qaC - 1))}[b = true] := by
  rw [broken_eq_companion, relative_experiment]
  exact Companion.Second.theorem_B₂_queries P _ qa₂ qaC qs hpos
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_C₂_zero_queries (qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs) :
    Suite.advantage (P.brokenExperiment .second adv) ≤ error₂ qa₂ 0 qs := by
  rw [broken_eq_companion]
  exact Companion.Second.theorem_B₂_zero_queries P _ qa₂ qs
    (fun pk x => resolve_bound _ _ (ha₂ pk x)) (fun pk x => resolve_bound _ _ (haC pk x))
    (fun pk x => resolve_bound _ _ (hs pk x))

theorem theorem_C₂_with_budget (qa₂ qaC qs N qO : Nat) (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary secondQuery) qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary combineQuery) qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (ordinary signQuery) qs)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N)
    (hO : ∀ pk x, IsQueryBoundP (adv.main pk x) serviceQuery qO) :
    let a := Suite.advantage (P.brokenExperiment .second adv) - error₂ qa₂ qaC qs
    (a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.relativeDLExperiment .second (solver P adv (qaC - 1))}[b = true]) ∧
      ∀ y, IsQueryBoundP (solver P adv (qaC - 1) y) (ordinary fun _ => True) (2 * (7 * N + 6)) ∧
        IsQueryBoundP (solver P adv (qaC - 1) y) serviceQuery (2 * qO) :=
  ⟨theorem_C₂_queries P adv qa₂ qaC qs hpos ha₂ haC hs,
    fun y => ⟨draw_budget P adv _ N hN y, service_budget P adv _ qO hO y⟩⟩

end

open OrderPrimality

theorem theorem_C₂_queries_certified :
    type_of% (@theorem_C₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂_queries factPrimeN₁ factPrimeN₂

theorem theorem_C₂_zero_queries_certified :
    type_of% (@theorem_C₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂_zero_queries factPrimeN₁ factPrimeN₂

theorem theorem_C₂_with_budget_certified :
    type_of% (@theorem_C₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_C₂_with_budget factPrimeN₁ factPrimeN₂

end DualCurveSecurity.Broken.Second
