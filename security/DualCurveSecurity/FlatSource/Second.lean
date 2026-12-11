module

public import DualCurveSecurity.FlatSource.Open

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The explicit existing Flat solver on the translated literal-source adversary. -/
def solver (P : Parameters A₁ A₂)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) : A₂ → ProbComp F₂ :=
  Flat.Reduction.Second.solver P (companionAdversary .second adv) qb

def leakedSolver (P : Parameters A₁ A₂)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) : A₂ → ProbComp F₂ :=
  Flat.Reduction.Second.leakedSolver P (leakedAdversary .second adv) qb

/-- Companion-DL queries remain open and are forwarded by the existing Flat solver. -/
def relativeSolver (P : Parameters A₁ A₂)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) :=
  Flat.Broken.Second.solver P (brokenAdversary .second adv) qb

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_A₂ (P : Parameters A₁ A₂)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (leakedExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv qb)}[b = true] := by
  have h := Flat.Reduction.Second.theorem_A₂ P (leakedAdversary .second adv) qa qs qb
    (fun pk x => by simpa [leakedAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [leakedAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [leaked_advantage,leakedSolver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_B₂ (P : Parameters A₁ A₂)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (companionExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := by
  have h := Flat.Reduction.Second.theorem_B₂ P (companionAdversary .second adv) qa qs qb
    (fun pk x => by simpa [companionAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [companionAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [companion_advantage,solver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_C₂ (P : Parameters A₁ A₂)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary signQuery) qs) (hslots : qa ≤ qb+1) :
    let a := advantage (brokenExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Flat.relativeDLExperiment P .second (relativeSolver P adv qb)}[b = true] := by
  have h := Flat.Broken.Second.theorem_C₂ P (brokenAdversary .second adv) qa qs qb
    (fun pk x => by simpa [brokenAdversary] using translateOpen_hash_bound .second (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [brokenAdversary] using translateOpen_sign_bound .second (adv.main pk x) qs (hs pk x)) hslots
  simpa only [broken_advantage,relativeSolver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_suf_L₂ (P : Parameters A₁ A₂)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (strongLeakedExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (leakedSolver P adv qb)}[b = true] := by
  have h := Flat.Strong.Second.theorem_suf_L₂ P (leakedAdversary .second adv) qa qs qb
    (fun pk x => by simpa [leakedAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [leakedAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [strong_leaked_advantage,leakedSolver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_suf_K₂ (P : Parameters A₁ A₂)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (strongCompanionExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := by
  have h := Flat.Strong.Second.theorem_suf_K₂ P (companionAdversary .second adv) qa qs qb
    (fun pk x => by simpa [companionAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [companionAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [strong_companion_advantage,solver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_suf_B₂ (P : Parameters A₁ A₂)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary signQuery) qs) (hslots : qa ≤ qb+1) :
    let a := advantage (strongBrokenExperiment P .second adv) - Flat.Reduction.error₂ qa qs
    a * (a/(qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← Flat.relativeDLExperiment P .second (relativeSolver P adv qb)}[b = true] := by
  have h := Flat.Broken.Second.theorem_suf_B₂ P (brokenAdversary .second adv) qa qs qb
    (fun pk x => by simpa [brokenAdversary] using translateOpen_hash_bound .second (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [brokenAdversary] using translateOpen_sign_bound .second (adv.main pk x) qs (hs pk x)) hslots
  simpa only [strong_broken_advantage,relativeSolver] using h

end DualCurveSecurity.FlatSource.Second
