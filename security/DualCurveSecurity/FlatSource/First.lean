module

public import DualCurveSecurity.FlatSource.Open

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource.First
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The explicit existing Flat solver on the translated literal-source adversary. -/
def solver (P : Parameters A₁ A₂)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) : A₁ → ProbComp F₁ :=
  Flat.Reduction.First.solver P (companionAdversary .first adv) qb

def leakedSolver (P : Parameters A₁ A₂)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) : A₁ → ProbComp F₁ :=
  Flat.Reduction.First.leakedSolver P (leakedAdversary .first adv) qb

/-- Companion-DL queries remain open and are forwarded by the existing Flat solver. -/
def relativeSolver (P : Parameters A₁ A₂)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qb : Nat) :=
  Flat.Broken.First.solver P (brokenAdversary .first adv) qb

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_A₁ (P : Parameters A₁ A₂)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (leakedExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv qb)}[b = true] := by
  have h := Flat.Reduction.First.theorem_A₁ P (leakedAdversary .first adv) qa qs qb
    (fun pk x => by simpa [leakedAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [leakedAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [leaked_advantage,leakedSolver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_B₁ (P : Parameters A₁ A₂)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (companionExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv qb)}[b = true] := by
  have h := Flat.Reduction.First.theorem_B₁ P (companionAdversary .first adv) qa qs qb
    (fun pk x => by simpa [companionAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [companionAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [companion_advantage,solver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_C₁ (P : Parameters A₁ A₂)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary signQuery) qs) (hslots : qa ≤ qb+1) :
    let a := advantage (brokenExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← Flat.relativeDLExperiment P .first (relativeSolver P adv qb)}[b = true] := by
  have h := Flat.Broken.First.theorem_C₁ P (brokenAdversary .first adv) qa qs qb
    (fun pk x => by simpa [brokenAdversary] using translateOpen_hash_bound .first (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [brokenAdversary] using translateOpen_sign_bound .first (adv.main pk x) qs (hs pk x)) hslots
  simpa only [broken_advantage,relativeSolver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_suf_L₁ (P : Parameters A₁ A₂)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (strongLeakedExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (leakedSolver P adv qb)}[b = true] := by
  have h := Flat.Strong.First.theorem_suf_L₁ P (leakedAdversary .first adv) qa qs qb
    (fun pk x => by simpa [leakedAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [leakedAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [strong_leaked_advantage,leakedSolver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_suf_K₁ (P : Parameters A₁ A₂)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qa ≤ qb+1) :
    let a := advantage (strongCompanionExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv qb)}[b = true] := by
  have h := Flat.Strong.First.theorem_suf_K₁ P (companionAdversary .first adv) qa qs qb
    (fun pk x => by simpa [companionAdversary] using translate_hash_bound (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [companionAdversary] using translate_sign_bound (adv.main pk x) qs (hs pk x)) hslots
  simpa only [strong_companion_advantage,solver] using h

/-- Literal VFLATSRC: same flat loss and fork penalty, with no transfer charge. -/
theorem theorem_suf_B₁ (P : Parameters A₁ A₂)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary hashQuery) qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) (DualCurveSecurity.Broken.ordinary signQuery) qs) (hslots : qa ≤ qb+1) :
    let a := advantage (strongBrokenExperiment P .first adv) - Flat.Reduction.error₁ qa qs
    a * (a/(qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← Flat.relativeDLExperiment P .first (relativeSolver P adv qb)}[b = true] := by
  have h := Flat.Broken.First.theorem_suf_B₁ P (brokenAdversary .first adv) qa qs qb
    (fun pk x => by simpa [brokenAdversary] using translateOpen_hash_bound .first (adv.main pk x) qa (ha pk x))
    (fun pk x => by simpa [brokenAdversary] using translateOpen_sign_bound .first (adv.main pk x) qs (hs pk x)) hslots
  simpa only [strong_broken_advantage,relativeSolver] using h

end DualCurveSecurity.FlatSource.First
