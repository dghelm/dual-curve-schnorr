module

public import DualCurveSecurity.Companion.Second.Certified

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Strong.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed ENNReal

noncomputable instance : UniformAnswerMeasure (Spy →ₒ Unit) :=
  UniformAnswerMeasure.ofFiniteNonempty _

noncomputable instance : UniformAnswerMeasure (Unit →ₒ Challenge) :=
  UniformAnswerMeasure.ofFiniteNonempty _


noncomputable def acceptance (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) : ℝ≥0∞ :=
  Pr{let out ← main P adv y}[(selector qb out).isSome]

/-- The library's quantitative inequality instantiated at the dedicated raw
challenge primitive. Reachability remains an explicit structural obligation;
this is the fork component of A₂, not the unforgeability theorem. -/
theorem fork_probability (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂)
    (hreach : PathCfReachable (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb)) :
    acceptance P adv qb y *
      (acceptance P adv qb y / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← fork P adv qb y}[result.isSome] := by
  have h := le_prEvent_isSome_contextFork (main P adv y) (fun _ => qb)
    (.inr (.inr ())) (selector qb) hreach
  have hc : Fintype.card (FocusSpec.Range (.inr (.inr ()))) = 2^256 := challenge_card
  simpa only [acceptance, prEvent_isSome_eq_sum, hc, Nat.cast_pow, Nat.cast_ofNat, fork] using h

/-- Actual contextual replay, including failed forks, uses at most twice the
source primitive-query budget. A source bound must still be derived from the
adversary's structural query bounds. -/
theorem fork_query_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) (charged : FocusSpec.Domain → Prop) [DecidablePred charged]
    (N : Nat) (hN : IsQueryBoundP (main P adv y) charged N) :
    IsQueryBoundP (fork P adv qb y) charged (N + N) :=
  isQueryBoundP_contextFork charged (main P adv y) (fun _ => qb) (.inr (.inr ())) (selector qb) N hN


end DualCurveSecurity.Strong.Second
