module

import DualCurveSecurity
import VCVio.CryptoFoundations.ReplayFork
import VCVio.CryptoFoundations.ReplayForkCost
import Statements.Extraction

/-! Fix the full prototype statement. This is a trace fact with explicit bad events,
not a random-oracle game, a probability estimate, or an unforgeability theorem. -/
open DualCurveSecurity.Fixing

example {Input Digest Commitment : Type} (commit : Input → Commitment)
    (t u : Trace Input Digest) (c a b : Nat) (x y : Input) (h : Digest)
    (htc : t[c]? = some (.combine h)) (huc : u[c]? = some (.combine h))
    (hta : t[a]? = some (.inner x h)) (hub : u[b]? = some (.inner y h))
    (ht : Consistent t) (hu : Consistent u)
    (hnt : ¬ InnerCollision t) (hnu : ¬ InnerCollision u)
    (hlt : ¬ LateFirstPreimage t) (hlu : ¬ LateFirstPreimage u)
    (hprefix : ∀ k, k < c → t[k]? = u[k]?) : commit x = commit y :=
  shared_prefix_fixes_commitment commit t u c a b x y h htc huc hta hub
    ht hu hnt hnu hlt hlu hprefix

#check OracleComp.contextForkWitness
#check OracleComp.CfReachable.toPathCfReachable
#check OracleComp.contextForkWitness_success
#check OracleComp.le_prEvent_isSome_contextFork
#check OracleComp.isQueryBoundP_contextFork
#check DCS.extract_secret

/-! Non-vacuity and bad-event boundary witnesses (small fixed data). -/
example :
    let t : Trace Nat Nat := [.inner 7 11, .combine 11, .inner 7 11]
    Consistent t ∧ ¬ InnerCollision t ∧ ¬ LateFirstPreimage t := by
  dsimp only
  let t : Trace Nat Nat := [.inner 7 11, .combine 11, .inner 7 11]
  have hi : ∀ (a x h : Nat), t[a]? = some (.inner x h) → x = 7 ∧ h = 11 := by
    intro a x h ha
    simpa [t] using List.mem_of_getElem? ha
  refine ⟨?_, ?_, ?_⟩
  · intro a b x h g ha hb
    exact (hi a x h ha).2.trans (hi b x g hb).2.symm
  · rintro ⟨a, b, x, y, h, ha, hb, hne⟩
    exact hne ((hi a x h ha).1.trans (hi b y h hb).1.symm)
  · rintro ⟨c, a, x, h, hc, ha, hca, hfirst⟩
    have hc_lt : c < 3 := by
      obtain ⟨hc_lt, _⟩ := List.getElem?_eq_some_iff.mp hc
      exact hc_lt
    have hc_eq : c = 1 := by interval_cases c <;> simp_all [t]
    obtain ⟨rfl, rfl⟩ := hi a x h ha
    exact hfirst 0 (by omega) 11 rfl

example :
    let t : Trace Nat Nat := [.combine 11, .inner 7 11]
    LateFirstPreimage t := by
  refine ⟨0, 1, 7, 11, rfl, rfl, by decide, ?_⟩
  intro b hb g
  have : b = 0 := by omega
  subst b
  simp

example :
    let t : Trace Nat Nat := [.inner 7 11, .inner 8 11, .combine 11]
    InnerCollision t := by
  exact ⟨0, 1, 7, 8, 11, rfl, rfl, by decide⟩

section Stage71
set_option linter.concreteInstances false
open DCS DualCurveSecurity
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

example (P : Suite A₁ A₂) :
    P.validSignature.PerfectlyComplete runtime := P.perfectlyComplete

example (P : Suite A₁ A₂) : P.coreLiftSignature = P.signature := P.coreLiftSignature_eq

example (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    runtime.evalDist (P.coreBrokenExperiment side adv) {true} =
      runtime.evalDist (P.brokenExperiment side adv) {true} := by rw [P.broken_adapter]

example (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (hm : ¬ inDomain m) (bs : Envelope) : P.verify pk m bs = pure false :=
  P.verify_outside_domain pk m hm bs

end Stage71

section Stage72
set_option linter.concreteInstances false
open DCS DualCurveSecurity OracleComp ENNReal
open DualCurveSecurity.SecondReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

-- This probability is the simulator's selection probability, not L₁ advantage.
example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qb : Nat) :
    sourceAcceptance P adv qb *
      (sourceAcceptance P adv qb / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := solver_bound P adv qb

example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (solver P adv qb y) (fun _ => True) (2 * (7 * N + 6)) :=
  solver_budget P adv y qb N hN

example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa₂ qaC qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.late] ≤
      ((qa₂ + qs + 1 : Nat) : ℝ≥0∞) * ((qaC + qs + 1 : Nat) : ℝ≥0∞) / (2^256 : ℝ≥0∞) :=
  main_late_bound P adv y qa₂ qaC qs ha₂ haC hs

example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (P.leakedExperiment .second adv) - error₂ qa₂ qaC qs
    a * (a / (qaC : ℝ≥0∞) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv (qaC - 1))}[b = true] :=
  theorem_A₂_queries P adv qa₂ qaC qs hpos ha₂ haC hs

example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (P.leakedExperiment .second adv) ≤ error₂ qa₂ 0 qs :=
  theorem_A₂_zero_queries P adv qa₂ qs ha₂ haC hs

end Stage72

example : Fintype.card DCS.Challenge = 2^256 := DualCurveSecurity.challenge_card

example (sig : DCS.Signature DualCurveSecurity.F₁ DualCurveSecurity.F₂) :
    DCS.decodeSignature DCS.RealEnvelope.codec₁ DCS.RealEnvelope.codec₂
      (DCS.encodeSignature DCS.RealEnvelope.codec₁ DCS.RealEnvelope.codec₂ sig) = .ok sig :=
  DualCurveSecurity.Encoding.envelope_roundtrip sig


section Stage72First
set_option linter.concreteInstances false
open DCS DualCurveSecurity OracleComp ENNReal
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa₁ qaC qs : Nat)
    (hpos : 0 < qaC)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    let a := Suite.advantage (P.leakedExperiment .first adv) - error₁ qa₁ qaC qs
    a * (a / (qaC : ℝ≥0∞) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv (qaC-1))}[b = true] :=
  theorem_A₁_queries P adv qa₁ qaC qs hpos ha₁ haC hs

example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa₁ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery 0)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Suite.advantage (P.leakedExperiment .first adv) ≤ error₁ qa₁ 0 qs :=
  theorem_A₁_zero_queries P adv qa₁ qs ha₁ haC hs

example (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) (qb N : Nat)
    (hN : ∀ pk x, IsQueryBoundP (adv.main pk x) (fun _ => True) N) :
    IsQueryBoundP (solver P adv qb y) (fun _ => True) (2*(7*N+6)) :=
  solver_budget P adv y qb N hN

end Stage72First

/- Pin the public umbrella's six certified corollaries to their full original types
after applying just the two scalar-order facts. A₁ binds the P-521 fact first. -/
section CertifiedOrders
open DualCurveSecurity.OrderPrimality DualCurveSecurity.FirstReduction DualCurveSecurity.SecondReduction

example : type_of% (@theorem_A₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_queries_certified

example : type_of% (@theorem_A₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_zero_queries_certified

example : type_of% (@theorem_A₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_with_budget_certified

example : type_of% (@theorem_A₁_queries factPrimeN₂ factPrimeN₁) :=
  @theorem_A₁_queries_certified

example : type_of% (@theorem_A₁_zero_queries factPrimeN₂ factPrimeN₁) :=
  @theorem_A₁_zero_queries_certified

example : type_of% (@theorem_A₁_with_budget factPrimeN₂ factPrimeN₁) :=
  @theorem_A₁_with_budget_certified

end CertifiedOrders
