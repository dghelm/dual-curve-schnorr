module

public import DualCurveSecurity.Source.Reduction.Second.RawGame
public import DualCurveSecurity.Source.Reduction.Second.FocusCounting
public import DualCurveSecurity.Source.Reduction.Second.FailureAccumulation
public import DualCurveSecurity.Source.Reduction.Second.OracleBad
public import DualCurveSecurity.Source.Reduction.Error

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem raw_state_probability (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (event : State → Prop) :
    Pr{let r ← fullRaw P adv y}[event r.2.2] =
      Pr{let out ← simulateQ primitiveImpl (main P adv y)}[event out.state] := by
  rw [← raw_main_projection, prEvent_map]
  rfl

theorem raw_selection_probability (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa) (hslots : qa ≤ qb+1) :
    Pr{let r ← fullRaw P adv y}[(projectRaw P y r).selected.isSome] = acceptance P adv qb y := by
  rw [acceptance, ← primitive_prEvent, ← raw_main_projection, prEvent_map]
  apply prEvent_congr_of_support
  intro r hr
  have hout : projectRaw P y r ∈ support (main P adv y) := by
    apply support_simulateQ_subset primitiveImpl
    rw [← raw_main_projection, support_map]
    exact ⟨r, hr, rfl⟩
  rw [selector_complete P adv y qa qb ha hslots (projectRaw P y r) hout]

/-- One event inclusion pays one simulation error, one combined birthday,
and one verifier atom. Changed-key and fresh-message branches do not split. -/
theorem raw_success_or_fault_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (target : Nonzero F₂) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    Pr{let r ← fullRaw P adv (target.val • P.second.generator)}[
      RawSuccess (r.1.val • P.first.generator) r.2 ∨ r.2.2.badSim] ≤
      acceptance P adv qb (target.val • P.second.generator) + error₂ qa qs := by
  let y := target.val • P.second.generator
  have hm := (prEvent_mono_of_support (fullRaw P adv y) _ _
    (fun r hr => raw_classification P adv y (P.second.smul_ne_zero target.property) r hr)).trans
      (union_four (fullRaw P adv y) (fun r => (projectRaw P y r).selected.isSome)
        (fun r => r.2.2.badSim) (fun r => oracleBad r.2.2)
        (fun r => r.2.1.2 = true ∧ VerifierCell r.2.2))
  rw [raw_selection_probability P adv y qa qb ha hslots,
    raw_state_probability P adv y (fun s => s.badSim),
    raw_state_probability P adv y (fun s => oracleBad s)] at hm
  refine hm.trans ?_
  have hb := main_failure_bound P adv target qa qs ha hs
  have hc := main_oracle_bad_bound P adv y qa qs ha hs
  have hu := full_raw_guess P adv y
  simpa only [error₂, error, hashBudget, add_assoc] using
    add_le_add (add_le_add (add_le_add le_rfl hb) hc) hu

open scoped Classical in
noncomputable def honestSuccess (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (target : Nonzero F₂) : ProbComp Bool := do
  let x ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x target))
    (session P adv (x.val • P.first.generator, target.val • P.second.generator) x.val)).run {}
  pure (decide (RawSuccess (x.val • P.first.generator) z))

theorem honest_success_bound (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (target : Nonzero F₂) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    Pr{let b ← honestSuccess P adv target}[b = true] ≤
      acceptance P adv qb (target.val • P.second.generator) + error₂ qa qs := by
  refine le_trans ?_ (raw_success_or_fault_bound P adv target qa qs qb ha hs hslots)
  unfold honestSuccess fullRaw
  simp only [bind_pure_comp]
  apply prEvent_bind_mono_of_forall_le
  intro x
  simpa only [prEvent_map, decide_eq_true_eq, fullSession] using
    honest_le_full_or_fault P x target (session P adv (x.val • P.first.generator, target.val • P.second.generator) x.val) {}
      (RawSuccess (x.val • P.first.generator))

end DualCurveSecurity.Source.Reduction.Second
