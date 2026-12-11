module

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Companion.Second.SelectionBound
public import DualCurveSecurity.Companion.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal MeasureTheory

noncomputable def honestExperiment (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) : ProbComp Bool := do
  let x₂ ← $ᵗ (Nonzero F₂)
  honestSuccess P adv x₂.val

theorem companion_factor (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) :
    P.companionExperiment .second adv =
      (do let x ← (liftM Suite.sampleSecrets : OracleComp Base Secrets)
          fixedGame P adv x) := by
  simp only [Suite.companionExperiment, Suite.signature, fixedGame, bind_assoc, pure_bind, withCompanion, honestCompanion, companionSecret]
  apply bind_congr
  intro x
  apply bind_congr
  intro r
  apply bind_congr
  intro v
  by_cases hk : r.1.1 = (P.publicKey x).1 <;> simp [hk]

/-- Independent key generation is retained exactly: the solver's companion
key draw is uniform and commutes with the surviving nonzero DL-instance draw. -/
theorem companion_eq_honest (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) :
    Suite.advantage (P.companionExperiment .second adv) =
      Pr{let b ← honestExperiment P adv}[b = true] := by
  classical
  have he : Suite.advantage (P.companionExperiment .second adv) =
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let x₂ ← $ᵗ (Nonzero F₂); let b ← (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
    rw [Suite.advantage, runtime, ProbCompRuntime.rom_evalDist]
    change 𝒟[(simulateQ HashSpec.romImpl (P.companionExperiment .second adv)).run' ∅]
      {b | b = true} = _
    rw [← prEvent_eq_evalDist_of_discrete, companion_factor, simulateQ_bind, roSim.run'_liftM_bind]
    simp [Suite.sampleSecrets, prEvent_norm]
  rw [he]
  have hswap := EvalDistEq.prEvent_eq (OracleComp.EvalDistEq.bind_bind_swap
    ($ᵗ (Nonzero F₁)) ($ᵗ (Nonzero F₂))
    (fun x₁ x₂ => (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅))
    (fun b => b = true)
  simp only [prEvent_norm] at hswap
  rw [hswap]
  have hk (x₂ : Nonzero F₂) :
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let b ← (simulateQ HashSpec.romImpl
        (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] =
      Pr{let b ← honestSuccess P adv x₂.val}[b = true] := by
    have hdir := EvalDistEq.prEvent_eq ((Sampling.directNonzero_uniform RealEnvelope.n₁
      (by decide)).bind_left (fun x₁ => do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂.val))
          (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}
        pure (decide (RawSuccess (x₁.val • P.first.generator) z)))) (fun b => b = true)
    simp only [prEvent_norm, Suite.publicKey] at hdir
    unfold honestSuccess
    simp only [prEvent_norm]
    rw [hdir]
    have hlocal (x₁ : Nonzero F₁) := (fixed_game_honest P adv x₁ x₂).symm
    have hinner := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₁))
      (fun x₁ => (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅)
      (fun x₁ => (do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂.val))
          (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}
        pure (decide (RawSuccess (x₁.val • P.first.generator) z))))
      (fun _ b => b = true) (fun _ b => b = true)
      (fun x₁ => by simpa only [prEvent_norm, decide_eq_true_eq] using hlocal x₁)
    simpa only [prEvent_norm, Suite.publicKey] using hinner
  have hglobal := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₂))
    (fun x₂ => (do
      let x₁ ← $ᵗ (Nonzero F₁)
      (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅))
    (fun x₂ => honestSuccess P adv x₂.val)
    (fun _ b => b = true) (fun _ b => b = true)
    (fun x₂ => by simpa only [prEvent_norm] using hk x₂)
  simpa only [honestExperiment, prEvent_norm] using hglobal

/-- T1: the complete accepted adversarial-companion game loses exactly the written
simulation, fixing-trace and final-verifier error, before contextual forking. -/
theorem companion_le_selection (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qa₂ qaC qs qb : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Suite.advantage (P.companionExperiment .second adv) ≤ sourceAcceptance P adv qb + error₂ qa₂ qaC qs := by
  rw [companion_eq_honest]
  let : MeasurableSpace (Nonzero F₂) := ⊤
  simp only [honestExperiment, sourceAcceptance, selectionExperiment, prEvent_norm,
    prEvent_bind_of_discrete]
  have hc : (∫⁻ _ : Nonzero F₂, error₂ qa₂ qaC qs ∂𝒟[$ᵗ (Nonzero F₂)]) =
      error₂ qa₂ qaC qs := by simp
  rw [← hc, ← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro x₂
  simpa only [acceptance, primitive_prEvent, prEvent_norm] using
    honest_success_bound P adv x₂ qa₂ qaC qs qb ha₂ haC hs hslots

/-- Theorem B₂: P-521 survives in the SPEC v0.1 K₁ game. The explicit ordinary
DL solver receives no companion hardness assumption or auxiliary DL oracle. -/
theorem theorem_B₂ (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qa₂ qaC qs qb : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    let ε := Suite.advantage (P.companionExperiment .second adv)
    let δ := error₂ qa₂ qaC qs
    let a := ε - δ
    a * (a / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := by
  dsimp only
  have h := companion_le_selection P adv qa₂ qaC qs qb ha₂ haC hs hslots
  have ha : Suite.advantage (P.companionExperiment .second adv) - error₂ qa₂ qaC qs ≤
      sourceAcceptance P adv qb := tsub_le_iff_right.mpr h
  refine le_trans ?_ (solver_bound P adv qb)
  exact mul_le_mul' ha (tsub_le_tsub_right (ENNReal.div_le_div_right ha _) _)


end DualCurveSecurity.Companion.Second
