module

public import DualCurveSecurity.First.Corollaries
public import DualCurveSecurity.Companion.First.SelectionBound
public import DualCurveSecurity.Companion.First.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.First
open DCS OracleComp OracleSpec FirstManaged ENNReal MeasureTheory
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

noncomputable def honestExperiment (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) : ProbComp Bool := do
  let x₁ ← $ᵗ (Nonzero F₁)
  honestSuccess P adv x₁.val


theorem companion_factor (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) :
    P.companionExperiment .first adv =
      (do let x ← (liftM Suite.sampleSecrets : OracleComp Base Secrets)
          fixedGame P adv x) := by
  simp only [Suite.companionExperiment, Suite.signature, fixedGame, bind_assoc, pure_bind,
    withCompanion, honestCompanion, companionSecret]
  apply bind_congr
  intro x
  apply bind_congr
  intro r
  apply bind_congr
  intro v
  by_cases hk : r.1.1 = (P.publicKey x).2 <;> simp [hk]

/-- The accepted game and reduction draw the surviving key first. Replacing
only the companion sampler by its proved direct implementation preserves success. -/

theorem companion_eq_honest (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) :
    Suite.advantage (P.companionExperiment .first adv) =
      Pr{let b ← honestExperiment P adv}[b = true] := by
  classical
  have he : Suite.advantage (P.companionExperiment .first adv) =
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let x₂ ← $ᵗ (Nonzero F₂); let b ← (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
    rw [Suite.advantage, runtime, ProbCompRuntime.rom_evalDist]
    change 𝒟[(simulateQ HashSpec.romImpl (P.companionExperiment .first adv)).run' ∅]
      {b | b = true} = _
    rw [← prEvent_eq_evalDist_of_discrete, companion_factor, simulateQ_bind, roSim.run'_liftM_bind]
    simp [Suite.sampleSecrets, prEvent_norm]
  rw [he]
  have hk (x₁ : Nonzero F₁) :
      Pr{let x₂ ← $ᵗ (Nonzero F₂); let b ← (simulateQ HashSpec.romImpl
        (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] =
      Pr{let b ← honestSuccess P adv x₁.val}[b = true] := by
    have hdir := EvalDistEq.prEvent_eq ((Sampling.directNonzero_uniform RealEnvelope.n₂
      (by decide)).bind_left (fun x₂ => do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁.val))
          (session P adv (P.publicKey (x₁, x₂)) x₂.val)).run {}
        pure (decide (RawSuccess (x₂.val • P.second.generator) z)))) (fun b => b = true)
    simp only [prEvent_norm, Suite.publicKey] at hdir
    unfold honestSuccess
    simp only [prEvent_norm]
    rw [hdir]
    have hlocal (x₂ : Nonzero F₂) := (fixed_game_honest P adv x₂ x₁).symm
    have hinner := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₂))
      (fun x₂ => (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅)
      (fun x₂ => (do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁.val))
          (session P adv (P.publicKey (x₁, x₂)) x₂.val)).run {}
        pure (decide (RawSuccess (x₂.val • P.second.generator) z))))
      (fun _ b => b = true) (fun _ b => b = true)
      (fun x₂ => by simpa only [prEvent_norm, decide_eq_true_eq] using hlocal x₂)
    simpa only [prEvent_norm, Suite.publicKey] using hinner
  have hglobal := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₁))
    (fun x₁ => (do
      let x₂ ← $ᵗ (Nonzero F₂)
      (simulateQ HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅))
    (fun x₁ => honestSuccess P adv x₁.val)
    (fun _ b => b = true) (fun _ b => b = true)
    (fun x₁ => by simpa only [prEvent_norm] using hk x₁)
  simpa only [honestExperiment, prEvent_norm] using hglobal

/-- T1: the complete accepted adversarial-companion game loses exactly the written
simulation, fixing-trace and final-verifier error, before contextual forking. -/

theorem companion_le_selection (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (qa₁ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    Suite.advantage (P.companionExperiment .first adv) ≤ sourceAcceptance P adv qb + error₁ qa₁ qaC qs := by
  rw [companion_eq_honest]
  let : MeasurableSpace (Nonzero F₁) := ⊤
  simp only [honestExperiment, sourceAcceptance, selectionExperiment, prEvent_norm,
    prEvent_bind_of_discrete]
  have hc : (∫⁻ _ : Nonzero F₁, error₁ qa₁ qaC qs ∂𝒟[$ᵗ (Nonzero F₁)]) =
      error₁ qa₁ qaC qs := by simp
  rw [← hc, ← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro x₁
  simpa only [acceptance, primitive_prEvent, prEvent_norm] using
    honest_success_bound P adv x₁ qa₁ qaC qs qb ha₁ haC hs hslots

/-- Theorem B₁: secp256k1 survives in the SPEC v0.1 K₂ game. The explicit ordinary
DL solver receives no companion hardness assumption or auxiliary DL oracle. -/

theorem theorem_B₁ (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (qa₁ qaC qs qb : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) (hslots : qaC ≤ qb + 1) :
    let ε := Suite.advantage (P.companionExperiment .first adv)
    let δ := error₁ qa₁ qaC qs
    let a := ε - δ
    a * (a / (qb + 1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv qb)}[b = true] := by
  dsimp only
  have h := companion_le_selection P adv qa₁ qaC qs qb ha₁ haC hs hslots
  have ha : Suite.advantage (P.companionExperiment .first adv) - error₁ qa₁ qaC qs ≤
      sourceAcceptance P adv qb := tsub_le_iff_right.mpr h
  refine le_trans ?_ (solver_bound P adv qb)
  exact mul_le_mul' ha (tsub_le_tsub_right (ENNReal.div_le_div_right ha _) _)


end DualCurveSecurity.Companion.First
