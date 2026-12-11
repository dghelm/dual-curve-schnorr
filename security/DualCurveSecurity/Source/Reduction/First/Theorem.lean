module

public import DualCurveSecurity.Source.Reduction.First.SelectionBound

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp ENNReal MeasureTheory
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def honestExperiment (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) : ProbComp Bool := do
  let x₁ ← $ᵗ (Nonzero F₁)
  honestSuccess P adv x₁


theorem companion_factor (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₂ := A₂) (A₁ := A₁) .first) :
    Source.companionExperiment P .first adv =
      (do let x ← (liftM Suite.sampleSecrets : OracleComp Source.Base Secrets)
          fixedGame P adv x) := by
  simp only [Source.companionExperiment, Source.signature, fixedGame, bind_assoc, pure_bind,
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

theorem companion_eq_honest (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) :
    Source.advantage (Source.companionExperiment P .first adv) =
      Pr{let b ← honestExperiment P adv}[b = true] := by
  classical
  have he : Source.advantage (Source.companionExperiment P .first adv) =
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let x₂ ← $ᵗ (Nonzero F₂); let b ← (simulateQ Source.HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
    rw [Source.advantage, Source.runtime, ProbCompRuntime.rom_evalDist]
    change 𝒟[(simulateQ Source.HashSpec.romImpl (Source.companionExperiment P .first adv)).run' ∅]
      {b | b = true} = _
    rw [← prEvent_eq_evalDist_of_discrete, companion_factor, simulateQ_bind, roSim.run'_liftM_bind]
    simp [Suite.sampleSecrets, prEvent_norm]
  rw [he]
  have hk (x₁ : Nonzero F₁) :
      Pr{let x₂ ← $ᵗ (Nonzero F₂); let b ← (simulateQ Source.HashSpec.romImpl
        (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] =
      Pr{let b ← honestSuccess P adv x₁}[b = true] := by
    have hdir := EvalDistEq.prEvent_eq ((Sampling.directNonzero_uniform RealEnvelope.n₂
      (by decide)).bind_left (fun x₂ => do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁))
          (session P adv (P.publicKey (x₁, x₂)) x₂.val)).run {}
        pure (decide (RawSuccess (x₂.val • P.second.generator) z)))) (fun b => b = true)
    simp only [prEvent_norm, Suite.publicKey] at hdir
    unfold honestSuccess
    simp only [prEvent_norm]
    rw [hdir]
    have hlocal (x₂ : Nonzero F₂) := (fixed_game_honest P adv x₂ x₁).symm
    have hinner := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₂))
      (fun x₂ => (simulateQ Source.HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅)
      (fun x₂ => (do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₂ x₁))
          (session P adv (P.publicKey (x₁, x₂)) x₂.val)).run {}
        pure (decide (RawSuccess (x₂.val • P.second.generator) z))))
      (fun _ b => b = true) (fun _ b => b = true)
      (fun x₂ => by simpa only [prEvent_norm, decide_eq_true_eq] using hlocal x₂)
    simpa only [prEvent_norm, Suite.publicKey] using hinner
  have hglobal := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₁))
    (fun x₁ => (do
      let x₂ ← $ᵗ (Nonzero F₂)
      (simulateQ Source.HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅))
    (fun x₁ => honestSuccess P adv x₁)
    (fun _ b => b = true) (fun _ b => b = true)
    (fun x₁ => by simpa only [prEvent_norm] using hk x₁)
  simpa only [honestExperiment, prEvent_norm] using hglobal


/-- T1 against the actual frozen VSRC K game. The global collision-or-late
birthday term absorbs companion collisions; no independent-role oracle is used. -/
theorem companion_le_selection (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    Source.advantage (Source.companionExperiment P .first adv) ≤
      sourceAcceptance P adv qb + error₁ qa qs := by
  rw [companion_eq_honest]
  let : MeasurableSpace (Nonzero F₁) := ⊤
  simp only [honestExperiment, sourceAcceptance, selectionExperiment, prEvent_norm,
    prEvent_bind_of_discrete]
  have hc : (∫⁻ _ : Nonzero F₁, error₁ qa qs ∂𝒟[$ᵗ (Nonzero F₁)]) = error₁ qa qs := by simp
  rw [← hc, ← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro target
  simpa only [acceptance, primitive_prEvent, prEvent_norm] using
    honest_success_bound P adv target qa qs qb ha hs hslots

/-- VSRC B₁: explicit ordinary-DL reduction for the attacker-chosen companion
K game at real widths. q_F ≤ qa ≤ qb+1 and q_h = qa+3qs+3. The simulator
has no companion-DL service; extraction and path reachability are discharged. -/
theorem theorem_B₁ (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    let ε := Source.advantage (Source.companionExperiment P .first adv)
    let δ := error₁ qa qs
    let a := ε - δ
    a * (a / (qb+1 : Nat) - 2/(2^256 : ℝ≥0∞)) ≤
      Pr{let b ← P.dlExperiment .first (solver P adv qb)}[b = true] := by
  dsimp only
  have h := companion_le_selection P adv qa qs qb ha hs hslots
  have ha : Source.advantage (Source.companionExperiment P .first adv) - error₁ qa qs ≤
      sourceAcceptance P adv qb := tsub_le_iff_right.mpr h
  refine le_trans ?_ (solver_bound P adv qb)
  exact mul_le_mul' ha (tsub_le_tsub_right (ENNReal.div_le_div_right ha _) _)

end DualCurveSecurity.Source.Reduction.First
