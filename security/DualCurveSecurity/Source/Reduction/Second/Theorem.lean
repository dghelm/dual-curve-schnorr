module

public import DualCurveSecurity.Source.Reduction.Second.SelectionBound

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp ENNReal MeasureTheory
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def honestExperiment (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) : ProbComp Bool := do
  let x₂ ← $ᵗ (Nonzero F₂)
  honestSuccess P adv x₂

theorem companion_factor (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) :
    Source.companionExperiment P .second adv =
      (do let x ← (liftM Suite.sampleSecrets : OracleComp Source.Base Secrets)
          fixedGame P adv x) := by
  simp only [Source.companionExperiment, Source.signature, fixedGame, bind_assoc, pure_bind, withCompanion, honestCompanion, companionSecret]
  apply bind_congr
  intro x
  apply bind_congr
  intro r
  apply bind_congr
  intro v
  by_cases hk : r.1.1 = (P.publicKey x).1 <;> simp [hk]

/-- Independent key generation is retained exactly: the solver's companion
key draw is uniform and commutes with the surviving nonzero DL-instance draw. -/
theorem companion_eq_honest (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) :
    Source.advantage (Source.companionExperiment P .second adv) =
      Pr{let b ← honestExperiment P adv}[b = true] := by
  classical
  have he : Source.advantage (Source.companionExperiment P .second adv) =
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let x₂ ← $ᵗ (Nonzero F₂); let b ← (simulateQ Source.HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] := by
    rw [Source.advantage, Source.runtime, ProbCompRuntime.rom_evalDist]
    change 𝒟[(simulateQ Source.HashSpec.romImpl (Source.companionExperiment P .second adv)).run' ∅]
      {b | b = true} = _
    rw [← prEvent_eq_evalDist_of_discrete, companion_factor, simulateQ_bind, roSim.run'_liftM_bind]
    simp [Suite.sampleSecrets, prEvent_norm]
  rw [he]
  have hswap := EvalDistEq.prEvent_eq (OracleComp.EvalDistEq.bind_bind_swap
    ($ᵗ (Nonzero F₁)) ($ᵗ (Nonzero F₂))
    (fun x₁ x₂ => (simulateQ Source.HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅))
    (fun b => b = true)
  simp only [prEvent_norm] at hswap
  rw [hswap]
  have hk (x₂ : Nonzero F₂) :
      Pr{let x₁ ← $ᵗ (Nonzero F₁); let b ← (simulateQ Source.HashSpec.romImpl
        (fixedGame P adv (x₁, x₂))).run' ∅}[b = true] =
      Pr{let b ← honestSuccess P adv x₂}[b = true] := by
    have hdir := EvalDistEq.prEvent_eq ((Sampling.directNonzero_uniform RealEnvelope.n₁
      (by decide)).bind_left (fun x₁ => do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂))
          (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}
        pure (decide (RawSuccess (x₁.val • P.first.generator) z)))) (fun b => b = true)
    simp only [prEvent_norm, Suite.publicKey] at hdir
    unfold honestSuccess
    simp only [prEvent_norm]
    rw [hdir]
    have hlocal (x₁ : Nonzero F₁) := (fixed_game_honest P adv x₁ x₂).symm
    have hinner := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₁))
      (fun x₁ => (simulateQ Source.HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅)
      (fun x₁ => (do
        let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x₁ x₂))
          (session P adv (P.publicKey (x₁, x₂)) x₁.val)).run {}
        pure (decide (RawSuccess (x₁.val • P.first.generator) z))))
      (fun _ b => b = true) (fun _ b => b = true)
      (fun x₁ => by simpa only [prEvent_norm, decide_eq_true_eq] using hlocal x₁)
    simpa only [prEvent_norm, Suite.publicKey] using hinner
  have hglobal := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₂))
    (fun x₂ => (do
      let x₁ ← $ᵗ (Nonzero F₁)
      (simulateQ Source.HashSpec.romImpl (fixedGame P adv (x₁, x₂))).run' ∅))
    (fun x₂ => honestSuccess P adv x₂)
    (fun _ b => b = true) (fun _ b => b = true)
    (fun x₂ => by simpa only [prEvent_norm] using hk x₂)
  simpa only [honestExperiment, prEvent_norm] using hglobal


/-- T1 against the actual frozen VSRC K game. The global collision-or-late
birthday term absorbs companion collisions; no independent-role oracle is used. -/
theorem companion_le_selection (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    Source.advantage (Source.companionExperiment P .second adv) ≤
      sourceAcceptance P adv qb + error₂ qa qs := by
  rw [companion_eq_honest]
  let : MeasurableSpace (Nonzero F₂) := ⊤
  simp only [honestExperiment, sourceAcceptance, selectionExperiment, prEvent_norm,
    prEvent_bind_of_discrete]
  have hc : (∫⁻ _ : Nonzero F₂, error₂ qa qs ∂𝒟[$ᵗ (Nonzero F₂)]) = error₂ qa qs := by simp
  rw [← hc, ← lintegral_add_left Measurable.of_discrete]
  apply lintegral_mono
  intro target
  simpa only [acceptance, primitive_prEvent, prEvent_norm] using
    honest_success_bound P adv target qa qs qb ha hs hslots

/-- VSRC B₂: explicit ordinary-DL reduction for the attacker-chosen companion
K game at real widths. q_F ≤ qa ≤ qb+1 and q_h = qa+3qs+3. The simulator
has no companion-DL service; extraction and path reachability are discharged. -/
theorem theorem_B₂ (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (qa qs qb : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Source.signQuery qs) (hslots : qa ≤ qb+1) :
    let ε := Source.advantage (Source.companionExperiment P .second adv)
    let δ := error₂ qa qs
    let a := ε - δ
    a * (a / (qb+1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← P.dlExperiment .second (solver P adv qb)}[b = true] := by
  dsimp only
  have h := companion_le_selection P adv qa qs qb ha hs hslots
  have ha : Source.advantage (Source.companionExperiment P .second adv) - error₂ qa qs ≤
      sourceAcceptance P adv qb := tsub_le_iff_right.mpr h
  refine le_trans ?_ (solver_bound P adv qb)
  exact mul_le_mul' ha (tsub_le_tsub_right (ENNReal.div_le_div_right ha _) _)

end DualCurveSecurity.Source.Reduction.Second
