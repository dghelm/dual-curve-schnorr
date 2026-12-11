module

public import DualCurveSecurity.Sampling
public import VCVio.EvalDist.MeasureTVDist.Event

@[expose] public section
namespace DualCurveSecurity.Sampling
open OracleComp ENNReal
variable {F : Type}

private theorem ratio_loss (n m : Nat) (hn : 1 < n) (hm : m ≤ n - 1) :
    (m : ℝ) / (n - 1) ≤ (m : ℝ) / n + 1 / n := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hmR : (m : ℝ) ≤ (n : ℝ) - 1 := by
    have hh : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < n - 1)]
  field_simp
  nlinarith

/-- An event under the nonzero sampler exceeds the corresponding non-abort
event under the full-field sampler by at most one field atom. This is an event
inequality, so it can be used with arbitrary subsequent success predicates. -/
theorem nonzero_event_le [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    (event : F → Prop) :
    Pr{let x ← $ᵗ (Nonzero F)}[event x.val] ≤
      Pr{let x ← $ᵗ F}[x ≠ 0 ∧ event x] + (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let m := (Finset.univ.filter (fun x : Nonzero F => event x.val)).card
  let n := Fintype.card F
  have hm : m ≤ n - 1 := by
    simpa only [m, n, ← nonzero_card, Finset.card_univ] using
      (Finset.card_filter_le (Finset.univ : Finset (Nonzero F)) (fun x => event x.val))
  have hn : 1 < n := Fintype.one_lt_card
  have hcount : (Finset.univ.filter (fun x : F => x ≠ 0 ∧ event x)).card = m := by
    rw [← Fintype.card_subtype, show m =
      Fintype.card {x : Nonzero F // event x.val} by simp [m, Fintype.card_subtype]]
    exact Fintype.card_congr
      { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  rw [SampleableType.prEvent_uniformSample_eq_ofReal,
    SampleableType.prEvent_uniformSample_eq_ofReal,
    hcount, nonzero_card]
  have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 :=
    by rw [Nat.cast_sub (show 1 ≤ n by omega)]; norm_num
  change ENNReal.ofReal ((m : ℝ) / (n - 1 : Nat)) ≤
    ENNReal.ofReal ((m : ℝ) / n) + (n : ℝ≥0∞)⁻¹
  rw [hcast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_div] using ratio_loss n m hn hm

/-- Full nonzero-sampling simulation error for every output event, without
conditioning on successful simulation or later fork success. -/
theorem oneShot_event_le {A : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [AddCommGroup A] [Module F A] [DecidableEq A]
    (C : DCS.Component F A) (x c : F) (event : Option (A × F) → Prop) :
    Pr{let k ← $ᵗ (Nonzero F)}[event (some (k.val • C.generator, k.val + c*x))] ≤
      Pr{let z ← oneShotSimulator C (x • C.generator) c}[event z] +
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have h := nonzero_event_le (fun k : F => event (some (k • C.generator, k + c*x)))
  refine h.trans (add_le_add ?_ le_rfl)
  have hmono :
      Pr{let k ← $ᵗ F}[k ≠ 0 ∧ event (some (k • C.generator, k + c*x))] ≤
      Pr{let k ← $ᵗ F}[event (oneShotOutput C (x • C.generator) c (k + c*x))] := by
    apply prEvent_mono
    intro k hk
    simpa only [oneShotOutput, DCS.Component.reconstruct,
      ite_eq_right (C.smul_ne_zero hk.1)] using hk.2
  refine hmono.trans (le_of_eq ?_)
  rw [oneShotSimulator, prEvent_map]
  exact SampleableType.prEvent_uniformSample_equiv (Equiv.addRight (c*x))
    (fun s => event (oneShotOutput C (x • C.generator) c s))

/-- For lossless probability computations, the complement turns a one-sided
bound on all events into the reverse bound. -/
theorem reverse_event_bound {V : Type} (p q : ProbComp V) (δ : ℝ≥0∞)
    (event : V → Prop)
    (hc : Pr{let v ← p}[¬ event v] ≤ Pr{let v ← q}[¬ event v] + δ) :
    Pr{let v ← q}[event v] ≤ Pr{let v ← p}[event v] + δ := by
  apply ENNReal.le_of_add_le_add_right (a := Pr{let v ← q}[¬ event v]) (prEvent_ne_top _)
  calc
    _ = 1 := by rw [prEvent_add_prEvent_not_eq_prEvent_true, prEvent_true_eq_one]
    _ = Pr{let v ← p}[event v] + Pr{let v ← p}[¬ event v] := by
      rw [prEvent_add_prEvent_not_eq_prEvent_true, prEvent_true_eq_one]
    _ ≤ Pr{let v ← p}[event v] + (Pr{let v ← q}[¬ event v] + δ) := add_le_add le_rfl hc
    _ = _ := by ac_rfl

theorem tv_le_of_event_bound {V : Type} (p q : ProbComp V) (δ : ℝ≥0∞)
    (h : ∀ event : V → Prop, Pr{let v ← p}[event v] ≤ Pr{let v ← q}[event v] + δ) :
    letI : MeasurableSpace V := ⊤
    measureETVDist p q ≤ δ := by
  let : MeasurableSpace V := ⊤
  unfold measureETVDist MeasureTheory.Measure.statEDist
  apply iSup_le
  intro s
  apply ENNReal.absDiff_le_iff.mpr
  constructor
  · simpa only [prEvent_eq_evalDist_of_discrete, Set.ofPred_mem_eq] using h (fun v => v ∈ s.val)
  · simpa only [prEvent_eq_evalDist_of_discrete, Set.ofPred_mem_eq] using
      reverse_event_bound p q δ (fun v => v ∈ s.val) (h (fun v => v ∉ s.val))

/-- Total variation form of the local nonzero simulation bound. It is stable
under arbitrary randomized continuations, as needed for adaptive game hops. -/
theorem oneShot_tv_le {A : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [AddCommGroup A] [Module F A] [DecidableEq A]
    (C : DCS.Component F A) (x c : F) :
    letI : MeasurableSpace (Option (A × F)) := ⊤
    measureETVDist
      ((fun k : Nonzero F => some (k.val • C.generator, k.val + c*x)) <$> ($ᵗ (Nonzero F)))
      (oneShotSimulator C (x • C.generator) c) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  apply tv_le_of_event_bound
  intro event
  simpa only [prEvent_map] using oneShot_event_le C x c event

end DualCurveSecurity.Sampling
