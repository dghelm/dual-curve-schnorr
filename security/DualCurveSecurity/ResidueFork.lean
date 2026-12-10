module

public import DualCurveSecurity.Parameters
public import VCVio.CryptoFoundations.ReplayFork
import VCVio.OracleComp.EvalDist.Measure

/-! # Residue-aware contextual forking (Lemma F, security-proof §3)

The rich VCVio witness retains the selected occurrence and its two completions.
Filtering it by the residues leaves the contextual replay schedule intact.
Probabilities use VCVio's truncated subtraction in `ℝ≥0∞`.
-/

@[expose] public section
namespace DualCurveSecurity.ResidueFork

open OracleSpec OracleComp Finset ENNReal
open scoped PFunctor
attribute [local implicit_reducible] PFunctor.Idx

variable {ι α F : Type} {spec : OracleSpec ι} [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (cf : α → Option (Fin (qb i + 1)))
    (φ : spec.Range i → F) [DecidableEq F]

/-- Preserve the common prefix, both completions and their shared selector label
for extraction when the two focused answers have different residues. -/
def residueFork : OracleComp spec (Option (ContextForkWitness main qb i)) :=
  (Option.filter fun w => decide (φ w.view.firstAnswer ≠ φ w.view.secondAnswer)) <$>
    contextForkWitness main qb i cf

private def sameResidue : Option (ContextForkWitness main qb i) → Prop
  | none => False
  | some w => φ w.view.firstAnswer = φ w.view.secondAnswer

variable [OracleSpec.AnswerMeasure spec] [OracleSpec.AnswerMeasure.IsUniformAt spec i]
    [Fintype (spec.Range i)]

omit [DecidableEq ι] [OracleSpec.AnswerMeasure spec] [OracleSpec.AnswerMeasure.IsUniformAt spec i] in
/-- The first path already determines one member of its residue fiber. The raw
fork has excluded that member, so only the remaining members count as losses. -/
private theorem otherAnswers_le (a : spec.Range i) (μ : ℕ)
    (hfiber : ∀ r, (univ.filter fun b => φ b = r).card ≤ μ) :
    (univ.filter fun b => b ≠ a ∧ φ b = φ a).card ≤ μ - 1 := by
  let fiber := univ.filter fun b => φ b = φ a
  have hmem : a ∈ fiber := by simp [fiber]
  have herase : (univ.filter fun b => b ≠ a ∧ φ b = φ a) = fiber.erase a := by
    ext b
    simp [fiber]
  rw [herase, card_erase_of_mem hmem]
  exact Nat.sub_le_sub_right (hfiber _) 1

private theorem collision_le (μ : ℕ)
    (hfiber : ∀ r, (univ.filter fun b => φ b = r).card ≤ μ) :
    Pr{let r ← contextForkWitness main qb i cf}[sameResidue main qb i φ r] ≤
      Pr{let x ← main}[(cf x).isSome] * ((μ - 1 : ℕ) / (Fintype.card (spec.Range i) : ℝ≥0∞)) := by
  classical
  have hpaths : (PFunctor.FreeM.output main <$> PFunctor.FreeM.withPath main :
      OracleComp spec α) = main := PFunctor.FreeM.map_output_withPath main
  conv_rhs => rw [← hpaths, prEvent_map]
  rw [contextForkWitness, PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy,
    PFunctor.FreeM.Cursor.filterMapLocateAndForkBy_eq_bind_complete]
  refine prEvent_bind_le_prEvent_mul_of_forall_le (replayFirstPath main) _ _ _ ?_ ?_
  · intro path hselected
    rcases hcf : cf (PFunctor.FreeM.output main path) with _ | s
    · simp [hcf] at hselected
    · dsimp only
      rcases PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s.val with _ | loc
      · exact (prEvent_pure _ _).trans_le (by simp [sameResidue])
      · dsimp only
        let a := loc.completion.answer
        change Pr{let r ← _ <$> Cursor.completeOccurrence loc.occurrence}[_] ≤ _
        rw [prEvent_map]
        calc
          _ ≤ Pr{let c ← Cursor.completeOccurrence loc.occurrence}[c.answer ≠ a ∧ φ c.answer = φ a] := by
            apply prEvent_mono
            intro c h
            simp only [acceptContextForkWitness] at h
            split at h
            next hraw =>
              refine ⟨fun heq => ?_, h.symm⟩
              change c.answer = loc.completion.answer at heq
              simp [classifyForkView, PFunctor.FreeM.Cursor.ForkView.firstAnswer,
                PFunctor.FreeM.Cursor.ForkView.secondAnswer, heq] at hraw
            next => exact False.elim h
          _ = ((univ.filter fun b => b ≠ a ∧ φ b = φ a).card : ℝ≥0∞) / Fintype.card (spec.Range i) := by
            rw [prEvent_answer_completeOccurrence loc.occurrence (fun b => b ≠ a ∧ φ b = φ a),
              prEvent_query_eq_card_div]
          _ ≤ _ := by
            gcongr
            exact otherAnswers_le i φ a μ hfiber
  · intro path hfailed
    cases heq : cf (PFunctor.FreeM.output main path) with
    | none => exact (prEvent_pure _ _).trans (by simp [sameResidue])
    | some s => simp [heq] at hfailed

/-- Lemma F. A selected output names an actual focus occurrence (zero-based in
VCVio); the number of selector slots is `qb i + 1`. Only the focus is uniform.
Any upper bound on the sizes of the fibers suffices. -/
theorem le_prEvent_residueFork (μ : ℕ)
    (hfiber : ∀ r, (univ.filter fun b => φ b = r).card ≤ μ)
    (hreach : PathCfReachable main qb i cf) :
    let acc := Pr{let x ← main}[(cf x).isSome]
    acc * (acc / ((qb i + 1 : ℕ) : ℝ≥0∞) - μ / (Fintype.card (spec.Range i) : ℝ≥0∞)) ≤
      Pr{let r ← residueFork main qb i cf φ}[r.isSome] := by
  classical
  let acc := Pr{let x ← main}[(cf x).isSome]
  let M : ℝ≥0∞ := Fintype.card (spec.Range i)
  let q : ℝ≥0∞ := (qb i + 1 : ℕ)
  let source := contextForkWitness main qb i cf
  let good := fun (r : Option (ContextForkWitness main qb i)) =>
    (r.filter fun w => decide (φ w.view.firstAnswer ≠ φ w.view.secondAnswer)).isSome = true
  have hraw : acc * (acc / q - M⁻¹) ≤ Pr{let r ← source}[r.isSome] := by
    have herase : Pr{let r ← contextFork main qb i cf}[r.isSome] =
        Pr{let r ← source}[r.isSome] := by
      change Pr{let r ← Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs <$> source}[r.isSome] = _
      simp only [prEvent_map, Option.isSome_map]
    have h := (le_prEvent_isSome_contextFork main qb i cf hreach).trans_eq herase
    simpa only [acc, q, M, prEvent_isSome_eq_sum main cf] using h
  have hsplit : Pr{let r ← source}[r.isSome] ≤
      Pr{let r ← source}[good r] + Pr{let r ← source}[sameResidue main qb i φ r] := by
    refine (prEvent_mono source _ _ ?_).trans (prEvent_or_le _ _ _)
    rintro (_ | w) h
    · cases h
    · by_cases heq : φ w.view.firstAnswer = φ w.view.secondAnswer
      · exact Or.inr heq
      · exact Or.inl (by simp [good, heq])
  have hμ : 1 ≤ μ := by
    let : MeasurableSpace (spec.Range i) := ⊤
    obtain ⟨a⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (AnswerMeasure.toMeasure (spec := spec) i)
    exact (card_pos.mpr ⟨a, by simp⟩).trans_le (hfiber (φ a))
  have hfee : (μ : ℝ≥0∞) / M = M⁻¹ + ((μ - 1 : ℕ) : ℝ≥0∞) / M := by
    conv_lhs => rw [← Nat.sub_add_cancel hμ, Nat.cast_add]
    simp [div_eq_mul_inv, add_mul, add_comm]
  have hfin : acc ≠ ⊤ := ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)
  change acc * (acc / q - μ / M) ≤ _
  rw [hfee, tsub_add_eq_tsub_tsub, ENNReal.mul_sub (fun _ _ => hfin), residueFork, prEvent_map]
  exact tsub_le_iff_right.mpr <| hraw.trans <| hsplit.trans <|
    add_le_add le_rfl (collision_le main qb i cf φ μ hfiber)

open DCS

/-- For a fixed secp256k1 remainder, the quotient by the order determines
the challenge. Its only possible values are 0 and 1. -/
theorem secp256k1_fiber_le_two (r : F₁) :
    (univ.filter fun e : Challenge => RealEnvelope.reduce₁ e = r).card ≤ 2 := by
  let quotient (e : Challenge) : Fin 2 :=
    ⟨e.value / RealEnvelope.n₁, (Nat.div_lt_iff_lt_mul (by decide)).mpr <|
      (challengeEquiv e).isLt.trans_le (by decide)⟩
  calc
    _ ≤ (univ : Finset (Fin 2)).card := by
      apply card_le_card_of_injOn quotient (fun _ _ => mem_univ _)
      intro e he f hf hq
      have heq := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
      have hmod : e.value % RealEnvelope.n₁ = f.value % RealEnvelope.n₁ := by
        simpa only [RealEnvelope.reduce₁, ZMod.val_natCast] using congrArg ZMod.val heq
      have hdiv : e.value / RealEnvelope.n₁ = f.value / RealEnvelope.n₁ := congrArg Fin.val hq
      apply challengeEquiv.injective
      apply Fin.ext
      change e.value = f.value
      calc
        _ = _ := (Nat.mod_add_div e.value RealEnvelope.n₁).symm
        _ = _ := by rw [hmod, hdiv, Nat.mod_add_div]
    _ = 2 := by simp

/-- Lemma F for the real first residue, with an explicit identification of the
focused answer type with the suite's raw 32-byte challenge. -/
theorem le_prEvent_secp256k1_residueFork (raw : spec.Range i ≃ Challenge)
    (hreach : PathCfReachable main qb i cf) :
    let acc := Pr{let x ← main}[(cf x).isSome]
    acc * (acc / ((qb i + 1 : ℕ) : ℝ≥0∞) - 2 / (2 ^ 256 : ℝ≥0∞)) ≤
      Pr{let r ← residueFork main qb i cf (RealEnvelope.reduce₁ ∘ raw)}[r.isSome] := by
  have hcard := (Fintype.card_congr raw).trans challenge_card
  have h := le_prEvent_residueFork main qb i cf (RealEnvelope.reduce₁ ∘ raw) 2 (fun r => ?_) hreach
  · simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using h
  · refine (card_le_card_of_injOn raw ?_ raw.injective.injOn).trans (secp256k1_fiber_le_two r)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

end DualCurveSecurity.ResidueFork
