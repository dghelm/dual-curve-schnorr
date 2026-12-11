module

public import DualCurveSecurity.Source.Reduction.LocalHazards
public import DualCurveSecurity.Freshness

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp ENNReal

/-- Raw VSRC inputs retain nonce predictability. Faithfulness suffices;
there is no surjectivity assumption on the abstract group. -/
theorem old_inner_input {F A : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup A] [Module F A] (C : Component F A)
    {w : Nat} (enc : PointEncoding A w) (p : A) (m : Bytes)
    (hp : p ≠ 0) (t : Managed.Table Cell) :
    Pr{let k ← $ᵗ (Nonzero F)}[(t.lookup (Source.innerInput enc (k.val • C.generator) p m)).isSome] ≤
      (t.keys.length : ℝ≥0∞) / ((Fintype.card F - 1 : Nat) : ℝ≥0∞) := by
  have hi : Function.Injective (fun k : Nonzero F => Source.innerInput enc (k.val • C.generator) p m) := by
    intro a b hab
    apply Subtype.ext
    have hs := (Source.innerInput_injective enc _ p _ p m m
      (C.smul_ne_zero a.property) hp (C.smul_ne_zero b.property) hp hab).1
    have hz : (a.val - b.val) • C.generator = 0 := by rw [sub_smul, sub_eq_zero]; exact hs
    exact sub_eq_zero.mp (C.faithful _ hz)
  apply (Managed.table_hit_le t _ (((Fintype.card F - 1 : Nat) : ℝ≥0∞)⁻¹) ?_).trans
    (le_of_eq (div_eq_mul_inv _ _).symm)
  intro b
  simpa only [Nat.card_eq_fintype_card, Sampling.nonzero_card] using
    SampleableType.prEvent_uniformSample_apply_eq_le hi b

def combineBySide (side : Survivor) (other target : Challenge) : Bytes :=
  match side with | .first => Source.combineInput target other | .second => Source.combineInput other target

/-- Either digest field alone gives an injective keyless combiner. -/
theorem old_combine_input (side : Survivor) (other : Challenge) (t : Managed.Table Cell) :
    Pr{let h ← $ᵗ Challenge}[(t.lookup (match side with
      | .first => Source.combineInput h other | .second => Source.combineInput other h)).isSome] ≤
      (t.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have hi : Function.Injective (fun h => match side with
      | .first => Source.combineInput h other | .second => Source.combineInput other h) := by
    intro a b hab
    cases side
    · exact (Source.combineInput_injective _ _ _ _ hab).1
    · exact (Source.combineInput_injective _ _ _ _ hab).2
  simpa only [div_eq_mul_inv, Nat.card_eq_fintype_card, challenge_card, Nat.cast_pow, Nat.cast_ofNat] using
    Managed.table_hit_le t _ ((2^256 : ℝ≥0∞)⁻¹) (fun b => by
      cases side <;> simpa only [Nat.card_eq_fintype_card, challenge_card, Nat.cast_pow, Nat.cast_ofNat] using
        SampleableType.prEvent_uniformSample_apply_eq_le hi b)

theorem HashStep.badSim {side adv b s z} (h : HashStep side adv b s z) : z.2.badSim = s.badSim := by
  cases h <;> rfl

theorem base_badSim (side : Survivor) (adv : Bool) (v : Bool) :
    QueryImpl.PreservesInv (baseImpl side adv) (fun s => s.badSim = v) := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · intro s hs z hz
    exact (answerHash_step side adv b s z hz).badSim.trans hs

/-- Inner evaluations cannot create a 64-byte entry at real widths. This is
why programming conflicts use the pre-sign cache, with no extra two cells. -/
theorem HashStep.lookup64 {side adv b s z} (h : HashStep side adv b s z)
    (hb : b.length ≠ 64) (input : Bytes) (hi : input.length = 64) :
    z.2.cache.lookup input = s.cache.lookup input :=
  h.other input (fun he => hb (he ▸ hi))

theorem recordInner_lookup64 (s : State) (b : Bytes) (h : Challenge) (fresh : Bool)
    (hb : b.length ≠ 64) (input : Bytes) (hi : input.length = 64) :
    (recordInner s b h fresh).cache.lookup input = s.cache.lookup input := by
  cases fresh
  · rfl
  · exact Managed.Table.lookup_insert_ne _ _ _ _ (fun he => hb (he ▸ hi))

theorem program_badSim (side : Survivor) (w : StoredReply) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((program side w).run s)}[z.2.badSim] =
      if (s.cache.lookup w.input).isSome then 1 else 0 := by
  cases hc : s.cache.lookup w.input with
  | none => rw [program_miss side s w hc]; simp [programState, recordCombine, hs]
  | some cell => rw [program_hit side s w (by simp [hc]), fail_run]; simp

end DualCurveSecurity.Source.Reduction
