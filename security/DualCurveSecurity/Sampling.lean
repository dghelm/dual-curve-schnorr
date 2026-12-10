module

public import DualCurveSecurity.Parameters
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section
namespace DualCurveSecurity.Sampling
open OracleComp ENNReal

variable {F A : Type} [Field F] [Fintype F] [DecidableEq F]

instance (a : F) : Nonempty {s : F // s ≠ a} := ⟨⟨a + 1, by simp⟩⟩

/-- Exact response space when the honest nonce is nonzero. In particular the
simulated response is not uniform on the entire field. -/
def responseEquiv (x c : F) : Nonzero F ≃ {s : F // s ≠ c*x} where
  toFun k := ⟨k.val + c*x, by simpa using k.property⟩
  invFun s := ⟨s.val - c*x, sub_ne_zero.mpr s.property⟩
  left_inv k := by ext; simp
  right_inv s := by ext; simp

/-- This simulation knows the excluded response, so is a distribution lemma,
not an efficient signer without the surviving secret. -/
theorem response_uniform (x c : F) :
    letI : SampleableType {s : F // s ≠ c*x} := SampleableType.ofFintype _
    responseEquiv x c <$> ($ᵗ (Nonzero F)) =ᵈ ($ᵗ {s : F // s ≠ c*x}) := by
  let : SampleableType {s : F // s ≠ c*x} := SampleableType.ofFintype _
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective (responseEquiv x c).bijective

/-- Joint commitment/response law for a fixed external field challenge with
nonzero nonces. This does not inherit ordinary Schnorr's full-field HVZK. -/
theorem nonzero_transcript [AddCommGroup A] [Module F A]
    (C : DCS.Component F A) (x c : F) (event : A × F → Prop) :
    letI : SampleableType {s : F // s ≠ c*x} := SampleableType.ofFintype _
    Pr{let k ← $ᵗ (Nonzero F)}[event (k.val • C.generator, k.val + c*x)] =
      Pr{let s ← $ᵗ {s : F // s ≠ c*x}}[
        event (s.val • C.generator - c • (x • C.generator), s.val)] := by
  let : SampleableType {s : F // s ≠ c*x} := SampleableType.ofFintype _
  have h := SampleableType.prEvent_uniformSample_equiv (responseEquiv x c)
    (fun s => event (s.val • C.generator - c • (x • C.generator), s.val))
  simpa only [responseEquiv, Equiv.coe_fn_mk, DCS.Component.reconstruct] using h

def oneShotOutput [AddCommGroup A] [Module F A] [DecidableEq A]
    (C : DCS.Component F A) (p : A) (c s : F) : Option (A × F) :=
  let r := s • C.generator - c • p
  if r = 0 then none else some (r, s)

/-- The algebraic simulator samples a full-field response and aborts at the
identity. Its program requires no surviving secret or discrete-log solution. -/
noncomputable def oneShotSimulator [AddCommGroup A] [Module F A] [DecidableEq A]
    [SampleableType F] (C : DCS.Component F A) (p : A) (c : F) : ProbComp (Option (A × F)) :=
  oneShotOutput C p c <$> ($ᵗ F)

theorem nonzero_card : Fintype.card (Nonzero F) = Fintype.card F - 1 := by
  classical
  simp [Nonzero, Fintype.card_subtype_compl]

/-- Honest public keys/nonces have no identity point and are uniform over
nonidentity points when the generator action is bijective. -/
noncomputable def nonzeroActionEquiv [AddCommGroup A] [Module F A] (C : DCS.Component F A)
    (hcyc : Function.Bijective (fun x : F => x • C.generator)) :
    Nonzero F ≃ {r : A // r ≠ 0} where
  toFun x := ⟨x.val • C.generator, C.smul_ne_zero x.property⟩
  invFun r :=
    ⟨(Equiv.ofBijective _ hcyc).symm r.val, by
      intro h
      have hh := (Equiv.ofBijective _ hcyc).apply_symm_apply r.val
      change ((Equiv.ofBijective _ hcyc).symm r.val) • C.generator = r.val at hh
      rw [h, zero_smul] at hh
      exact r.property hh.symm⟩
  left_inv x := by ext; exact (Equiv.ofBijective _ hcyc).symm_apply_apply x.val
  right_inv r := by ext; exact (Equiv.ofBijective _ hcyc).apply_symm_apply r.val

/-- The correct nonzero-nonce commitment predictability, derived afresh. -/
theorem commitment_predictability [AddCommGroup A] [Module F A] [DecidableEq A]
    (C : DCS.Component F A)
    (hcyc : Function.Bijective (fun x : F => x • C.generator)) (r : A) :
    Pr{let k ← $ᵗ (Nonzero F)}[k.val • C.generator = r] ≤
      ((Fintype.card F - 1 : Nat) : ℝ≥0∞)⁻¹ := by
  classical
  by_cases hr : r = 0
  · subst r
    have hzero : Pr{let k ← $ᵗ (Nonzero F)}[k.val • C.generator = 0] = 0 :=
      (SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr fun k => C.smul_ne_zero k.property
    rw [hzero]
    exact bot_le
  · let k := (nonzeroActionEquiv C hcyc).symm ⟨r, hr⟩
    have he : ∀ v : Nonzero F, v.val • C.generator = r ↔ v = k := by
      intro v
      have hk : k.val • C.generator = r :=
        congrArg Subtype.val ((nonzeroActionEquiv C hcyc).apply_symm_apply ⟨r, hr⟩)
      constructor
      · intro hv
        exact Subtype.ext (hcyc.1 (hv.trans hk.symm))
      · rintro rfl
        exact hk
    simp_rw [he]
    rw [SampleableType.prEvent_uniformSample_eq_singleton, nonzero_card]

omit [DecidableEq F] in
/-- The one-shot full-field simulator's identity abort probability. It is
unconditioned, for every fixed challenge/public key. -/
theorem identity_abort [AddCommGroup A] [Module F A] [Fintype A] [SampleableType F]
    (C : DCS.Component F A)
    (hcyc : Function.Bijective (fun x : F => x • C.generator)) (p : A) (c : F) :
    Pr{let s ← $ᵗ F}[s • C.generator - c • p = 0] = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let : SampleableType A := SampleableType.ofFintype _
  have h := SampleableType.prEvent_uniformSample_comp_of_bijective
    ((Equiv.subRight (c • p)).bijective.comp hcyc) (fun a : A => a = 0)
  have hcard : Fintype.card F = Fintype.card A := Fintype.card_of_bijective hcyc
  simpa only [Function.comp_apply, Equiv.subRight_apply,
    SampleableType.prEvent_uniformSample_eq_singleton, hcard] using h

omit [DecidableEq F] in
theorem oneShotSimulator_abort [AddCommGroup A] [Module F A] [DecidableEq A]
    [Fintype A] [SampleableType F] (C : DCS.Component F A)
    (hcyc : Function.Bijective (fun x : F => x • C.generator)) (p : A) (c : F) :
    Pr{let out ← oneShotSimulator C p c}[out = none] = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  calc
    _ = Pr{let s ← $ᵗ F}[s • C.generator - c • p = 0] := by
      rw [oneShotSimulator, prEvent_map]
      apply prEvent_congr
      intro s
      by_cases hz : s • C.generator - c • p = 0 <;> simp [oneShotOutput, hz]
    _ = _ := identity_abort C hcyc p c

omit [DecidableEq F] in
/-- Every non-abort atom has exactly full-field mass. Together with the
nonzero transcript law and abort formula, this exposes the sampling loss
instead of assuming full-field perfect HVZK. -/
theorem oneShotSimulator_mass [AddCommGroup A] [Module F A] [DecidableEq A]
    [SampleableType F] (C : DCS.Component F A) (p r : A) (c s : F) :
    Pr{let out ← oneShotSimulator C p c}[out = some (r, s)] =
      if r = s • C.generator - c • p ∧ r ≠ 0 then (Fintype.card F : ℝ≥0∞)⁻¹ else 0 := by
  have he (t : F) : oneShotOutput C p c t = some (r, s) ↔
      t = s ∧ r = s • C.generator - c • p ∧ r ≠ 0 := by
    by_cases hz : t • C.generator - c • p = 0
    · simp [oneShotOutput, hz]
      aesop
    · simp only [oneShotOutput, hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hr, rfl⟩
        exact ⟨rfl, hr.symm, hr ▸ hz⟩
      · rintro ⟨rfl, hr, _⟩
        exact ⟨hr.symm, rfl⟩
  rw [oneShotSimulator, prEvent_map]
  simp_rw [he]
  by_cases hr : r = s • C.generator - c • p ∧ r ≠ 0
  · rw [ite_eq_left hr]
    calc
      _ = Pr{let t ← $ᵗ F}[t = s] := by
        apply prEvent_congr
        intro t
        exact ⟨And.left, fun ht => ⟨ht, hr⟩⟩
      _ = _ := SampleableType.prEvent_uniformSample_eq_singleton s
  · rw [ite_eq_right hr]
    exact (SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr fun _ ht => hr ht.2

end DualCurveSecurity.Sampling
