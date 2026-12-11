module

public import DualCurveSecurity.Strong.Second.LoggedSession
public import DualCurveSecurity.Strong.Second.Safety
public import DualCurveSecurity.Strong.Second.Probability

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed ENNReal
open DualCurveSecurity.SecondReduction

/-- Freshness uses every actual signing reply, as in the accepted SUF game. -/
def RawSuccess {A : Type} (honest : A) (z : LoggedResult A × State) : Prop :=
  z.1.2 = true ∧ (z.1.1.1.1 ≠ honest ∨
    SignatureAlg.signingLogContains (signingReplies z.1.1.2) z.1.1.1.2.1 z.1.1.1.2.2 = false)

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- One classification for the entire SUF-K event: no branch factor and no
separate charge for a late companion digest. -/
theorem raw_classification (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (hy : y ≠ 0)
    (r : Nonzero F₁ × (LoggedResult A₁ × State)) (hr : r ∈ support (fullRaw P adv y))
    (hs : RawSuccess (r.1.val • P.first.generator) r.2 ∨ r.2.2.badSim) :
    (projectRaw P y r).selected.isSome ∨ r.2.2.badSim ∨ r.2.2.collision ∨ r.2.2.late ∨
      ¬ r.2.2.first.values.Nodup ∨ (r.2.1.2 = true ∧ VerifierCell r.2.2) := by
  by_cases hb : r.2.2.badSim = true
  · exact Or.inr (Or.inl hb)
  by_cases hc : r.2.2.collision = true
  · exact Or.inr (Or.inr (Or.inl hc))
  by_cases hl : r.2.2.late = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl hl)))
  by_cases hn : r.2.2.first.values.Nodup
  · have hsuccess := hs.resolve_right hb
    have hout : projectRaw P y r ∈ support (main P adv y) := by
      apply support_simulateQ_subset primitiveImpl
      rw [← raw_main_projection, support_map]
      exact ⟨r, hr, rfl⟩
    have hi₂ := (main_invariant collisionRules collisionState_empty P adv y _ hout).2
      (Bool.eq_false_iff.mpr hc)
    have hi₁ := table_injective_of_nodup r.2.2.first hn
    rw [fullRaw] at hr
    obtain ⟨x₁, _, hr⟩ := mem_support_bind_peel _ _ hr
    obtain ⟨z, hz, hr⟩ := mem_support_bind_peel _ _ hr
    rw [mem_support_pure_iff] at hr
    subst r
    obtain ⟨before, hv⟩ := full_session_verify_support P adv x₁ y z hz hsuccess.1
    have hg := full_session_returnedGood P adv x₁ y hy z hz
    rcases verified_strong_selected_or_guess P (x₁.val • P.first.generator) z.1.1.1.1 y
      z.1.1.1.2.1 z.1.1.1.2.2 before z.2 (signingReplies z.1.1.2) hv hg hi₁ hi₂
      (Bool.eq_false_iff.mpr hb) (Bool.eq_false_iff.mpr hc) (Bool.eq_false_iff.mpr hl)
      hsuccess.2 with hsel | hguess
    · left
      have hv' : z.1.2 = true := hsuccess.1
      simpa only [projectRaw, hv'] using hsel
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsuccess.1, hguess⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn))))

theorem full_session_guess (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) :
    Pr{let z ← fullSession P adv x₁ y}[z.1.2 = true ∧ VerifierCell z.2] ≤
      (2^256 : ℝ≥0∞)⁻¹ := by
  rw [full_session_factor]
  apply prEvent_bind_le_of_forall_le_of_support
  intro r hr
  have hnv := simulateQ_run_preservesInv _ NoVerify (handler_noVerify P x₁ y)
    (adv.main (x₁.val • P.first.generator, y) x₁.val).withQueryLog {} noVerify_empty r
      (support_simulateQ_subset primitiveImpl _ hr)
  simpa only [bind_pure_comp, prEvent_map] using
    verify_guess P (r.1.1.1, y) r.1.1.2.1 r.1.1.2.2 r.2 hnv

theorem full_raw_guess (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    Pr{let r ← fullRaw P adv y}[r.2.1.2 = true ∧ VerifierCell r.2.2] ≤
      (2^256 : ℝ≥0∞)⁻¹ := by
  unfold fullRaw
  apply prEvent_bind_le_of_forall_le
  intro x₁
  simpa only [bind_pure_comp, prEvent_map] using full_session_guess P adv x₁ y

end DualCurveSecurity.Strong.Second
