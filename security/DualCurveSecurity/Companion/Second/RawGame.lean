module

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Companion.Second.AcceptedGame
public import DualCurveSecurity.Companion.Second.SigningOrigin
public import DualCurveSecurity.Companion.Second.Safety
public import DualCurveSecurity.Companion.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal

def fullSession (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) : ProbComp ((SessionResult A₁) × State) :=
  (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y))
    (session P adv (x₁.val • P.first.generator, y) x₁.val)).run {}

def fullRaw (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    ProbComp (Nonzero F₁ × ((SessionResult A₁) × State)) := do
  let x₁ ← Sampling.directNonzero RealEnvelope.n₁ (by decide)
  let z ← fullSession P adv x₁ y
  pure (x₁, z)

def projectRaw (P : Suite A₁ A₂) (y : A₂)
    (r : Nonzero F₁ × ((SessionResult A₁) × State)) : Output A₂ :=
  ⟨select P (r.2.1.1.1, y) r.2.1.1.2.1 r.2.1.1.2.2
    (r.2.1.2 && (decide (r.2.1.1.1 ≠ r.1.val • P.first.generator) ||
      !r.2.2.signed.contains r.2.1.1.2.1)) r.2.2, r.2.2⟩

theorem raw_main_projection (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    projectRaw P y <$> fullRaw P adv y = simulateQ primitiveImpl (main P adv y) := by
  simp [fullRaw, fullSession, projectRaw, main_sessions, sessionExperiment, map_bind]

theorem full_session_factor (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) : fullSession P adv x₁ y = (do
      let r ← simulateQ primitiveImpl ((simulateQ (handler P x₁ y)
        (adv.main (x₁.val • P.first.generator, y) x₁.val)).run {})
      let v ← simulateQ primitiveImpl ((simulateQ (baseImpl false)
        (P.verify (r.1.1, y) r.1.2.1 r.1.2.2)).run r.2)
      pure ((r.1, v.1), v.2)) := by
  rw [fullSession, ← QueryImpl.simulateQ_mapStateTBase_run, session_run]
  simp only [simulateQ_bind, simulateQ_pure]

theorem full_session_verify_support (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) (z : (SessionResult A₁) × State)
    (hz : z ∈ support (fullSession P adv x₁ y)) (hv : z.1.2 = true) :
    ∃ before, (true, z.2) ∈ support ((simulateQ (baseImpl false)
      (P.verify (z.1.1.1, y) z.1.1.2.1 z.1.1.2.2)).run before) := by
  rw [full_session_factor] at hz
  obtain ⟨r, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨v, hv', hz⟩ := mem_support_bind_peel _ _ hz
  rw [mem_support_pure_iff] at hz
  subst z
  refine ⟨r.2, ?_⟩
  have hr := support_simulateQ_subset primitiveImpl _ hv'
  simpa only [← hv] using hr

theorem raw_classification (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (hy : y ≠ 0)
    (r : Nonzero F₁ × ((SessionResult A₁) × State)) (hr : r ∈ support (fullRaw P adv y))
    (hs : RawSuccess (r.1.val • P.first.generator) r.2 ∨ r.2.2.badSim) :
    (projectRaw P y r).selected.isSome ∨ r.2.2.badSim ∨ r.2.2.collision ∨ r.2.2.late ∨
      (r.2.1.2 = true ∧ VerifierCell r.2.2) := by
  by_cases hb : r.2.2.badSim = true
  · exact Or.inr (Or.inl hb)
  by_cases hc : r.2.2.collision = true
  · exact Or.inr (Or.inr (Or.inl hc))
  by_cases hl : r.2.2.late = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl hl)))
  have hsuccess : RawSuccess (r.1.val • P.first.generator) r.2 := hs.resolve_right hb
  have hout : projectRaw P y r ∈ support (main P adv y) := by
    apply support_simulateQ_subset primitiveImpl
    rw [← raw_main_projection, support_map]
    exact ⟨r, hr, rfl⟩
  have hg := main_signingGood P adv y hy (projectRaw P y r) hout
  have hn := main_no_collision P adv y (projectRaw P y r) hout (Bool.eq_false_iff.mpr hc)
  have hsr := hr
  rw [fullRaw, mem_support_bind_iff] at hsr
  obtain ⟨x₁, _, hsr⟩ := hsr
  obtain ⟨z, hz, hsr⟩ := mem_support_bind_peel _ _ hsr
  rw [mem_support_pure_iff] at hsr
  subst r
  obtain ⟨before, hv⟩ := full_session_verify_support P adv x₁ y z hz hsuccess.1
  have hk : SigningKeys (HonestInput P (x₁.val • P.first.generator, y)) z.2 := by
    have hsupp := hz
    rw [fullSession, ← QueryImpl.simulateQ_mapStateTBase_run] at hsupp
    exact simulateQ_run_preservesInv _ _ (session_signingKeys P x₁ y) _ {}
      (signingKeys_empty _) z (support_simulateQ_subset primitiveImpl _ hsupp)
  have hclass := verified_K_selected_or_guess P (x₁.val • P.first.generator) z.1.1.1 y
    (P.first.smul_ne_zero x₁.property) z.1.1.2.1 z.1.1.2.2 before z.2 hv hk hg hn (Bool.eq_false_iff.mpr hb)
    (Bool.eq_false_iff.mpr hc) (Bool.eq_false_iff.mpr hl) hsuccess.2
  rcases hclass with hsel | hguess
  · left
    have hgate : (z.1.2 && (decide (z.1.1.1 ≠ x₁.val • P.first.generator) ||
        !z.2.signed.contains z.1.1.2.1)) = true := by
      apply Bool.and_eq_true_iff.mpr
      refine ⟨hsuccess.1, ?_⟩
      simpa using hsuccess.2
    change (select P (z.1.1.1, y) z.1.1.2.1 z.1.1.2.2 _ z.2).isSome
    simpa only [hgate] using hsel
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsuccess.1, hguess⟩)))

theorem full_session_guess (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) :
    Pr{let z ← fullSession P adv x₁ y}[z.1.2 = true ∧ VerifierCell z.2] ≤
      (2^256 : ℝ≥0∞)⁻¹ := by
  rw [full_session_factor]
  apply prEvent_bind_le_of_forall_le_of_support
  intro r hr
  have hnv := simulateQ_run_preservesInv _ NoVerify (handler_noVerify P x₁ y)
    (adv.main (x₁.val • P.first.generator, y) x₁.val) {} noVerify_empty r
      (support_simulateQ_subset primitiveImpl _ hr)
  simpa only [bind_pure_comp, prEvent_map] using
    verify_guess P (r.1.1, y) r.1.2.1 r.1.2.2 r.2 hnv

theorem full_raw_guess (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    Pr{let r ← fullRaw P adv y}[r.2.1.2 = true ∧ VerifierCell r.2.2] ≤
      (2^256 : ℝ≥0∞)⁻¹ := by
  unfold fullRaw
  apply prEvent_bind_le_of_forall_le
  intro x₁
  simpa only [bind_pure_comp, prEvent_map] using full_session_guess P adv x₁ y


end DualCurveSecurity.Companion.Second
