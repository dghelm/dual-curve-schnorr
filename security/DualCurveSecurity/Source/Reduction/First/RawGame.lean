module

public import DualCurveSecurity.Source.Reduction.First.AcceptedGame
public import DualCurveSecurity.Source.Reduction.First.Classification
public import DualCurveSecurity.Source.Reduction.First.PreVerification
public import DualCurveSecurity.Source.Reduction.First.CacheShape
public import DualCurveSecurity.Source.Reduction.VerificationGuess
public import DualCurveSecurity.Source.Reduction.TargetCount

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def fullSession (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (x : Nonzero F₂) (y : A₁) :
    ProbComp (SessionResult A₂ × State) :=
  (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x y)) (session P adv (y, x.val • P.second.generator) x.val)).run {}

def fullRaw (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    ProbComp (Nonzero F₂ × (SessionResult A₂ × State)) := do
  let x ← Sampling.directNonzero RealEnvelope.n₂ (by decide)
  let z ← fullSession P adv x y
  pure (x, z)

def projectRaw (P : Parameters A₁ A₂) (y : A₁)
    (r : Nonzero F₂ × (SessionResult A₂ × State)) : Output A₁ :=
  ⟨select P (y, r.2.1.1.1) r.2.1.1.2.1 r.2.1.1.2.2 r.2.1.2 r.2.2, r.2.2⟩

theorem raw_main_projection (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    projectRaw P y <$> fullRaw P adv y = simulateQ primitiveImpl (main P adv y) := by
  simp [fullRaw, fullSession, projectRaw, main_sessions, sessionExperiment, map_bind]

theorem full_session_factor (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (x : Nonzero F₂) (y : A₁) :
    fullSession P adv x y = (do
      let r ← simulateQ primitiveImpl ((simulateQ (handler P x y) (adv.main (y, x.val • P.second.generator) x.val)).run {})
      let v ← simulateQ primitiveImpl ((simulateQ (baseImpl .first false)
        (Source.verify P (y, r.1.1) r.1.2.1 r.1.2.2)).run r.2)
      pure ((r.1, v.1), v.2)) := by
  rw [fullSession, ← QueryImpl.simulateQ_mapStateTBase_run, session_factor]
  simp only [simulateQ_bind, simulateQ_pure]

theorem full_session_verify_support (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (x : Nonzero F₂) (y : A₁)
    (z : SessionResult A₂ × State) (hz : z ∈ support (fullSession P adv x y)) (hv : z.1.2 = true) :
    ∃ before, (true, z.2) ∈ support ((simulateQ (baseImpl .first false)
      (Source.verify P (y, z.1.1.1) z.1.1.2.1 z.1.1.2.2)).run before) := by
  rw [full_session_factor] at hz
  obtain ⟨r, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨v, hv', hz⟩ := mem_support_bind_peel _ _ hz
  rw [mem_support_pure_iff] at hz
  subst z
  refine ⟨r.2, ?_⟩
  have hr := support_simulateQ_subset primitiveImpl _ hv'
  simpa only [← hv] using hr

theorem full_session_returned (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (x : Nonzero F₂) (y : A₁)
    (hy : y ≠ 0) (z : SessionResult A₂ × State) (hz : z ∈ support (fullSession P adv x y)) :
    ReturnedGood P (y, x.val • P.second.generator) z.2 := by
  have h : QueryImpl.PreservesInv (sessionImpl P x y) (ReturnedGood P (y, x.val • P.second.generator)) := by
    apply QueryImpl.PreservesInv.add (handler_returnedGood P x y hy)
    intro r
    exact simulateQ_run_preservesInv _ _ (base_returnedGood P _ .first false) _
  rw [fullSession, ← QueryImpl.simulateQ_mapStateTBase_run] at hz
  exact simulateQ_run_preservesInv _ _ h _ {} (returnedGood_empty P _) z
    (support_simulateQ_subset primitiveImpl _ hz)

/-- ONE pointwise inclusion combines changed-key and fresh-message wins.
The globally shared collision flag excludes every programmed-cell K win. -/
theorem raw_classification (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) (hy : y ≠ 0)
    (r : Nonzero F₂ × (SessionResult A₂ × State)) (hr : r ∈ support (fullRaw P adv y))
    (hs : RawSuccess (r.1.val • P.second.generator) r.2 ∨ r.2.2.badSim) :
    (projectRaw P y r).selected.isSome ∨ r.2.2.badSim ∨ oracleBad r.2.2 ∨
      (r.2.1.2 = true ∧ VerifierCell r.2.2) := by
  by_cases hb : r.2.2.badSim = true
  · exact Or.inr (Or.inl hb)
  by_cases hc : r.2.2.collision = true
  · exact Or.inr (Or.inr (Or.inl (by simp [oracleBad, hc])))
  by_cases hl : r.2.2.late = true
  · exact Or.inr (Or.inr (Or.inl (by simp [oracleBad, hl])))
  have hw : RawSuccess (r.1.val • P.second.generator) r.2 := hs.resolve_right hb
  have hout : projectRaw P y r ∈ support (main P adv y) := by
    apply support_simulateQ_subset primitiveImpl
    rw [← raw_main_projection, support_map]
    exact ⟨r, hr, rfl⟩
  have hi := main_no_collision P adv y (projectRaw P y r) hout (Bool.eq_false_iff.mpr hc)
  have hn := main_noInner64 P adv y (projectRaw P y r) hout
  rw [fullRaw] at hr
  obtain ⟨x, _, hr⟩ := mem_support_bind_peel _ _ hr
  obtain ⟨z, hz, hr⟩ := mem_support_bind_peel _ _ hr
  rw [mem_support_pure_iff] at hr
  subst r
  obtain ⟨before, hv⟩ := full_session_verify_support P adv x y z hz hw.1
  have hg := full_session_returned P adv x y hy z hz
  have hclass := verified_K_selected_or_guess P (x.val • P.second.generator) z.1.1.1 y
    z.1.1.2.1 z.1.1.2.2 before z.2 hv hg hi hn (Bool.eq_false_iff.mpr hb)
    (Bool.eq_false_iff.mpr hc) (Bool.eq_false_iff.mpr hl) hw.2
  rcases hclass with hsel | hguess
  · left
    change (select P (y, z.1.1.1) z.1.1.2.1 z.1.1.2.2 z.1.2 z.2).isSome
    rw [hw.1]
    exact hsel
  · exact Or.inr (Or.inr (Or.inr ⟨hw.1, hguess⟩))

theorem full_session_guess (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (x : Nonzero F₂) (y : A₁) :
    Pr{let z ← fullSession P adv x y}[z.1.2 = true ∧ VerifierCell z.2] ≤ (2^256 : ℝ≥0∞)⁻¹ := by
  rw [full_session_factor]
  apply prEvent_bind_le_of_forall_le_of_support
  intro r hr
  have hnv := simulateQ_run_preservesInv _ NoVerify (handler_adversary_invariant noVerifyRules P x y)
    (adv.main (y, x.val • P.second.generator) x.val) {} noVerify_empty r (support_simulateQ_subset primitiveImpl _ hr)
  simpa only [bind_pure_comp, prEvent_map, VerifierCell, FreshVerifierCell] using
    verify_guess .first P (y, r.1.1) r.1.2.1 r.1.2.2 r.2 hnv

theorem full_raw_guess (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) :
    Pr{let r ← fullRaw P adv y}[r.2.1.2 = true ∧ VerifierCell r.2.2] ≤ (2^256 : ℝ≥0∞)⁻¹ := by
  unfold fullRaw
  apply prEvent_bind_le_of_forall_le
  intro x
  simpa only [bind_pure_comp, prEvent_map] using full_session_guess P adv x y

end DualCurveSecurity.Source.Reduction.First
