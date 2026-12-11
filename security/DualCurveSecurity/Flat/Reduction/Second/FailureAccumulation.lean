module

public import DualCurveSecurity.Flat.Reduction.Second.FailureStats
public import DualCurveSecurity.Flat.Reduction.Second.Session
public import DualCurveSecurity.Flat.Reduction.Invariants
public import DualCurveSecurity.Flat.Reduction.Second.Invariants
public import DualCurveSecurity.Accumulation

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem session_sign_bound (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x : F₁)
    (qs : Nat) (hs : IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    IsQueryBoundP (session P adv pk x) (sessionSign (A₁ := A₁) (A₂ := A₂)) qs := by
  have he : IsQueryBoundP (simulateQ (adversaryEmbed (A₁ := A₁) (A₂ := A₂)) (adv.main pk x))
      (sessionSign (A₁ := A₁) (A₂ := A₂)) qs :=
    hs.simulateQ_of_step (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  unfold session
  apply isQueryBoundP_bind (m := 0) he
  intro r _
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using
    (show IsQueryBoundP (HasQuery.query (spec := SessionSpec A₁ A₂)
      (.inr ((r.1, pk.2), r.2.1, r.2.2)))
      (sessionSign (A₁ := A₁) (A₂ := A₂)) 0 by simp [HasQuery.query])

theorem session_definition_mono (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (q : (SessionSpec A₁ A₂).Domain) (s : State) (z : (SessionSpec A₁ A₂).Range q × State)
    (hz : z ∈ support ((sessionImpl P x y q).run s)) : definitions s ≤ definitions z.2 := by
  have h : QueryImpl.PreservesInv (sessionImpl P x y) (fun t => definitions s ≤ definitions t) := by
    rintro ((q | m) | r)
    · intro st hst w hw
      cases q with
      | inl n =>
        have he : w.2 = st := by
          change w ∈ support ((fun u => (u,st)) <$> (HasQuery.query (spec := FocusSpec) (.inl n) : OracleComp FocusSpec _)) at hw
          rw [support_map] at hw
          obtain ⟨_,_,rfl⟩ := hw
          rfl
        simpa only [he] using hst
      | inr input => exact hst.trans (hash_definition_mono (answerHash_step true input st w hw))
    · exact sign_protocol (floor_rules (definitions s)) P x y m
    · apply simulateQ_run_preservesInv
      rintro (n | input)
      · exact StateT.preservesInv_monadLift _ _
      · intro st hst w hw
        exact hst.trans (hash_definition_mono (answerHash_step false input st w hw))
  exact h q s le_rfl z hz

theorem session_free_fault (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂)
    (q : (SessionSpec A₁ A₂).Domain) (hq : ¬ sessionSign q) (v : Bool) :
    StateT.PreservesInv (sessionImpl P x y q) (fun s => s.badSim = v) := by
  rcases q with (q | m) | r
  · exact base_badSim true v q
  · exact (hq trivial).elim
  · exact simulateQ_run_preservesInv _ _ (base_badSim false v) _

/-- Adaptive accumulation uses a monotone terminal definition cap, not a
conditional distribution of an accepted or successful transcript. -/
theorem session_failure_bounded (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x : Nonzero F₁) (target : Nonzero F₂) (qs cap : Nat)
    (hs : IsQueryBoundP (adv.main (x.val • P.first.generator, target.val • P.second.generator) x.val) Flat.signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase
      (sessionImpl P x (target.val • P.second.generator)))
      (session P adv (x.val • P.first.generator, target.val • P.second.generator) x.val)).run {}}[
        z.2.badSim ∧ definitions z.2 ≤ cap] ≤
      (qs : ℝ≥0∞) * ((RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
        (cap : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞)) := by
  let y := target.val • P.second.generator
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x y)
  let bad := fun s : State => s.badSim = true ∧ definitions s ≤ cap
  let charge := (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
    (cap : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞)
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ sessionSign q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) = 0 ∧ ¬ bad z.2 := by
    intro q s hq _ hb z hz
    have hr := support_simulateQ_subset primitiveImpl _ hz
    have hg := session_definition_mono P x y q s z hr
    have hf := session_free_fault P x y q hq s.badSim s rfl z hr
    exact ⟨rfl, fun h => hb ⟨hf.symm.trans h.1, hg.trans h.2⟩⟩
  have hcnt : ∀ q s, sessionSign q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) ≤ 0+1 := by intros; omega
  have hcharged : ∀ q s, sessionSign q → True → ¬ bad s →
      Pr{let z ← (impl q).run s}[bad z.2] ≤ charge := by
    intro q s hq _ hb
    by_cases hcap : definitions s ≤ cap
    · have hf : s.badSim = false := Bool.eq_false_iff.mpr (fun h => hb ⟨h, hcap⟩)
      refine (prEvent_mono _ _ (fun z => z.2.badSim = true) (fun _ h => h.1)).trans ?_
      rcases q with (q | m) | r
      · cases hq
      · exact (full_sign_failure_bound P x target m s hf).trans
          (add_le_add le_rfl (ENNReal.div_le_div_right (by exact_mod_cast hcap) _))
      · cases hq
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hzbad => ?_)]
      · exact zero_le
      · exact hcap ((session_definition_mono P x y q s z
          (support_simulateQ_subset primitiveImpl _ hz)).trans hzbad.2)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl
    (sessionSign (A₁ := A₁) (A₂ := A₂)) (fun _ : State => 0)
    (fun _ => True) bad (fun _ => charge) (fun _ _ _ => le_rfl) hinv hfree hcnt hcharged _
    (session_sign_bound P adv _ _ qs hs) {} trivial (by simp [bad])
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

/-- Every definition, including a successful program, is inside q_f. -/
theorem main_failure_bound (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (target : Nonzero F₂) (qa qs : Nat)
    (ha : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.hashQuery qa)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) Flat.signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv (target.val • P.second.generator))}[out.state.badSim] ≤
      (qs : ℝ≥0∞) * ((RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
        ((qa+qs+1 : Nat) : ℝ≥0∞) / ((RealEnvelope.n₂-1 : Nat) : ℝ≥0∞)) := by
  have he : Pr{let out ← simulateQ primitiveImpl (main P adv (target.val • P.second.generator))}[out.state.badSim] =
      Pr{let out ← simulateQ primitiveImpl (main P adv (target.val • P.second.generator))}[
        out.state.badSim ∧ definitions out.state ≤ qa+qs+1] := by
    apply prEvent_congr_of_support
    intro out hout
    have hr := support_simulateQ_subset primitiveImpl _ hout
    have hc := main_definition_size P adv _ qa qs ha hs out hr
    exact ⟨fun h => ⟨h, hc⟩, And.left⟩
  rw [he, main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_failure_bounded P adv x target qs (qa+qs+1) (hs _ _)

end DualCurveSecurity.Flat.Reduction.Second
