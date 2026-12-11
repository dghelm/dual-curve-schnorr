module

public import DualCurveSecurity.Session
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed ENNReal

theorem birthday_sum (q : Nat) :
    (∑ i ∈ Finset.range q, (i : ℝ≥0∞) / (2^256 : ℝ≥0∞)) =
      (q : ℝ≥0∞) * ((q-1 : Nat) : ℝ≥0∞) / (2 * (2^256 : ℝ≥0∞)) := by
  have hh : (∑ i ∈ Finset.range q, (i : ℝ≥0∞)) * 2 =
      (q : ℝ≥0∞) * ((q-1 : Nat) : ℝ≥0∞) := by
    have hn := congrArg (fun n : Nat => (n : ℝ≥0∞)) (Finset.sum_range_id_mul_two q)
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hn
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  change (∑ i ∈ Finset.range q, (i : ℝ≥0∞)) / (2^256 : ℝ≥0∞) = _
  rw [← ENNReal.mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  rw [mul_comm 2, hh]
  exact div_eq_mul_inv _ _

theorem base_growth (a : Bool) (q : Base.Domain) : Grow (baseImpl a q)
    (if baseSecond q then 1 else 0) (if baseCombine q then 1 else 0) := by
  rcases q with q | (b | (b | b))
  · exact Grow.lift _
  · exact first_grow b
  · exact second_grow b
  · exact combine_grow a b

theorem base_free_flags (a : Bool) (q : Base.Domain) (hq : ¬ baseSecond q) :
    FlagsFrame (baseImpl a q) := by
  rcases q with q | (b | (b | b))
  · exact FlagsFrame.lift _
  · exact first_flags b
  · exact (hq trivial).elim
  · exact combine_flags a b

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] in
theorem session_growth (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (q : SessionSpec.Domain) :
    Grow (sessionImpl P x₁ y q) (if sessionInner q then 1 else 0)
      (if sessionCombine q then 1 else 0) := by
  rcases q with q | q
  · exact handler_grow P x₁ y q
  · exact base_growth false q

omit [DecidableEq A₁] in
theorem session_free_flags (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) (hq : ¬ sessionInner q) : FlagsFrame (sessionImpl P x₁ y q) := by
  rcases q with q | q
  · rcases q with (q | (b | (b | b))) | m
    · exact FlagsFrame.lift _
    · exact first_flags b
    · exact (hq (Or.inl trivial)).elim
    · exact combine_flags true b
    · exact (hq (Or.inr trivial)).elim
  · exact base_free_flags false q hq

omit [DecidableEq A₁] in
theorem session_collision_step (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) (hq : sessionInner q) (s : State) (hs : s.collision = false) :
    Pr{let z ← simulateQ primitiveImpl ((sessionImpl P x₁ y q).run s)}[z.2.collision] ≤
      (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with q | q
  · rcases q with (q | (b | (b | b))) | m
    · exact (hq.elim False.elim False.elim)
    · exact (hq.elim False.elim False.elim)
    · exact second_collision s b hs
    · exact (hq.elim False.elim False.elim)
    · exact sign_collision P x₁ y m s hs
  · rcases q with q | (b | (b | b))
    · cases hq
    · cases hq
    · exact second_collision s b hs
    · cases hq

omit [DecidableEq A₁] in
theorem session_late_step (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) (hq : sessionInner q) (s : State) (hs : s.late = false) :
    Pr{let z ← simulateQ primitiveImpl ((sessionImpl P x₁ y q).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with q | q
  · rcases q with (q | (b | (b | b))) | m
    · exact (hq.elim False.elim False.elim)
    · exact (hq.elim False.elim False.elim)
    · exact second_late s b hs
    · exact (hq.elim False.elim False.elim)
    · exact sign_late P x₁ y m s hs
  · rcases q with q | (b | (b | b))
    · cases hq
    · cases hq
    · exact second_late s b hs
    · cases hq

/-- Adaptive birthday bound for the complete concrete interaction, including
signing and the actual final verifier. The event is bounded before selection
and before any conditioning on fork success. -/
theorem session_collision_sum_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₁ : Nonzero F₁) (y : A₂)
    (qa₂ qs : Nat)
    (ha₂ : IsQueryBoundP (adv.main (x₁.val • P.first.generator, y) x₁.val) secondQuery qa₂)
    (hs : IsQueryBoundP (adv.main (x₁.val • P.first.generator, y) x₁.val) signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y))
      (session P adv (x₁.val • P.first.generator, y) x₁.val)).run {}}[z.2.collision] ≤
      ∑ i ∈ Finset.range (qa₂ + qs + 1), (i : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₁ y)
  have hw : Monotone (fun i : Nat => (i : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
    intro a b h
    exact ENNReal.div_le_div_right (by exact_mod_cast h) _
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ sessionInner q → True → ¬ s.collision = true →
      ∀ z ∈ support ((impl q).run s), z.2.second.values.length = s.second.values.length ∧
        ¬ z.2.collision = true := by
    intro q s hq _ hb z hz
    have hz' := support_simulateQ_subset primitiveImpl ((sessionImpl P x₁ y q).run s) hz
    have hg := session_growth P x₁ y q s z hz'
    have hf := session_free_flags P x₁ y q hq s z hz'
    constructor
    · have hu := hg.2.1
      have hl := hg.1
      simp only [hq, ↓reduceIte, Nat.add_zero] at hu
      omega
    · rwa [← hf.1]
  have hcnt : ∀ q s, sessionInner q → True → ¬ s.collision = true →
      ∀ z ∈ support ((impl q).run s), z.2.second.values.length ≤ s.second.values.length + 1 := by
    intro q s hq _ _ z hz
    have hg := session_growth P x₁ y q s z
      (support_simulateQ_subset primitiveImpl ((sessionImpl P x₁ y q).run s) hz)
    simpa only [hq, ↓reduceIte] using hg.2.1
  have hc : ∀ q s, sessionInner q → True → ¬ s.collision = true →
      Pr{let z ← (impl q).run s}[z.2.collision] ≤
        (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
    intro q s hq _ hb
    exact session_collision_step P x₁ y q hq s (Bool.eq_false_iff.mpr hb)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl sessionInner
    (fun s : State => s.second.values.length) (fun _ => True) (fun s => s.collision = true)
    _ hw hinv hfree hcnt hc _ (session_inner_bound P adv _ _ qa₂ qs ha₂ hs) {}
    trivial (by decide)
  simpa only [Table.values_empty, List.length_nil, Nat.zero_add] using h

theorem main_collision_sum_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.collision] ≤
      ∑ i ∈ Finset.range (qa₂ + qs + 1), (i : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₁
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_collision_sum_bound P adv x₁ y qa₂ qs (ha₂ _ _) (hs _ _)

theorem main_collision_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.collision] ≤
      ((qa₂ + qs + 1 : Nat) : ℝ≥0∞) * ((qa₂ + qs : Nat) : ℝ≥0∞) /
        (2 * (2^256 : ℝ≥0∞)) := by
  simpa only [birthday_sum, Nat.add_sub_cancel] using main_collision_sum_bound P adv y qa₂ qs ha₂ hs

theorem session_late_bounded (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₁ : Nonzero F₁) (y : A₂)
    (qa₂ qs qc : Nat)
    (ha₂ : IsQueryBoundP (adv.main (x₁.val • P.first.generator, y) x₁.val) secondQuery qa₂)
    (hs : IsQueryBoundP (adv.main (x₁.val • P.first.generator, y) x₁.val) signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y))
      (session P adv (x₁.val • P.first.generator, y) x₁.val)).run {}}[
        z.2.late ∧ z.2.combineFields.length ≤ qc] ≤
      ((qa₂ + qs + 1 : Nat) : ℝ≥0∞) * (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₁ y)
  let bad := fun s : State => s.late = true ∧ s.combineFields.length ≤ qc
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ sessionInner q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) = 0 ∧ ¬ bad z.2 := by
    intro q s hq _ hb z hz
    have hz' := support_simulateQ_subset primitiveImpl ((sessionImpl P x₁ y q).run s) hz
    have hg := session_growth P x₁ y q s z hz'
    have hf := session_free_flags P x₁ y q hq s z hz'
    refine ⟨rfl, fun hbz => hb ⟨hf.2.trans hbz.1, hg.2.2.1.trans hbz.2⟩⟩
  have hcnt : ∀ q s, sessionInner q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) ≤ 0 + 1 := by
    intros
    omega
  have hcharged : ∀ q s, sessionInner q → True → ¬ bad s →
      Pr{let z ← (impl q).run s}[bad z.2] ≤ (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
    intro q s hq _ hb
    by_cases hc : s.combineFields.length ≤ qc
    · have hf : s.late = false := Bool.eq_false_iff.mpr (fun h => hb ⟨h, hc⟩)
      refine (prEvent_mono _ _ (fun z => z.2.late = true) (fun _ h => h.1)).trans
        ((session_late_step P x₁ y q hq s hf).trans ?_)
      exact ENNReal.div_le_div_right (by exact_mod_cast hc) _
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hbad => ?_)]
      · exact zero_le
      · have hg := session_growth P x₁ y q s z
          (support_simulateQ_subset primitiveImpl ((sessionImpl P x₁ y q).run s) hz)
        exact hc (hg.2.2.1.trans hbad.2)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl sessionInner
    (fun _ : State => 0) (fun _ => True) bad
    (fun _ => (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞)) (fun _ _ _ => le_rfl)
    hinv hfree hcnt hcharged _ (session_inner_bound P adv _ _ qa₂ qs ha₂ hs) {}
    trivial (by simp [bad])
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv, mul_assoc] using h

theorem main_late_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa₂ qaC qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.late] ≤
      ((qa₂ + qs + 1 : Nat) : ℝ≥0∞) * ((qaC + qs + 1 : Nat) : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have he : Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.late] =
      Pr{let out ← simulateQ primitiveImpl (main P adv y)}[
        out.state.late ∧ out.state.combineFields.length ≤ qaC + qs + 1] := by
    apply prEvent_congr_of_support
    intro out hout
    have hsize := (main_sizes P adv y qa₂ qaC qs ha₂ haC hs out
      (support_simulateQ_subset primitiveImpl (main P adv y) hout)).2
    exact ⟨fun h => ⟨h, hsize⟩, And.left⟩
  rw [he, main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₁
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_late_bounded P adv x₁ y qa₂ qs (qaC + qs + 1) (ha₂ _ _) (hs _ _)

end DualCurveSecurity.SecondReduction
