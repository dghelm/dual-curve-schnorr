module

public import DualCurveSecurity.First.Session
public import DualCurveSecurity.Accumulation

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged ENNReal

export SecondReduction (birthday_sum)

theorem base_growth (a : Bool) (q : Base.Domain) : Grow (baseImpl a q)
    (if baseFirst q then 1 else 0) (if baseCombine q then 1 else 0) := by
  rcases q with q | (b | (b | b))
  · exact Grow.lift _
  · exact first_grow b
  · exact second_grow b
  · exact combine_grow a b

theorem base_free_flags (a : Bool) (q : Base.Domain) (hq : ¬ baseFirst q) :
    FlagsFrame (baseImpl a q) := by
  rcases q with q | (b | (b | b))
  · exact FlagsFrame.lift _
  · exact (hq trivial).elim
  · exact second_flags b
  · exact combine_flags a b

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] in
theorem session_growth (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (q : SessionSpec.Domain) :
    Grow (sessionImpl P x₂ y q) (if sessionInner q then 1 else 0)
      (if sessionCombine q then 1 else 0) := by
  rcases q with q | q
  · exact handler_grow P x₂ y q
  · exact base_growth false q

omit [DecidableEq A₂] in
theorem session_free_flags (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) (hq : ¬ sessionInner q) : FlagsFrame (sessionImpl P x₂ y q) := by
  rcases q with q | q
  · rcases q with (q | (b | (b | b))) | m
    · exact FlagsFrame.lift _
    · exact (hq (Or.inl trivial)).elim
    · exact second_flags b
    · exact combine_flags true b
    · exact (hq (Or.inr trivial)).elim
  · exact base_free_flags false q hq

omit [DecidableEq A₂] in
theorem session_collision_step (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) (hq : sessionInner q) (s : State) (hs : s.collision = false) :
    Pr{let z ← simulateQ primitiveImpl ((sessionImpl P x₂ y q).run s)}[z.2.collision] ≤
      (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with q | q
  · rcases q with (q | (b | (b | b))) | m
    · exact (hq.elim False.elim False.elim)
    · exact first_collision s b hs
    · exact (hq.elim False.elim False.elim)
    · exact (hq.elim False.elim False.elim)
    · exact sign_collision P x₂ y m s hs
  · rcases q with q | (b | (b | b))
    · cases hq
    · exact first_collision s b hs
    · cases hq
    · cases hq

omit [DecidableEq A₂] in
theorem session_late_step (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) (hq : sessionInner q) (s : State) (hs : s.late = false) :
    Pr{let z ← simulateQ primitiveImpl ((sessionImpl P x₂ y q).run s)}[z.2.late] ≤
      (s.combineFields.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with q | q
  · rcases q with (q | (b | (b | b))) | m
    · exact (hq.elim False.elim False.elim)
    · exact first_late s b hs
    · exact (hq.elim False.elim False.elim)
    · exact (hq.elim False.elim False.elim)
    · exact sign_late P x₂ y m s hs
  · rcases q with q | (b | (b | b))
    · cases hq
    · exact first_late s b hs
    · cases hq
    · cases hq

/-- Adaptive birthday bound for the complete concrete interaction, including
signing and the actual final verifier. The event is bounded before selection
and before any conditioning on fork success. -/
theorem session_collision_sum_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₂ : Nonzero F₂) (y : A₁)
    (qa₁ qs : Nat)
    (ha₁ : IsQueryBoundP (adv.main (y, x₂.val • P.second.generator) x₂.val) firstQuery qa₁)
    (hs : IsQueryBoundP (adv.main (y, x₂.val • P.second.generator) x₂.val) signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₂ y))
      (session P adv (y, x₂.val • P.second.generator) x₂.val)).run {}}[z.2.collision] ≤
      ∑ i ∈ Finset.range (qa₁ + qs + 1), (i : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₂ y)
  have hw : Monotone (fun i : Nat => (i : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
    intro a b h
    exact ENNReal.div_le_div_right (by exact_mod_cast h) _
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ sessionInner q → True → ¬ s.collision = true →
      ∀ z ∈ support ((impl q).run s), z.2.first.values.length = s.first.values.length ∧
        ¬ z.2.collision = true := by
    intro q s hq _ hb z hz
    have hz' := support_simulateQ_subset primitiveImpl ((sessionImpl P x₂ y q).run s) hz
    have hg := session_growth P x₂ y q s z hz'
    have hf := session_free_flags P x₂ y q hq s z hz'
    constructor
    · have hu := hg.2.1
      have hl := hg.1
      simp only [hq, ↓reduceIte, Nat.add_zero] at hu
      omega
    · rwa [← hf.1]
  have hcnt : ∀ q s, sessionInner q → True → ¬ s.collision = true →
      ∀ z ∈ support ((impl q).run s), z.2.first.values.length ≤ s.first.values.length + 1 := by
    intro q s hq _ _ z hz
    have hg := session_growth P x₂ y q s z
      (support_simulateQ_subset primitiveImpl ((sessionImpl P x₂ y q).run s) hz)
    simpa only [hq, ↓reduceIte] using hg.2.1
  have hc : ∀ q s, sessionInner q → True → ¬ s.collision = true →
      Pr{let z ← (impl q).run s}[z.2.collision] ≤
        (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
    intro q s hq _ hb
    exact session_collision_step P x₂ y q hq s (Bool.eq_false_iff.mpr hb)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl sessionInner
    (fun s : State => s.first.values.length) (fun _ => True) (fun s => s.collision = true)
    _ hw hinv hfree hcnt hc _ (session_inner_bound P adv _ _ qa₁ qs ha₁ hs) {}
    trivial (by decide)
  simpa only [DualCurveSecurity.Managed.Table.values_empty, List.length_nil, Nat.zero_add] using h

theorem main_collision_sum_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qa₁ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.collision] ≤
      ∑ i ∈ Finset.range (qa₁ + qs + 1), (i : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₂
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_collision_sum_bound P adv x₂ y qa₁ qs (ha₁ _ _) (hs _ _)

theorem main_collision_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qa₁ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.collision] ≤
      ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) * ((qa₁ + qs : Nat) : ℝ≥0∞) /
        (2 * (2^256 : ℝ≥0∞)) := by
  simpa only [birthday_sum, Nat.add_sub_cancel] using main_collision_sum_bound P adv y qa₁ qs ha₁ hs

theorem session_late_bounded (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₂ : Nonzero F₂) (y : A₁)
    (qa₁ qs qc : Nat)
    (ha₁ : IsQueryBoundP (adv.main (y, x₂.val • P.second.generator) x₂.val) firstQuery qa₁)
    (hs : IsQueryBoundP (adv.main (y, x₂.val • P.second.generator) x₂.val) signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₂ y))
      (session P adv (y, x₂.val • P.second.generator) x₂.val)).run {}}[
        z.2.late ∧ z.2.combineFields.length ≤ qc] ≤
      ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) * (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₂ y)
  let bad := fun s : State => s.late = true ∧ s.combineFields.length ≤ qc
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ sessionInner q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) = 0 ∧ ¬ bad z.2 := by
    intro q s hq _ hb z hz
    have hz' := support_simulateQ_subset primitiveImpl ((sessionImpl P x₂ y q).run s) hz
    have hg := session_growth P x₂ y q s z hz'
    have hf := session_free_flags P x₂ y q hq s z hz'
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
        ((session_late_step P x₂ y q hq s hf).trans ?_)
      exact ENNReal.div_le_div_right (by exact_mod_cast hc) _
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hbad => ?_)]
      · exact zero_le
      · have hg := session_growth P x₂ y q s z
          (support_simulateQ_subset primitiveImpl ((sessionImpl P x₂ y q).run s) hz)
        exact hc (hg.2.2.1.trans hbad.2)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl sessionInner
    (fun _ : State => 0) (fun _ => True) bad
    (fun _ => (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞)) (fun _ _ _ => le_rfl)
    hinv hfree hcnt hcharged _ (session_inner_bound P adv _ _ qa₁ qs ha₁ hs) {}
    trivial (by simp [bad])
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv, mul_assoc] using h

theorem main_late_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (y : A₁) (qa₁ qaC qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.late] ≤
      ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) * ((qaC + qs + 1 : Nat) : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  have he : Pr{let out ← simulateQ primitiveImpl (main P adv y)}[out.state.late] =
      Pr{let out ← simulateQ primitiveImpl (main P adv y)}[
        out.state.late ∧ out.state.combineFields.length ≤ qaC + qs + 1] := by
    apply prEvent_congr_of_support
    intro out hout
    have hsize := (main_sizes P adv y qa₁ qaC qs ha₁ haC hs out
      (support_simulateQ_subset primitiveImpl (main P adv y) hout)).2
    exact ⟨fun h => ⟨h, hsize⟩, And.left⟩
  rw [he, main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₂
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_late_bounded P adv x₂ y qa₁ qs (qaC + qs + 1) (ha₁ _ _) (hs _ _)

end DualCurveSecurity.FirstReduction
