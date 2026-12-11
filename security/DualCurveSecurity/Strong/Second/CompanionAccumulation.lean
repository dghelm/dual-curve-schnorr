module

public import DualCurveSecurity.Strong.Second.CompanionSign
public import DualCurveSecurity.Strong.Second.Session
public import DualCurveSecurity.First.Session
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed ENNReal
open DualCurveSecurity.SecondReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem session_companion_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x₁ : F₁)
    (qa₁ qs : Nat) (ha₁ : IsQueryBoundP (adv.main pk x₁) FirstReduction.firstQuery qa₁)
    (hs : IsQueryBoundP (adv.main pk x₁) signQuery qs) :
    IsQueryBoundP (session P adv pk x₁) FirstReduction.sessionInner (qa₁ + qs + 1) := by
  have hs' : IsQueryBoundP (adv.main pk x₁) FirstReduction.signQuery qs := hs
  have ha : IsQueryBoundP (simulateQ adversaryEmbed (adv.main pk x₁))
      FirstReduction.sessionInner (qa₁ + qs) :=
    (ha₁.or hs').simulateQ_of_step
      (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  unfold session
  apply isQueryBoundP_bind ha
  intro r _
  have hv : IsQueryBoundP
      (simulateQ verifierEmbed (P.verify (r.1, pk.2) r.2.1 r.2.2)) FirstReduction.sessionInner 1 :=
    (FirstReduction.verify_inner_bound P (r.1, pk.2) r.2.1 r.2.2).simulateQ_of_step
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using hv

omit [DecidableEq A₁] in
theorem companion_session_grow (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) :
    TableGrow companionTable (sessionImpl P x₁ y q) (if FirstReduction.sessionInner q then 1 else 0) := by
  rcases q with ((q | (b | (b | b))) | m) | (q | (b | (b | b)))
  · exact TableGrow.lift companionTable _
  · exact companion_first_grow b
  · exact (companion_second_frame b).grow 0
  · exact (companion_combine_frame true b).grow 0
  · exact companion_sign_grow P x₁ y m
  · exact TableGrow.lift companionTable _
  · exact companion_first_grow b
  · exact (companion_second_frame b).grow 0
  · exact (companion_combine_frame false b).grow 0

omit [DecidableEq A₁] in
theorem companion_session_free (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) (hq : ¬ FirstReduction.sessionInner q) :
    TableFrame companionTable (sessionImpl P x₁ y q) := by
  rcases q with ((q | (b | (b | b))) | m) | (q | (b | (b | b)))
  · exact TableFrame.lift companionTable _
  · exact (hq (Or.inl True.intro)).elim
  · exact companion_second_frame b
  · exact companion_combine_frame true b
  · exact (hq (Or.inr True.intro)).elim
  · exact TableFrame.lift companionTable _
  · exact (hq True.intro).elim
  · exact companion_second_frame b
  · exact companion_combine_frame false b

omit [DecidableEq A₁] in
theorem companion_session_step (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) (hq : FirstReduction.sessionInner q) (s : State)
    (hs : s.first.values.Nodup) :
    Pr{let z ← (primitiveImpl.mapStateTBase (sessionImpl P x₁ y) q).run s}[
      ¬ z.2.first.values.Nodup] ≤ (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with ((q | (b | (b | b))) | m) | (q | (b | (b | b)))
  · rcases hq with h | h <;> cases h
  · exact companion_first_collision s b hs
  · rcases hq with h | h <;> cases h
  · rcases hq with h | h <;> cases h
  · exact companion_sign_collision P x₁ y m s hs
  · cases hq
  · exact companion_first_collision s b hs
  · cases hq
  · cases hq

/-- The extra SUF loss is an unconditional adaptive birthday bound on the
companion oracle, including the final Verify call. No fork-success conditioning
and no companion late-preimage event is used. -/
theorem session_companion_collision_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (y : A₂) (qa₁ qs : Nat)
    (ha₁ : IsQueryBoundP (adv.main (x₁.val • P.first.generator, y) x₁.val) FirstReduction.firstQuery qa₁)
    (hs : IsQueryBoundP (adv.main (x₁.val • P.first.generator, y) x₁.val) signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₁ y))
      (session P adv (x₁.val • P.first.generator, y) x₁.val)).run {}}[¬ z.2.first.values.Nodup] ≤
      ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) * ((qa₁ + qs : Nat) : ℝ≥0∞) /
        (2 * (2^256 : ℝ≥0∞)) := by
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₁ y)
  have hw : Monotone (fun i : Nat => (i : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
    intro a b h
    exact ENNReal.div_le_div_right (by exact_mod_cast h) _
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ FirstReduction.sessionInner q → True → ¬ ¬ s.first.values.Nodup →
      ∀ z ∈ support ((impl q).run s), z.2.first.values.length = s.first.values.length ∧
        ¬ ¬ z.2.first.values.Nodup := by
    intro q s hq _ hb z hz
    have hf := companion_session_free P x₁ y q hq s z
      (support_simulateQ_subset primitiveImpl _ hz)
    constructor
    · rw [show z.2.first = s.first from hf]
    · rwa [show z.2.first = s.first from hf]
  have hcnt : ∀ q s, FirstReduction.sessionInner q → True → ¬ ¬ s.first.values.Nodup →
      ∀ z ∈ support ((impl q).run s), z.2.first.values.length ≤ s.first.values.length + 1 := by
    intro q s hq _ _ z hz
    simpa only [hq, ↓reduceIte] using
      (companion_session_grow P x₁ y q s z (support_simulateQ_subset primitiveImpl _ hz)).2
  have hc : ∀ q s, FirstReduction.sessionInner q → True → ¬ ¬ s.first.values.Nodup →
      Pr{let z ← (impl q).run s}[¬ z.2.first.values.Nodup] ≤
        (s.first.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
    intro q s hq _ hb
    exact companion_session_step P x₁ y q hq s (not_not.mp hb)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl FirstReduction.sessionInner
    (fun s : State => s.first.values.length) (fun _ => True) (fun s => ¬ s.first.values.Nodup)
    _ hw hinv hfree hcnt hc _ (session_companion_bound P adv _ _ qa₁ qs ha₁ hs) {}
    trivial (by simp)
  simpa only [Table.values_empty, List.length_nil, Nat.zero_add, birthday_sum,
    Nat.add_sub_cancel] using h

theorem main_companion_collision_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qa₁ qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) FirstReduction.firstQuery qa₁)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[¬ out.state.first.values.Nodup] ≤
      ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) * ((qa₁ + qs : Nat) : ℝ≥0∞) /
        (2 * (2^256 : ℝ≥0∞)) := by
  rw [main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₁
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_companion_collision_bound P adv x₁ y qa₁ qs (ha₁ _ _) (hs _ _)

end DualCurveSecurity.Strong.Second
