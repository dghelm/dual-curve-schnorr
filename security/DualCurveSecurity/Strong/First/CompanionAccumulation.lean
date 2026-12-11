module

public import DualCurveSecurity.Strong.First.CompanionSign
public import DualCurveSecurity.Strong.First.Session
public import DualCurveSecurity.Session
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged ENNReal
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem session_companion_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (pk : A₁ × A₂) (x₂ : F₂)
    (qa₂ qs : Nat) (ha₂ : IsQueryBoundP (adv.main pk x₂) SecondReduction.secondQuery qa₂)
    (hs : IsQueryBoundP (adv.main pk x₂) signQuery qs) :
    IsQueryBoundP (session P adv pk x₂) SecondReduction.sessionInner (qa₂ + qs + 1) := by
  have hs' : IsQueryBoundP (adv.main pk x₂) SecondReduction.signQuery qs := hs
  have ha : IsQueryBoundP (simulateQ adversaryEmbed (adv.main pk x₂))
      SecondReduction.sessionInner (qa₂ + qs) :=
    (ha₂.or hs').simulateQ_of_step
      (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  unfold session
  apply isQueryBoundP_bind ha
  intro r _
  have hv : IsQueryBoundP
      (simulateQ verifierEmbed (P.verify (pk.1, r.1) r.2.1 r.2.2)) SecondReduction.sessionInner 1 :=
    (SecondReduction.verify_inner_bound P (pk.1, r.1) r.2.1 r.2.2).simulateQ_of_step
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
      (fun q h => by simp [verifierEmbed, HasQuery.query, h])
  simpa only [bind_pure_comp, isQueryBoundP_map_iff] using hv

omit [DecidableEq A₂] in
theorem companion_session_grow (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) :
    TableGrow companionTable (sessionImpl P x₂ y q) (if SecondReduction.sessionInner q then 1 else 0) := by
  rcases q with ((q | (b | (b | b))) | m) | (q | (b | (b | b)))
  · exact TableGrow.lift companionTable _
  · exact (companion_first_frame b).grow 0
  · exact companion_second_grow b
  · exact (companion_combine_frame true b).grow 0
  · exact companion_sign_grow P x₂ y m
  · exact TableGrow.lift companionTable _
  · exact (companion_first_frame b).grow 0
  · exact companion_second_grow b
  · exact (companion_combine_frame false b).grow 0

omit [DecidableEq A₂] in
theorem companion_session_free (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) (hq : ¬ SecondReduction.sessionInner q) :
    TableFrame companionTable (sessionImpl P x₂ y q) := by
  rcases q with ((q | (b | (b | b))) | m) | (q | (b | (b | b)))
  · exact TableFrame.lift companionTable _
  · exact companion_first_frame b
  · exact (hq (Or.inl True.intro)).elim
  · exact companion_combine_frame true b
  · exact (hq (Or.inr True.intro)).elim
  · exact TableFrame.lift companionTable _
  · exact companion_first_frame b
  · exact (hq True.intro).elim
  · exact companion_combine_frame false b

omit [DecidableEq A₂] in
theorem companion_session_step (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) (hq : SecondReduction.sessionInner q) (s : State)
    (hs : s.second.values.Nodup) :
    Pr{let z ← (primitiveImpl.mapStateTBase (sessionImpl P x₂ y) q).run s}[
      ¬ z.2.second.values.Nodup] ≤ (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with ((q | (b | (b | b))) | m) | (q | (b | (b | b)))
  · rcases hq with h | h <;> cases h
  · rcases hq with h | h <;> cases h
  · exact companion_second_collision s b hs
  · rcases hq with h | h <;> cases h
  · exact companion_sign_collision P x₂ y m s hs
  · cases hq
  · cases hq
  · exact companion_second_collision s b hs
  · cases hq

/-- The extra SUF loss is an unconditional adaptive birthday bound on the
companion oracle, including the final Verify call. No fork-success conditioning
and no companion late-preimage event is used. -/
theorem session_companion_collision_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (x₂ : Nonzero F₂) (y : A₁) (qa₂ qs : Nat)
    (ha₂ : IsQueryBoundP (adv.main (y, x₂.val • P.second.generator) x₂.val) SecondReduction.secondQuery qa₂)
    (hs : IsQueryBoundP (adv.main (y, x₂.val • P.second.generator) x₂.val) signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (sessionImpl P x₂ y))
      (session P adv (y, x₂.val • P.second.generator) x₂.val)).run {}}[¬ z.2.second.values.Nodup] ≤
      ((qa₂ + qs + 1 : Nat) : ℝ≥0∞) * ((qa₂ + qs : Nat) : ℝ≥0∞) /
        (2 * (2^256 : ℝ≥0∞)) := by
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₂ y)
  have hw : Monotone (fun i : Nat => (i : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
    intro a b h
    exact ENNReal.div_le_div_right (by exact_mod_cast h) _
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ SecondReduction.sessionInner q → True → ¬ ¬ s.second.values.Nodup →
      ∀ z ∈ support ((impl q).run s), z.2.second.values.length = s.second.values.length ∧
        ¬ ¬ z.2.second.values.Nodup := by
    intro q s hq _ hb z hz
    have hf := companion_session_free P x₂ y q hq s z
      (support_simulateQ_subset primitiveImpl _ hz)
    constructor
    · rw [show z.2.second = s.second from hf]
    · rwa [show z.2.second = s.second from hf]
  have hcnt : ∀ q s, SecondReduction.sessionInner q → True → ¬ ¬ s.second.values.Nodup →
      ∀ z ∈ support ((impl q).run s), z.2.second.values.length ≤ s.second.values.length + 1 := by
    intro q s hq _ _ z hz
    simpa only [hq, ↓reduceIte] using
      (companion_session_grow P x₂ y q s z (support_simulateQ_subset primitiveImpl _ hz)).2
  have hc : ∀ q s, SecondReduction.sessionInner q → True → ¬ ¬ s.second.values.Nodup →
      Pr{let z ← (impl q).run s}[¬ z.2.second.values.Nodup] ≤
        (s.second.values.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
    intro q s hq _ hb
    exact companion_session_step P x₂ y q hq s (not_not.mp hb)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl SecondReduction.sessionInner
    (fun s : State => s.second.values.length) (fun _ => True) (fun s => ¬ s.second.values.Nodup)
    _ hw hinv hfree hcnt hc _ (session_companion_bound P adv _ _ qa₂ qs ha₂ hs) {}
    trivial (by simp)
  simpa only [DualCurveSecurity.Managed.Table.values_empty, List.length_nil, Nat.zero_add, birthday_sum,
    Nat.add_sub_cancel] using h

theorem main_companion_collision_bound (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .first) (y : A₁) (qa₂ qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) SecondReduction.secondQuery qa₂)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv y)}[¬ out.state.second.values.Nodup] ≤
      ((qa₂ + qs + 1 : Nat) : ℝ≥0∞) * ((qa₂ + qs : Nat) : ℝ≥0∞) /
        (2 * (2^256 : ℝ≥0∞)) := by
  rw [main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₂
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_companion_collision_bound P adv x₂ y qa₂ qs (ha₂ _ _) (hs _ _)

end DualCurveSecurity.Strong.First
