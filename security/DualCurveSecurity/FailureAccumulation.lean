module

public import DualCurveSecurity.Accumulation
public import DualCurveSecurity.FailureStats

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed ENNReal

abbrev sessionSigning : SessionSpec.Domain → Prop
  | .inl q => signQuery q
  | .inr _ => False
instance : DecidablePred sessionSigning := fun q => by
  rcases q with q | q <;> dsimp [sessionSigning] <;> infer_instance

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem session_sign_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (pk : A₁ × A₂) (x₁ : F₁)
    (qs : Nat) (hs : IsQueryBoundP (adv.main pk x₁) signQuery qs) :
    IsQueryBoundP (session P adv pk x₁) sessionSigning qs := by
  have ha : IsQueryBoundP (simulateQ adversaryEmbed (adv.main pk x₁)) sessionSigning qs :=
    hs.simulateQ_of_step
      (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  have hv (r : Message × Envelope) :
      IsQueryBoundP (simulateQ verifierEmbed (P.verify pk r.1 r.2)) sessionSigning 0 :=
    isQueryBoundP_simulateQ_zero _ (fun q => by simp [verifierEmbed, HasQuery.query])
  have h := isQueryBoundP_bind ha (fun r _ =>
    (isQueryBoundP_map_iff _ (fun v => (r, v)) 0).mpr (hv r))
  simpa only [session, Nat.add_zero, bind_pure_comp] using h

omit [DecidableEq A₁] in
theorem session_key_growth (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) : KeyGrow (sessionImpl P x₁ y q) (if sessionCombine q then 1 else 0) := by
  rcases q with q | q
  · exact handler_keys P x₁ y q
  · exact base_keys false q

omit [DecidableEq A₁] in
theorem session_free_fault (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SessionSpec.Domain) (hq : ¬ sessionSigning q) (v : Bool) :
    StateT.PreservesInv (sessionImpl P x₁ y q) (fun s => s.badSim = v) := by
  rcases q with (q | m) | q
  · exact base_fault true v q
  · exact (hq trivial).elim
  · exact base_fault false v q

omit [DecidableEq A₁] in
theorem session_failure_step (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : Nonzero F₂)
    (q : SessionSpec.Domain) (hq : sessionSigning q) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((sessionImpl P x₁ (x₂.val • P.second.generator) q).run s)}[
      z.2.badSim] ≤ (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
        (s.second.values.length : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) +
        (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with (q | m) | q
  · cases hq
  · exact full_sign_failure_bound P x₁ x₂.val m s hs (P.second.smul_ne_zero x₂.property)
  · cases hq

/-- Adaptive signing failures are charged once per Sign query. The terminal
caps are monotone resources, so paths outside them cannot reenter the event. -/
theorem session_failure_bounded (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (x₁ : Nonzero F₁) (x₂ : Nonzero F₂) (qs q₂ qc : Nat)
    (hs : IsQueryBoundP (adv.main (x₁.val • P.first.generator, x₂.val • P.second.generator) x₁.val)
      signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase
      (sessionImpl P x₁ (x₂.val • P.second.generator)))
      (session P adv (x₁.val • P.first.generator, x₂.val • P.second.generator) x₁.val)).run {}}[
        z.2.badSim ∧ z.2.second.values.length ≤ q₂ ∧ z.2.combine.keys.length ≤ qc] ≤
      (qs : ℝ≥0∞) * ((RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
        (q₂ : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) + (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
  let y := x₂.val • P.second.generator
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₁ y)
  let bad := fun s : State => s.badSim = true ∧ s.second.values.length ≤ q₂ ∧ s.combine.keys.length ≤ qc
  let charge := (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
    (q₂ : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) + (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞)
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ sessionSigning q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) = 0 ∧ ¬ bad z.2 := by
    intro q s hq _ hb z hz
    have hz' := support_simulateQ_subset primitiveImpl ((sessionImpl P x₁ y q).run s) hz
    have hg := session_growth P x₁ y q s z hz'
    have hk := session_key_growth P x₁ y q s z hz'
    have hf := session_free_fault P x₁ y q hq s.badSim s rfl z hz'
    exact ⟨rfl, fun hbz => hb ⟨hf.symm.trans hbz.1, hg.1.trans hbz.2.1, hk.1.trans hbz.2.2⟩⟩
  have hcnt : ∀ q s, sessionSigning q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) ≤ 0 + 1 := by intros; omega
  have hcharged : ∀ q s, sessionSigning q → True → ¬ bad s →
      Pr{let z ← (impl q).run s}[bad z.2] ≤ charge := by
    intro q s hq _ hb
    by_cases h₂ : s.second.values.length ≤ q₂
    · by_cases hc : s.combine.keys.length ≤ qc
      · have hf : s.badSim = false := Bool.eq_false_iff.mpr (fun h => hb ⟨h, h₂, hc⟩)
        refine (prEvent_mono _ _ (fun z => z.2.badSim = true) (fun _ h => h.1)).trans
          ((session_failure_step P x₁ x₂ q hq s hf).trans ?_)
        exact add_le_add
          (add_le_add le_rfl (ENNReal.div_le_div_right (by exact_mod_cast h₂) _))
          (ENNReal.div_le_div_right (by exact_mod_cast hc) _)
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hzbad => ?_)]
        · exact zero_le
        · have hg := session_key_growth P x₁ y q s z
            (support_simulateQ_subset primitiveImpl ((sessionImpl P x₁ y q).run s) hz)
          exact hc (hg.1.trans hzbad.2.2)
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hzbad => ?_)]
      · exact zero_le
      · have hg := session_growth P x₁ y q s z
          (support_simulateQ_subset primitiveImpl ((sessionImpl P x₁ y q).run s) hz)
        exact h₂ (hg.1.trans hzbad.2.1)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl sessionSigning (fun _ : State => 0)
    (fun _ => True) bad (fun _ => charge) (fun _ _ _ => le_rfl) hinv hfree hcnt hcharged _
    (session_sign_bound P adv _ _ qs hs) {} trivial (by simp [bad])
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

theorem main_failure_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₂ : Nonzero F₂) (qa₂ qaC qs : Nat)
    (ha₂ : ∀ pk x, IsQueryBoundP (adv.main pk x) secondQuery qa₂)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv (x₂.val • P.second.generator))}[out.state.badSim] ≤
      (qs : ℝ≥0∞) * ((RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
        ((qa₂ + qs + 1 : Nat) : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) +
        ((qaC + qs + 1 : Nat) : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
  have he : Pr{let out ← simulateQ primitiveImpl (main P adv (x₂.val • P.second.generator))}[
      out.state.badSim] =
      Pr{let out ← simulateQ primitiveImpl (main P adv (x₂.val • P.second.generator))}[
        out.state.badSim ∧ out.state.second.values.length ≤ qa₂ + qs + 1 ∧
          out.state.combine.keys.length ≤ qaC + qs + 1] := by
    apply prEvent_congr_of_support
    intro out hout
    have hr := support_simulateQ_subset primitiveImpl (main P adv _) hout
    have h₂ := (main_sizes P adv _ qa₂ qaC qs ha₂ haC hs out hr).1
    have hc := main_combine_keys P adv _ qaC qs haC hs out hr
    exact ⟨fun h => ⟨h, h₂, hc⟩, And.left⟩
  rw [he, main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₁
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_failure_bounded P adv x₁ x₂ qs (qa₂ + qs + 1) (qaC + qs + 1) (hs _ _)

end DualCurveSecurity.SecondReduction
