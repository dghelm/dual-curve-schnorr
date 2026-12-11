module

public import DualCurveSecurity.First.Accumulation
public import DualCurveSecurity.First.FailureStats
public import DualCurveSecurity.First.CombineAccounting

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged ENNReal

abbrev sessionSigning : SessionSpec.Domain → Prop
  | .inl q => signQuery q
  | .inr _ => False
instance : DecidablePred sessionSigning := fun q => by
  rcases q with q | q <;> dsimp [sessionSigning] <;> infer_instance

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

theorem session_sign_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (pk : A₁ × A₂) (x₂ : F₂)
    (qs : Nat) (hs : IsQueryBoundP (adv.main pk x₂) signQuery qs) :
    IsQueryBoundP (session P adv pk x₂) sessionSigning qs := by
  have ha : IsQueryBoundP (simulateQ adversaryEmbed (adv.main pk x₂)) sessionSigning qs :=
    hs.simulateQ_of_step
      (fun q _ => by simp [adversaryEmbed, HasQuery.query])
      (fun q h => by simp [adversaryEmbed, HasQuery.query, h])
  have hv (r : Message × Envelope) :
      IsQueryBoundP (simulateQ verifierEmbed (P.verify pk r.1 r.2)) sessionSigning 0 :=
    isQueryBoundP_simulateQ_zero _ (fun q => by simp [verifierEmbed, HasQuery.query])
  have h := isQueryBoundP_bind ha (fun r _ =>
    (isQueryBoundP_map_iff _ (fun v => (r, v)) 0).mpr (hv r))
  simpa only [session, Nat.add_zero, bind_pure_comp] using h

omit [DecidableEq A₂] in
theorem session_key_growth (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) : KeyGrow (sessionImpl P x₂ y q) (if sessionCombine q then 1 else 0) := by
  rcases q with q | q
  · exact handler_keys P x₂ y q
  · exact base_keys false q

omit [DecidableEq A₂] in
theorem session_free_fault (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (q : SessionSpec.Domain) (hq : ¬ sessionSigning q) (v : Bool) :
    StateT.PreservesInv (sessionImpl P x₂ y q) (fun s => s.badSim = v) := by
  rcases q with (q | m) | q
  · exact base_fault true v q
  · exact (hq trivial).elim
  · exact base_fault false v q

omit [DecidableEq A₂] in
theorem session_failure_step (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : Nonzero F₁)
    (q : SessionSpec.Domain) (hq : sessionSigning q) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((sessionImpl P x₂ (x₁.val • P.first.generator) q).run s)}[
      z.2.badSim] ≤ (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ +
        (s.first.values.length : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞) +
        (s.combine.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rcases q with (q | m) | q
  · cases hq
  · exact full_sign_failure_bound P x₂ x₁.val m s hs (P.first.smul_ne_zero x₁.property)
  · cases hq

/-- Adaptive signing failures are charged once per Sign query. The terminal
caps are monotone resources, so paths outside them cannot reenter the event. -/
theorem session_failure_bounded (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first)
    (x₂ : Nonzero F₂) (x₁ : Nonzero F₁) (qs q₁ qc : Nat)
    (hs : IsQueryBoundP (adv.main (x₁.val • P.first.generator, x₂.val • P.second.generator) x₂.val)
      signQuery qs) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase
      (sessionImpl P x₂ (x₁.val • P.first.generator)))
      (session P adv (x₁.val • P.first.generator, x₂.val • P.second.generator) x₂.val)).run {}}[
        z.2.badSim ∧ z.2.first.values.length ≤ q₁ ∧ z.2.combine.keys.length ≤ qc] ≤
      (qs : ℝ≥0∞) * ((RealEnvelope.n₁ : ℝ≥0∞)⁻¹ +
        (q₁ : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞) + (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
  let y := x₁.val • P.first.generator
  let impl := primitiveImpl.mapStateTBase (sessionImpl P x₂ y)
  let bad := fun s : State => s.badSim = true ∧ s.first.values.length ≤ q₁ ∧ s.combine.keys.length ≤ qc
  let charge := (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ +
    (q₁ : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞) + (qc : ℝ≥0∞) / (2^256 : ℝ≥0∞)
  have hinv : QueryImpl.PreservesInv impl (fun _ => True) := fun _ _ _ _ _ => trivial
  have hfree : ∀ q s, ¬ sessionSigning q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) = 0 ∧ ¬ bad z.2 := by
    intro q s hq _ hb z hz
    have hz' := support_simulateQ_subset primitiveImpl ((sessionImpl P x₂ y q).run s) hz
    have hg := session_growth P x₂ y q s z hz'
    have hk := session_key_growth P x₂ y q s z hz'
    have hf := session_free_fault P x₂ y q hq s.badSim s rfl z hz'
    exact ⟨rfl, fun hbz => hb ⟨hf.symm.trans hbz.1, hg.1.trans hbz.2.1, hk.1.trans hbz.2.2⟩⟩
  have hcnt : ∀ q s, sessionSigning q → True → ¬ bad s →
      ∀ z ∈ support ((impl q).run s), (0 : Nat) ≤ 0 + 1 := by intros; omega
  have hcharged : ∀ q s, sessionSigning q → True → ¬ bad s →
      Pr{let z ← (impl q).run s}[bad z.2] ≤ charge := by
    intro q s hq _ hb
    by_cases h₁ : s.first.values.length ≤ q₁
    · by_cases hc : s.combine.keys.length ≤ qc
      · have hf : s.badSim = false := Bool.eq_false_iff.mpr (fun h => hb ⟨h, h₁, hc⟩)
        refine (prEvent_mono _ _ (fun z => z.2.badSim = true) (fun _ h => h.1)).trans
          ((session_failure_step P x₂ x₁ q hq s hf).trans ?_)
        exact add_le_add
          (add_le_add le_rfl (ENNReal.div_le_div_right (by exact_mod_cast h₁) _))
          (ENNReal.div_le_div_right (by exact_mod_cast hc) _)
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hzbad => ?_)]
        · exact zero_le
        · have hg := session_key_growth P x₂ y q s z
            (support_simulateQ_subset primitiveImpl ((sessionImpl P x₂ y q).run s) hz)
          exact hc (hg.1.trans hzbad.2.2)
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hzbad => ?_)]
      · exact zero_le
      · have hg := session_growth P x₂ y q s z
          (support_simulateQ_subset primitiveImpl ((sessionImpl P x₂ y q).run s) hz)
        exact h₁ (hg.1.trans hzbad.2.1)
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl sessionSigning (fun _ : State => 0)
    (fun _ => True) bad (fun _ => charge) (fun _ _ _ => le_rfl) hinv hfree hcnt hcharged _
    (session_sign_bound P adv _ _ qs hs) {} trivial (by simp [bad])
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

theorem main_failure_bound (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₂ := A₂) (A₁ := A₁) .first) (x₁ : Nonzero F₁) (qa₁ qaC qs : Nat)
    (ha₁ : ∀ pk x, IsQueryBoundP (adv.main pk x) firstQuery qa₁)
    (haC : ∀ pk x, IsQueryBoundP (adv.main pk x) combineQuery qaC)
    (hs : ∀ pk x, IsQueryBoundP (adv.main pk x) signQuery qs) :
    Pr{let out ← simulateQ primitiveImpl (main P adv (x₁.val • P.first.generator))}[out.state.badSim] ≤
      (qs : ℝ≥0∞) * ((RealEnvelope.n₁ : ℝ≥0∞)⁻¹ +
        ((qa₁ + qs + 1 : Nat) : ℝ≥0∞) / ((RealEnvelope.n₁ - 1 : Nat) : ℝ≥0∞) +
        ((qaC + qs + 1 : Nat) : ℝ≥0∞) / (2^256 : ℝ≥0∞)) := by
  have he : Pr{let out ← simulateQ primitiveImpl (main P adv (x₁.val • P.first.generator))}[
      out.state.badSim] =
      Pr{let out ← simulateQ primitiveImpl (main P adv (x₁.val • P.first.generator))}[
        out.state.badSim ∧ out.state.first.values.length ≤ qa₁ + qs + 1 ∧
          out.state.combine.keys.length ≤ qaC + qs + 1] := by
    apply prEvent_congr_of_support
    intro out hout
    have hr := support_simulateQ_subset primitiveImpl (main P adv _) hout
    have h₁ := (main_sizes P adv _ qa₁ qaC qs ha₁ haC hs out hr).1
    have hc := main_combine_keys P adv _ qaC qs haC hs out hr
    exact ⟨fun h => ⟨h, h₁, hc⟩, And.left⟩
  rw [he, main_sessions]
  apply prEvent_bind_le_of_forall_le
  intro x₂
  unfold sessionExperiment
  rw [prEvent_map]
  exact session_failure_bounded P adv x₂ x₁ qs (qa₁ + qs + 1) (qaC + qs + 1) (hs _ _)

end DualCurveSecurity.FirstReduction
