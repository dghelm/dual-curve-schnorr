module

public import DualCurveSecurity.NonzeroGame

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem nonzero_sign_factor (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) (s : State) :
    simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s) =
      (if ¬ inDomain m then pure (none, s) else do
        let e ← $ᵗ Challenge
        let k ← $ᵗ (Nonzero F₂)
        simulateQ primitiveImpl ((signDispatch P x₁ (x₂ • P.second.generator) m e
          (some (k.val • P.second.generator, k.val + RealEnvelope.reduce₂ e * x₂))).run s)) := by
  by_cases hm : ¬ inDomain m <;> simp [nonzeroSign, hm, StateT.run_bind, privateSample]

omit [DecidableEq A₁] in
theorem nonzero_sign_support (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) (s : State) :
    support (simulateQ primitiveImpl ((nonzeroSign P x₁ x₂ m).run s)) ⊆
      support (simulateQ primitiveImpl ((sign P x₁ (x₂ • P.second.generator) m).run s)) := by
  rw [nonzero_sign_factor, sign_factor]
  by_cases hm : ¬ inDomain m
  · simp only [ite_eq_left hm]
    exact Set.Subset.rfl
  · simp only [ite_eq_right hm]
    intro z hz
    obtain ⟨e, he, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨k, _, hz⟩ := mem_support_bind_peel _ _ hz
    apply (mem_support_bind_iff _ _ _).mpr
    refine ⟨e, he, ?_⟩
    apply (mem_support_bind_iff _ _ _).mpr
    refine ⟨some (k.val • P.second.generator, k.val + RealEnvelope.reduce₂ e * x₂), ?_, hz⟩
    rw [Sampling.oneShotSimulator, support_map]
    refine ⟨k.val + RealEnvelope.reduce₂ e * x₂, by simp, ?_⟩
    simp [Sampling.oneShotOutput, Component.reconstruct, P.second.smul_ne_zero k.property]

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
theorem simulate_joint_support {ι V : Type} {spec : OracleSpec ι}
    (impl₁ impl₂ : QueryImpl spec (StateT State ProbComp))
    (hstep : ∀ q s, support ((impl₁ q).run s) ⊆ support ((impl₂ q).run s))
    (oa : OracleComp spec V) :
    ∀ s, support ((simulateQ impl₁ oa).run s) ⊆ support ((simulateQ impl₂ oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure v => intro s; simp
  | query_bind q k ih =>
    intro s z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz ⊢
    obtain ⟨r, hr, hz⟩ := mem_support_bind_peel _ _ hz
    exact (mem_support_bind_iff _ _ _).mpr ⟨r, hstep q s hr, ih r.1 r.2 hz⟩

omit [DecidableEq A₁] in
theorem nonzero_interaction_support (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂)
    (oa : OracleComp SigningBase (Message × Envelope)) (s : State) :
    support ((simulateQ (nonzeroHandler P x₁ x₂) oa).run s) ⊆
      support ((simulateQ (primitiveImpl.mapStateTBase (handler P x₁ (x₂ • P.second.generator))) oa).run s) := by
  apply simulate_joint_support
  rintro (q | m) t
  · exact Set.Subset.rfl
  · exact nonzero_sign_support P x₁ x₂ m t

/-- Inclusion preserves the complete returned state, including the managed
trace and selector metadata. It does not identify the two primitive logs. -/
theorem nonzero_main_source_support (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₂ : F₂) :
    support (nonzeroMain P adv x₂) ⊆
      support (simulateQ primitiveImpl (main P adv (x₂ • P.second.generator))) := by
  rw [main_erased]
  intro out hout
  unfold nonzeroMain at hout
  obtain ⟨x₁, hx₁, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  apply (mem_support_bind_iff _ _ _).mpr
  refine ⟨x₁, hx₁, ?_⟩
  apply (mem_support_bind_iff _ _ _).mpr
  exact ⟨r, nonzero_interaction_support P x₁ x₂ _ {} hr, hout⟩

theorem nonzero_main_raw_support (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (x₂ : F₂)
    (out : Output A₂) (hout : out ∈ support (nonzeroMain P adv x₂)) :
    out ∈ support (main P adv (x₂ • P.second.generator)) :=
  support_simulateQ_subset primitiveImpl _ (nonzero_main_source_support P adv x₂ hout)

end DualCurveSecurity.SecondReduction
