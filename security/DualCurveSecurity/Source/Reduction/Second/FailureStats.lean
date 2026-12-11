module

public import DualCurveSecurity.Source.Reduction.Second.Factors
public import DualCurveSecurity.Source.Reduction.ProgrammingFault

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Freshness is checked against the ONE table before either inner call. -/
theorem fresh_tail_fault (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r : A₂) (response : F₂) (s : State) (hs : s.badSim = false)
    (hy : y ≠ 0) (hr : r ≠ 0)
    (hc : s.cache.lookup (Source.innerInput P.encoding₂ r y m.2) = none) :
    Pr{let z ← simulateQ primitiveImpl ((signTail P x y m e r response).run s)}[z.2.badSim] ≤
      (s.cache.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [tail_factor]
  have hold : (s.cache.lookup (Source.innerInput P.encoding₂ r y m.2)).isSome = false := by simp [hc]
  simp only [hold, Bool.false_eq_true, ↓reduceIte]
  apply prEvent_bind_le_of_forall_le
  intro k
  apply pair_program_fault .second
    (Source.innerInput P.encoding₁ (k.val • P.first.generator) (x.val • P.first.generator) m.2)
    (Source.innerInput P.encoding₂ r y m.2) (fun u v => ⟨m, ⟨k.val + RealEnvelope.reduce₁ e * x.val, response, e⟩, u, v⟩)
  · exact inner_length_ne64 P.encoding₁ (by decide) _ _ _ (P.first.smul_ne_zero k.property)
      (P.first.smul_ne_zero x.property)
  · exact inner_length_ne64 P.encoding₂ (by decide) _ _ _ hr hy
  · exact (inner_roles_ne P.encoding₁ P.encoding₂ _ _ r y m.2 (P.first.smul_ne_zero k.property) (P.first.smul_ne_zero x.property) hr hy).symm
  · intro u v; rfl
  · exact hs
  · exact hc

/-- Local normalized-sampler bound before conditioning on any success event. -/
theorem nonzero_sign_failure_bound (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x target m).run s)}[z.2.badSim] ≤
      (s.cache.keys.length : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) +
        (s.cache.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  rw [nonzero_sign_factor]
  by_cases hm : ¬ Source.inDomain m
  · simp [hm, returnReply_run, hs]
  · rw [ite_eq_right hm]
    apply prEvent_bind_le_of_forall_le
    intro e
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun k : Nonzero F₂ => (s.cache.lookup (Source.innerInput P.encoding₂
        (k.val • P.second.generator) (target.val • P.second.generator) m.2)).isSome)
      (fun z : Envelope × State => z.2.badSim) (ε := (s.cache.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞))
      (fun k _ hn => ?_)).trans (add_le_add ?_ le_rfl)
    · have hc : s.cache.lookup (Source.innerInput P.encoding₂
          (k.val • P.second.generator) (target.val • P.second.generator) m.2) = none := by
        cases ht : s.cache.lookup (Source.innerInput P.encoding₂
          (k.val • P.second.generator) (target.val • P.second.generator) m.2) with
        | none => rfl
        | some h => exact (hn (by simp [ht])).elim
      exact fresh_tail_fault P x _ m e _ _ s hs (P.second.smul_ne_zero target.property)
        (P.second.smul_ne_zero k.property) hc
    · simpa only [ZMod.card] using old_inner_input P.second P.encoding₂
        (target.val • P.second.generator) m.2 (P.second.smul_ne_zero target.property) s.cache

/-- The full-field identity atom is charged exactly once by this local bound. -/
theorem full_sign_failure_bound [DecidableEq A₂] (P : Parameters A₁ A₂)
    (x : Nonzero F₁) (target : Nonzero F₂) (m : Message) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x (target.val • P.second.generator) m).run s)}[z.2.badSim] ≤
      (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ +
        (s.cache.keys.length : ℝ≥0∞) / ((RealEnvelope.n₂ - 1 : Nat) : ℝ≥0∞) +
        (s.cache.keys.length : ℝ≥0∞) / (2^256 : ℝ≥0∞) := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let nz := simulateQ primitiveImpl ((nonzeroSign P x target m).run s)
  let full := simulateQ primitiveImpl ((sign P x (target.val • P.second.generator) m).run s)
  have hc : Pr{let z ← nz}[¬ z.2.badSim] ≤ Pr{let z ← full}[¬ z.2.badSim] +
      (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ :=
    (prEvent_le_prEvent_add_measureETVDist nz full _ Measurable.of_discrete).trans
      (add_le_add le_rfl (sign_nonzero_tv P x target m s))
  have hr := Sampling.reverse_event_bound nz full (RealEnvelope.n₂ : ℝ≥0∞)⁻¹
    (fun z => z.2.badSim = true) hc
  refine (hr.trans (add_le_add (nonzero_sign_failure_bound P x target m s hs) le_rfl)).trans
    (le_of_eq ?_)
  ac_rfl

end DualCurveSecurity.Source.Reduction.Second
