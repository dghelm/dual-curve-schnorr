module

public import DualCurveSecurity.Flat.Reduction.First.Factors
public import DualCurveSecurity.Freshness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.First
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- An old arbitrary byte address rules out at most one surviving nonzero
nonce, for each fixed companion nonce. No collision bound is involved. -/
theorem old_flat_input (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (k : Nonzero F₂) (m : Message) (hm : Flat.inDomain m) (t : Managed.Table Cell) :
    Pr{let nonce ← $ᵗ (Nonzero F₁)}[(t.lookup (Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m)).isSome] ≤
      (t.keys.length : ℝ≥0∞) / ((RealEnvelope.n₁-1 : Nat) : ℝ≥0∞) := by
  have hi : Function.Injective (fun nonce : Nonzero F₁ => Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m) := by
    intro a b he
    apply Subtype.ext
    have hparsed := Flat.flatInput_injective P (r := (a.val • P.first.generator, k.val • P.second.generator)) (r' := (b.val • P.first.generator, k.val • P.second.generator)) (p := (target.val • P.first.generator, x.val • P.second.generator)) (p' := (target.val • P.first.generator, x.val • P.second.generator))
      ⟨P.first.smul_ne_zero a.property,P.second.smul_ne_zero k.property⟩
      ⟨P.first.smul_ne_zero b.property,P.second.smul_ne_zero k.property⟩
      ⟨P.first.smul_ne_zero target.property,P.second.smul_ne_zero x.property⟩
      ⟨P.first.smul_ne_zero target.property,P.second.smul_ne_zero x.property⟩ hm hm he
    exact P.cyclic₁.injective (congrArg Prod.fst hparsed.1)
  simpa only [div_eq_mul_inv] using
    Managed.table_hit_le t _ (((RealEnvelope.n₁-1 : Nat) : ℝ≥0∞)⁻¹) (fun b => by
      simpa only [Nat.card_eq_fintype_card,Sampling.nonzero_card,ZMod.card] using
        SampleableType.prEvent_uniformSample_apply_eq_le hi b)

theorem nonzero_sign_failure_bound (P : Parameters A₁ A₂) (x : Nonzero F₂) (target : Nonzero F₁)
    (m : Message) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x target m).run s)}[z.2.badSim] ≤
      (s.cache.keys.length : ℝ≥0∞) / ((RealEnvelope.n₁-1 : Nat) : ℝ≥0∞) := by
  rw [nonzero_sign_factor]
  by_cases hm : ¬ Flat.inDomain m
  · simp [hm,Source.Reduction.returnReply_run,hs]
  · rw [ite_eq_right hm]
    apply prEvent_bind_le_of_forall_le
    intro e
    simp_rw [tail_factor]
    have hswap := EvalDistEq.prEvent_eq (EvalDistEq.bind_bind_swap ($ᵗ (Nonzero F₁))
      (Sampling.directNonzero RealEnvelope.n₂ (by decide))
      (fun nonce k => simulateQ primitiveImpl ((program (Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m) e m
        (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨nonce.val + RealEnvelope.reduce₁ e*target.val,k.val + RealEnvelope.reduce₂ e*x.val,e⟩ : Signature F₁ F₂)))).run s)))
      (fun z => z.2.badSim = true)
    rw [hswap]
    apply prEvent_bind_le_of_forall_le
    intro k
    have heq : Pr{let z ← (do
        let nonce ← $ᵗ (Nonzero F₁)
        simulateQ primitiveImpl ((program (Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m) e m
          (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨nonce.val + RealEnvelope.reduce₁ e*target.val,k.val + RealEnvelope.reduce₂ e*x.val,e⟩ : Signature F₁ F₂)))).run s))}[z.2.badSim] =
      Pr{let nonce ← $ᵗ (Nonzero F₁)}[(s.cache.lookup (Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m)).isSome] := by
      have hp := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₁))
        (fun nonce => simulateQ primitiveImpl ((program (Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m) e m
          (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨nonce.val + RealEnvelope.reduce₁ e*target.val,k.val + RealEnvelope.reduce₂ e*x.val,e⟩ : Signature F₁ F₂)))).run s))
        (fun nonce => pure nonce : Nonzero F₁ → ProbComp (Nonzero F₁))
        (fun _ z => z.2.badSim = true)
        (fun _ nonce => (s.cache.lookup (Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m)).isSome = true) (by
          intro nonce
          rw [program_badSim _ _ _ _ s hs]
          cases hc : s.cache.lookup (Flat.flatInput P (nonce.val • P.first.generator) (k.val • P.second.generator) (target.val • P.first.generator) (x.val • P.second.generator) m) <;> simp [hc])
      simpa only [prEvent_norm,pure_bind] using hp
    rw [heq]
    exact old_flat_input P x target k m (not_not.mp hm) s.cache

/-- Identity and old-address failures are the only local signing charges. -/
theorem full_sign_failure_bound [DecidableEq A₁] (P : Parameters A₁ A₂) (x : Nonzero F₂)
    (target : Nonzero F₁) (m : Message) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x (target.val • P.first.generator) m).run s)}[z.2.badSim] ≤
      (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ + (s.cache.keys.length : ℝ≥0∞) / ((RealEnvelope.n₁-1 : Nat) : ℝ≥0∞) := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let nz := simulateQ primitiveImpl ((nonzeroSign P x target m).run s)
  let full := simulateQ primitiveImpl ((sign P x (target.val • P.first.generator) m).run s)
  have hc : Pr{let z ← nz}[¬z.2.badSim] ≤ Pr{let z ← full}[¬z.2.badSim] + (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ :=
    (prEvent_le_prEvent_add_measureETVDist nz full _ Measurable.of_discrete).trans
      (add_le_add le_rfl (sign_nonzero_tv P x target m s))
  have h := Sampling.reverse_event_bound nz full (RealEnvelope.n₁ : ℝ≥0∞)⁻¹ (fun z => z.2.badSim = true) hc
  exact (h.trans (add_le_add (nonzero_sign_failure_bound P x target m s hs) le_rfl)).trans (le_of_eq (add_comm _ _))

end DualCurveSecurity.Flat.Reduction.First
