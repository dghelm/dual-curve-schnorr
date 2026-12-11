module

public import DualCurveSecurity.Flat.Reduction.Second.Factors
public import DualCurveSecurity.Freshness

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp ENNReal
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- An old arbitrary byte address rules out at most one surviving nonzero
nonce, for each fixed companion nonce. No collision bound is involved. -/
theorem old_flat_input (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (k : Nonzero F₁) (m : Message) (hm : Flat.inDomain m) (t : Managed.Table Cell) :
    Pr{let nonce ← $ᵗ (Nonzero F₂)}[(t.lookup (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m)).isSome] ≤
      (t.keys.length : ℝ≥0∞) / ((RealEnvelope.n₂-1 : Nat) : ℝ≥0∞) := by
  have hi : Function.Injective (fun nonce : Nonzero F₂ => Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m) := by
    intro a b he
    apply Subtype.ext
    have hparsed := Flat.flatInput_injective P (r := (k.val • P.first.generator, a.val • P.second.generator)) (r' := (k.val • P.first.generator, b.val • P.second.generator)) (p := (x.val • P.first.generator, target.val • P.second.generator)) (p' := (x.val • P.first.generator, target.val • P.second.generator))
      ⟨P.first.smul_ne_zero k.property,P.second.smul_ne_zero a.property⟩
      ⟨P.first.smul_ne_zero k.property,P.second.smul_ne_zero b.property⟩
      ⟨P.first.smul_ne_zero x.property,P.second.smul_ne_zero target.property⟩
      ⟨P.first.smul_ne_zero x.property,P.second.smul_ne_zero target.property⟩ hm hm he
    exact P.cyclic₂.injective (congrArg Prod.snd hparsed.1)
  simpa only [div_eq_mul_inv] using
    Managed.table_hit_le t _ (((RealEnvelope.n₂-1 : Nat) : ℝ≥0∞)⁻¹) (fun b => by
      simpa only [Nat.card_eq_fintype_card,Sampling.nonzero_card,ZMod.card] using
        SampleableType.prEvent_uniformSample_apply_eq_le hi b)

theorem nonzero_sign_failure_bound (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (m : Message) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((nonzeroSign P x target m).run s)}[z.2.badSim] ≤
      (s.cache.keys.length : ℝ≥0∞) / ((RealEnvelope.n₂-1 : Nat) : ℝ≥0∞) := by
  rw [nonzero_sign_factor]
  by_cases hm : ¬ Flat.inDomain m
  · simp [hm,Source.Reduction.returnReply_run,hs]
  · rw [ite_eq_right hm]
    apply prEvent_bind_le_of_forall_le
    intro e
    simp_rw [tail_factor]
    have hswap := EvalDistEq.prEvent_eq (EvalDistEq.bind_bind_swap ($ᵗ (Nonzero F₂))
      (Sampling.directNonzero RealEnvelope.n₁ (by decide))
      (fun nonce k => simulateQ primitiveImpl ((program (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m) e m
        (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨k.val + RealEnvelope.reduce₁ e*x.val,nonce.val + RealEnvelope.reduce₂ e*target.val,e⟩ : Signature F₁ F₂)))).run s)))
      (fun z => z.2.badSim = true)
    rw [hswap]
    apply prEvent_bind_le_of_forall_le
    intro k
    have heq : Pr{let z ← (do
        let nonce ← $ᵗ (Nonzero F₂)
        simulateQ primitiveImpl ((program (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m) e m
          (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨k.val + RealEnvelope.reduce₁ e*x.val,nonce.val + RealEnvelope.reduce₂ e*target.val,e⟩ : Signature F₁ F₂)))).run s))}[z.2.badSim] =
      Pr{let nonce ← $ᵗ (Nonzero F₂)}[(s.cache.lookup (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m)).isSome] := by
      have hp := prEvent_bind_congr_of_forall ($ᵗ (Nonzero F₂))
        (fun nonce => simulateQ primitiveImpl ((program (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m) e m
          (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨k.val + RealEnvelope.reduce₁ e*x.val,nonce.val + RealEnvelope.reduce₂ e*target.val,e⟩ : Signature F₁ F₂)))).run s))
        (fun nonce => pure nonce : Nonzero F₂ → ProbComp (Nonzero F₂))
        (fun _ z => z.2.badSim = true)
        (fun _ nonce => (s.cache.lookup (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m)).isSome = true) (by
          intro nonce
          rw [program_badSim _ _ _ _ s hs]
          cases hc : s.cache.lookup (Flat.flatInput P (k.val • P.first.generator) (nonce.val • P.second.generator) (x.val • P.first.generator) (target.val • P.second.generator) m) <;> simp [hc])
      simpa only [prEvent_norm,pure_bind] using hp
    rw [heq]
    exact old_flat_input P x target k m (not_not.mp hm) s.cache

/-- Identity and old-address failures are the only local signing charges. -/
theorem full_sign_failure_bound [DecidableEq A₂] (P : Parameters A₁ A₂) (x : Nonzero F₁)
    (target : Nonzero F₂) (m : Message) (s : State) (hs : s.badSim = false) :
    Pr{let z ← simulateQ primitiveImpl ((sign P x (target.val • P.second.generator) m).run s)}[z.2.badSim] ≤
      (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ + (s.cache.keys.length : ℝ≥0∞) / ((RealEnvelope.n₂-1 : Nat) : ℝ≥0∞) := by
  let : MeasurableSpace (Envelope × State) := ⊤
  let nz := simulateQ primitiveImpl ((nonzeroSign P x target m).run s)
  let full := simulateQ primitiveImpl ((sign P x (target.val • P.second.generator) m).run s)
  have hc : Pr{let z ← nz}[¬z.2.badSim] ≤ Pr{let z ← full}[¬z.2.badSim] + (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ :=
    (prEvent_le_prEvent_add_measureETVDist nz full _ Measurable.of_discrete).trans
      (add_le_add le_rfl (sign_nonzero_tv P x target m s))
  have h := Sampling.reverse_event_bound nz full (RealEnvelope.n₂ : ℝ≥0∞)⁻¹ (fun z => z.2.badSim = true) hc
  exact (h.trans (add_le_add (nonzero_sign_failure_bound P x target m s hs) le_rfl)).trans (le_of_eq (add_comm _ _))

end DualCurveSecurity.Flat.Reduction.Second
