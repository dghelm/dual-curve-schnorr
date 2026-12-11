module

public import DualCurveSecurity.Scheme
public import Statements.Extraction
public import Statements.Witnesses
public import DualCurveSecurity.Encoding
public import DualCurveSecurity.Fixing

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity
open DCS

theorem second_residue_injective : Function.Injective RealEnvelope.reduce₂ := by
  intro e f hef
  apply challengeEquiv.injective
  apply Fin.ext
  change e.value = f.value
  simpa only [real_second_reduction_identity] using congrArg ZMod.val hef

namespace Suite
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

def extractSecond (s t : Signature F₁ F₂) : F₂ :=
  (RealEnvelope.reduce₂ s.challenge - RealEnvelope.reduce₂ t.challenge)⁻¹ * (s.s₂ - t.s₂)

/-- Extraction consumes equality of only the surviving reconstructed nonce.
The companion component and its residues play no part in this conclusion. -/
theorem extractSecond_secret (P : Suite A₁ A₂) (x : F₂) (p₁ : A₁)
    (s t : Signature F₁ F₂)
    (hr : (P.reconstructed (p₁, x • P.second.generator) s).2 =
      (P.reconstructed (p₁, x • P.second.generator) t).2)
    (he : s.challenge ≠ t.challenge) : extractSecond s t = x := by
  have hs : ResponseRelation P.second (x • P.second.generator)
      (P.reconstructed (p₁, x • P.second.generator) s).2
      (RealEnvelope.reduce₂ s.challenge) s.s₂ := by
    simp [ResponseRelation, reconstructed]
  have ht : ResponseRelation P.second (x • P.second.generator)
      (P.reconstructed (p₁, x • P.second.generator) s).2
      (RealEnvelope.reduce₂ t.challenge) t.s₂ := by
    rw [hr]
    simp [ResponseRelation, reconstructed]
  exact extract_secret P.second x _ _ _ _ _ hs ht
    (sub_ne_zero.mpr (fun h => he (second_residue_injective h)))

/-- Deterministic last step of the replay argument, with the exact byte inner
inputs. The probabilistic state/path correspondence is deliberately separate. -/
theorem extractSecond_of_traces (P : Suite A₁ A₂) (x : Nonzero F₂) (p₁ : A₁)
    (m n : Message) (s t : Signature F₁ F₂)
    (u v : Fixing.Trace Bytes Bytes) (c a b : Nat) (h : Bytes)
    (hm : inDomain m) (hn : inDomain n)
    (hs : (P.reconstructed (p₁, x.val • P.second.generator) s).2 ≠ 0)
    (ht : (P.reconstructed (p₁, x.val • P.second.generator) t).2 ≠ 0)
    (huc : u[c]? = some (.combine h)) (hvc : v[c]? = some (.combine h))
    (hua : u[a]? = some (.inner (innerInput P.encoding₂
      (P.reconstructed (p₁, x.val • P.second.generator) s).2
      (x.val • P.second.generator) m) h))
    (hvb : v[b]? = some (.inner (innerInput P.encoding₂
      (P.reconstructed (p₁, x.val • P.second.generator) t).2
      (x.val • P.second.generator) n) h))
    (hu : Fixing.Consistent u) (hv : Fixing.Consistent v)
    (hcu : ¬ Fixing.InnerCollision u) (hcv : ¬ Fixing.InnerCollision v)
    (hlu : ¬ Fixing.LateFirstPreimage u) (hlv : ¬ Fixing.LateFirstPreimage v)
    (hprefix : ∀ k, k < c → u[k]? = v[k]?)
    (he : s.challenge ≠ t.challenge) : extractSecond s t = x.val := by
  have hi := Fixing.shared_prefix_fixes_commitment id u v c a b _ _ h
    huc hvc hua hvb hu hv hcu hcv hlu hlv hprefix
  have hp := P.second.smul_ne_zero x.property
  exact P.extractSecond_secret x.val p₁ s t
    (Encoding.innerInput_injective P.encoding₂ _ _ _ _ m n hs hp ht hp hm hn hi).1 he

end Suite
end DualCurveSecurity
