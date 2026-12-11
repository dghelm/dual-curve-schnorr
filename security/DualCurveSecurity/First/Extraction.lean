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

namespace Suite
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Companion-first arguments for an A₁ simulation; bytes remain in SPEC order. -/
def combineForFirst (P : Suite A₁ A₂) (p₂ : A₂) (p₁ : A₁) (h₂ h₁ : Challenge) : Bytes :=
  combineInput P.encoding₁ P.encoding₂ p₁ p₂ h₁ h₂

/-- Companion-first response arguments; serialization remains s₁ || s₂ || e. -/
def envelopeForFirst (s₂ : F₂) (s₁ : F₁) (e : Challenge) : Bytes :=
  envelope ⟨s₁, s₂, e⟩

def extractFirst (s t : Signature F₁ F₂) : F₁ :=
  (RealEnvelope.reduce₁ s.challenge - RealEnvelope.reduce₁ t.challenge)⁻¹ * (s.s₁ - t.s₁)

/-- Extraction consumes equality of only the surviving reconstructed nonce.
The companion component and its residues play no part in this conclusion. -/
theorem extractFirst_secret (P : Suite A₁ A₂) (x : F₁) (p₂ : A₂)
    (s t : Signature F₁ F₂)
    (hr : (P.reconstructed (x • P.first.generator, p₂) s).1 =
      (P.reconstructed (x • P.first.generator, p₂) t).1)
    (he : RealEnvelope.reduce₁ s.challenge ≠ RealEnvelope.reduce₁ t.challenge) : extractFirst s t = x := by
  have hs : ResponseRelation P.first (x • P.first.generator)
      (P.reconstructed (x • P.first.generator, p₂) s).1
      (RealEnvelope.reduce₁ s.challenge) s.s₁ := by
    simp [ResponseRelation, reconstructed]
  have ht : ResponseRelation P.first (x • P.first.generator)
      (P.reconstructed (x • P.first.generator, p₂) s).1
      (RealEnvelope.reduce₁ t.challenge) t.s₁ := by
    rw [hr]
    simp [ResponseRelation, reconstructed]
  exact extract_secret P.first x _ _ _ _ _ hs ht
    (sub_ne_zero.mpr he)

/-- Deterministic last step of the replay argument, with the exact byte inner
inputs. The probabilistic state/path correspondence is deliberately separate. -/
theorem extractFirst_of_traces (P : Suite A₁ A₂) (x : Nonzero F₁) (p₂ : A₂)
    (m n : Message) (s t : Signature F₁ F₂)
    (u v : Fixing.Trace Bytes Bytes) (c a b : Nat) (h : Bytes)
    (hm : inDomain m) (hn : inDomain n)
    (hs : (P.reconstructed (x.val • P.first.generator, p₂) s).1 ≠ 0)
    (ht : (P.reconstructed (x.val • P.first.generator, p₂) t).1 ≠ 0)
    (huc : u[c]? = some (.combine h)) (hvc : v[c]? = some (.combine h))
    (hua : u[a]? = some (.inner (innerInput P.encoding₁
      (P.reconstructed (x.val • P.first.generator, p₂) s).1
      (x.val • P.first.generator) m) h))
    (hvb : v[b]? = some (.inner (innerInput P.encoding₁
      (P.reconstructed (x.val • P.first.generator, p₂) t).1
      (x.val • P.first.generator) n) h))
    (hu : Fixing.Consistent u) (hv : Fixing.Consistent v)
    (hcu : ¬ Fixing.InnerCollision u) (hcv : ¬ Fixing.InnerCollision v)
    (hlu : ¬ Fixing.LateFirstPreimage u) (hlv : ¬ Fixing.LateFirstPreimage v)
    (hprefix : ∀ k, k < c → u[k]? = v[k]?)
    (he : RealEnvelope.reduce₁ s.challenge ≠ RealEnvelope.reduce₁ t.challenge) : extractFirst s t = x.val := by
  have hi := Fixing.shared_prefix_fixes_commitment id u v c a b _ _ h
    huc hvc hua hvb hu hv hcu hcv hlu hlv hprefix
  have hp := P.first.smul_ne_zero x.property
  exact P.extractFirst_secret x.val p₂ s t
    (Encoding.innerInput_injective P.encoding₁ _ _ _ _ m n hs hp ht hp hm hn hi).1 he

end Suite
end DualCurveSecurity
