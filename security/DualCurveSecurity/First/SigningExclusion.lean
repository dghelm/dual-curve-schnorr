module

public import DualCurveSecurity.First.SigningOrigin

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec

theorem inner_inputs_eq_of_mem {t : Fixing.Trace Bytes Bytes}
    (hn : ¬ Fixing.InnerCollision t) {x y h : Bytes}
    (hx : Fixing.Event.inner x h ∈ t) (hy : Fixing.Event.inner y h ∈ t) : x = y := by
  by_contra hne
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp hx
  obtain ⟨b, hb⟩ := List.mem_iff_get.mp hy
  exact hn ⟨a.val, b.val, x, y, h,
    List.getElem?_eq_some_iff.mpr ⟨a.isLt, ha⟩,
    List.getElem?_eq_some_iff.mpr ⟨b.isLt, hb⟩, hne⟩

variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

/-- A verified signing-origin combiner cell can only certify a message already
signed, unless the surviving inner trace contains a collision. -/
theorem signing_origin_not_fresh (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (bs : Envelope) (s t : State) (w : VerificationWitness P pk m bs s t)
    (hg : SigningGood P pk.1 t) (hn : ¬ Fixing.InnerCollision t.trace)
    (hc : t.combine.lookup (P.combineForFirst pk.2 pk.1
      w.secondDigest w.firstDigest) = some (w.signature.challenge, .signing)) : m ∈ t.signed := by
  obtain ⟨old, r, h, hms, hmd, hr, hf, hin⟩ := hg _ _ hc
  have hh : h.bytes = w.firstDigest.bytes :=
    hf.symm.trans (firstField_combineInput P pk w.firstDigest w.secondDigest w.valid.1 w.valid.2.1)
  have hnew : Fixing.Event.inner
      (innerInput P.encoding₁ (P.reconstructed pk w.signature).1 pk.1 m)
      w.firstDigest.bytes ∈ t.trace := by
    rw [w.events]
    exact List.mem_append_right _ (by simp)
  rw [hh] at hin
  have hi := inner_inputs_eq_of_mem hn hin hnew
  have hm := (Encoding.innerInput_injective P.encoding₁ r pk.1
    (P.reconstructed pk w.signature).1 pk.1 old m hr w.valid.1
    w.valid.2.2.2.1 w.valid.1 hmd w.valid.2.2.1 hi).2.2
  simpa only [hm] using hms

end DualCurveSecurity.FirstManaged
