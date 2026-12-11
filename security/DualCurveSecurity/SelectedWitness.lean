module

public import DualCurveSecurity.VerificationWitness
public import DualCurveSecurity.SecondSafety
public import DualCurveSecurity.SecondFocus

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem select_details (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (verified : Bool) (s : State) (c : Candidate A₂)
    (h : select P pk m bs verified s = some c) :
    verified = true ∧ ∃ bytes input,
      bs = some bytes ∧
      (decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes).toOption = some c.signature ∧
      s.lastCombine = some input ∧
      s.combine.lookup input = some (c.signature.challenge, .adversary c.ordinal c.position) ∧
      c.commitment = (P.reconstructed pk c.signature).2 := by
  unfold select at h
  split at h
  · cases h
  next hfail =>
    have hv : verified = true := by
      cases he : verified with
      | false => exact False.elim (hfail (by simp [he]))
      | true => rfl
    obtain ⟨bytes, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sig, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨input, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e, origin⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    cases origin with
    | signing => cases h
    | verification => cases h
    | adversary ordinal position =>
      dsimp only at h
      by_cases heq : e = sig.challenge
      · rw [ite_eq_left heq] at h
        have hc' := Option.some.inj h
        rw [← hc']
        exact ⟨hv, bytes, input, hb, hd, hl, heq ▸ he, rfl⟩
      · rw [ite_eq_right heq] at h
        cases h

structure SelectedTranscript (P : Suite A₁ A₂) (y : A₂) (s : State) (c : Candidate A₂) where
  companion : A₁
  message : Message
  digest : Challenge
  input : Bytes
  valid : P.earlyValid (companion, y) message c.signature
  commitment : c.commitment = (P.reconstructed (companion, y) c.signature).2
  origin : s.combine.lookup input = some (c.signature.challenge, .adversary c.ordinal c.position)
  survivingField : secondField input = digest.bytes
  innerEvent : ∃ a : Nat, s.trace[a]? =
    some (Fixing.Event.inner (innerInput P.encoding₂ c.commitment y message) digest.bytes)

/-- Every selected output carries the actual final verifier's surviving-inner
preimage and the exact adversarial-origin combiner input. -/
theorem main_selected_transcript (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (out : Output A₂) (hs : out ∈ support (main P adv y)) (c : Candidate A₂)
    (hc : out.selected = some c) : Nonempty (SelectedTranscript P y out.state c) := by
  rw [main] at hs
  obtain ⟨x₁, _, hs⟩ := mem_support_bind_peel _ _ hs
  obtain ⟨result, _, hs⟩ := mem_support_bind_peel _ _ hs
  obtain ⟨last, hl, ho⟩ := mem_support_bind_peel _ _ hs
  rw [support_pure, Set.mem_singleton_iff] at ho
  subst out
  obtain ⟨hv, bytes, input, hb, hd, hlast, hcell, hcommit⟩ :=
    select_details P _ _ _ _ _ c hc
  have hl' : (true, last.2) ∈ support ((simulateQ (baseImpl false)
      (P.verify (x₁.val • P.first.generator, y) result.1.1 result.1.2)).run result.2) := by
    have he : last = (true, last.2) := Prod.ext hv rfl
    rwa [he] at hl
  obtain ⟨w⟩ := verify_success_witness P _ _ _ _ _ hl'
  have hbytes : bytes = w.bytes := Option.some.inj (hb.symm.trans w.envelope_eq)
  subst bytes
  have hsig : w.signature = c.signature := by
    rw [w.decoded] at hd
    exact Option.some.inj hd
  have hinput : input = combineInput P.encoding₁ P.encoding₂
      (x₁.val • P.first.generator) y w.firstDigest w.secondDigest :=
    Option.some.inj (hlast.symm.trans w.last)
  subst input
  refine ⟨⟨x₁.val • P.first.generator, result.1.1, w.secondDigest, _,
    hsig ▸ w.valid, hcommit, hcell, ?_, ?_⟩⟩
  · exact secondField_combineInput P _ w.firstDigest w.secondDigest w.valid.1 w.valid.2.1
  · refine ⟨result.2.trace.length, ?_⟩
    rw [w.events]
    simp only [List.getElem?_append_right (Nat.le_refl result.2.trace.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, Fixing.Event.inner.injEq]
    exact ⟨by rw [hcommit, ← hsig], True.intro⟩

end DualCurveSecurity.SecondReduction
