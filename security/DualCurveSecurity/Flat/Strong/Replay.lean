module

public import DualCurveSecurity.Flat.Adapter

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Strong
open DCS OracleSpec

/-- The event on the accepted candidate and the actual signing replies. -/
def success {A : Type} (honest other : A) (m : Message) (bs : Envelope)
    (log : QueryLog SignSpec) (verified : Bool) : Prop :=
  verified = true ∧ (other ≠ honest ∨ SignatureAlg.signingLogContains log m bs = false)

theorem success_iff {A : Type} [DecidableEq A] (honest other : A) (m : Message)
    (bs : Envelope) (log : QueryLog SignSpec) (verified : Bool) :
    success honest other m bs log verified ↔
      ((decide (other ≠ honest) || !SignatureAlg.signingLogContains log m bs) && verified) = true := by
  simp [success, and_comm]

theorem not_success_of_replay {A : Type} {honest other : A} {m : Message} {bs : Envelope}
    {log : QueryLog SignSpec} {verified : Bool} (hkey : other = honest)
    (hpair : SignatureAlg.signingLogContains log m bs = true) :
    ¬success honest other m bs log verified := by
  simp [success, hkey, hpair]

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- A valid candidate at the same flat address and raw answer as a returned
signature fixes the honest companion and the exact logged message/byte pair. -/
theorem programmed_excludes_success (P : Parameters A₁ A₂) (side : Survivor) (pk : A₁ × A₂)
    (other : CompanionPoint A₁ A₂ side) {m signed : Message} {a b : Bytes}
    {s t : Signature F₁ F₂}
    (ha : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ a = .ok s)
    (hb : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ b = .ok t)
    (hv : earlyValid P (withCompanion side pk other) m s) (hw : earlyValid P pk signed t)
    (he : s.challenge = t.challenge)
    (hinput : let actual := withCompanion side pk other
      flatInput P (P.reconstructed actual s).1 (P.reconstructed actual s).2 actual.1 actual.2 m =
        flatInput P (P.reconstructed pk t).1 (P.reconstructed pk t).2 pk.1 pk.2 signed)
    (log : QueryLog SignSpec) (hmem : ⟨signed, some b⟩ ∈ log) (verified : Bool) :
    ¬success (honestCompanion side pk) other m (some a) log verified := by
  obtain ⟨hk, rfl, rfl⟩ := canonical_bytes_at_input P ha hb hv hw he hinput
  have hother : other = honestCompanion side pk := by
    cases side with
    | first => exact congrArg Prod.snd hk
    | second => exact congrArg Prod.fst hk
  apply not_success_of_replay hother
  simpa only [SignatureAlg.signingLogContains, decide_eq_true_eq] using hmem

end DualCurveSecurity.Flat.Strong
