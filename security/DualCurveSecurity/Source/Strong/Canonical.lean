module

public import DualCurveSecurity.Source.Games
public import DualCurveSecurity.Strong.Canonical

/-! Identifying a signing reply at the keyless VSRC combiner. The two keys are
recovered from the *inner* inputs, after identifying the two digest fields. -/

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Strong
open DCS OracleComp OracleSpec

private theorem inner_length_ne {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    (hw : 32 < w) (r p : A) (msg : Bytes) (hr : r ≠ 0) (hp : p ≠ 0) :
    (Source.innerInput enc r p msg).length ≠ 64 := by
  simp only [Source.innerInput, List.length_append, enc.length r hr, enc.length p hp]
  omega

/-- The exact freshness predicate of the strong K/B games is false whenever
the changed-key branch and the fresh-pair branch are both excluded by replay. -/
theorem strongFresh_eq_false_of_replay {A₁ A₂ : Type} (side : Survivor) (pk : A₁ × A₂)
    (other : CompanionPoint A₁ A₂ side) (log : QueryLog SignSpec) (m : Message) (bs : Envelope)
    (hpk : withCompanion side pk other = pk)
    (hlog : SignatureAlg.signingLogContains log m bs = true) :
    (by classical exact decide (other ≠ honestCompanion side pk) ||
      !SignatureAlg.signingLogContains log m bs) = false := by
  have he : other = honestCompanion side pk := by
    cases side with
    | first => exact congrArg Prod.snd hpk
    | second => exact congrArg Prod.fst hpk
  simp [he, hlog]

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- A decoded accepted envelope and the two inner lookups made under its own key.
Both lookups use the same partial table. -/
structure Transcript (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (envelope : Envelope) (lookup : Bytes → Option Challenge) where
  bytes : Bytes
  envelope_eq : envelope = some bytes
  sig : Signature F₁ F₂
  decoded : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes = .ok sig
  valid : Source.earlyValid P pk m sig
  firstDigest : Challenge
  secondDigest : Challenge
  first_lookup : lookup (Source.innerInput P.encoding₁ (P.reconstructed pk sig).1 pk.1 m.2) =
    some firstDigest
  second_lookup : lookup (Source.innerInput P.encoding₂ (P.reconstructed pk sig).2 pk.2 m.2) =
    some secondDigest

/-- The combiner fixes only the digest fields. If the common table has a unique non-64-byte
preimage for each of those two outputs, they determine both inner inputs.
Canonical decoding then recovers the exact returned envelope. -/
theorem transcript_eq_at_cell {P : Parameters A₁ A₂} {actual honest : A₁ × A₂}
    {m signed : Message} {bs reply : Envelope} {lookup : Bytes → Option Challenge}
    (v : Transcript P actual m bs lookup) (w : Transcript P honest signed reply lookup)
    (hc : Source.combineInput v.firstDigest v.secondDigest =
      Source.combineInput w.firstDigest w.secondDigest)
    (he : v.sig.challenge = w.sig.challenge)
    (h₁ : ∀ a b : Bytes, a.length ≠ 64 → b.length ≠ 64 → lookup a = some v.firstDigest → lookup b = some v.firstDigest → a = b)
    (h₂ : ∀ a b : Bytes, a.length ≠ 64 → b.length ≠ 64 → lookup a = some v.secondDigest → lookup b = some v.secondDigest → a = b) :
    actual = honest ∧ m = signed ∧ bs = reply := by
  obtain ⟨hd₁, hd₂⟩ := Source.combineInput_injective _ _ _ _ hc
  have hy₁ := h₁ _ _
    (inner_length_ne P.encoding₁ (by decide) _ _ _ v.valid.2.2.2.1 v.valid.1)
    (inner_length_ne P.encoding₁ (by decide) _ _ _ w.valid.2.2.2.1 w.valid.1)
    v.first_lookup (hd₁ ▸ w.first_lookup)
  have hy₂ := h₂ _ _
    (inner_length_ne P.encoding₂ (by decide) _ _ _ v.valid.2.2.2.2 v.valid.2.1)
    (inner_length_ne P.encoding₂ (by decide) _ _ _ w.valid.2.2.2.2 w.valid.2.1)
    v.second_lookup (hd₂ ▸ w.second_lookup)
  obtain ⟨hr₁, hp₁, hm⟩ := Source.innerInput_injective P.encoding₁ _ _ _ _ _ _
    v.valid.2.2.2.1 v.valid.1 w.valid.2.2.2.1 w.valid.1 hy₁
  obtain ⟨hr₂, hp₂, _⟩ := Source.innerInput_injective P.encoding₂ _ _ _ _ _ _
    v.valid.2.2.2.2 v.valid.2.1 w.valid.2.2.2.2 w.valid.2.1 hy₂
  have hpk := Prod.ext hp₁ hp₂
  subst actual
  have hmsg : m = signed := Prod.ext (v.valid.2.2.1.1.trans w.valid.2.2.1.1.symm) hm
  exact ⟨rfl, hmsg, v.envelope_eq.trans <| (congrArg some <|
    DualCurveSecurity.Strong.canonical_bytes_eq P honest _ _ _ _ v.decoded w.decoded he
      (Prod.ext hr₁ hr₂)).trans w.envelope_eq.symm⟩

theorem signing_cell_replay {P : Parameters A₁ A₂} {actual honest : A₁ × A₂}
    {m signed : Message} {bs reply : Envelope} {lookup : Bytes → Option Challenge}
    (v : Transcript P actual m bs lookup) (w : Transcript P honest signed reply lookup)
    (hc : Source.combineInput v.firstDigest v.secondDigest =
      Source.combineInput w.firstDigest w.secondDigest)
    (he : v.sig.challenge = w.sig.challenge)
    (hinj : ∀ (a b : Bytes) e, a.length ≠ 64 → b.length ≠ 64 →
      lookup a = some e → lookup b = some e → a = b)
    (log : QueryLog SignSpec) (hmem : ⟨signed, reply⟩ ∈ log) :
    actual = honest ∧ SignatureAlg.signingLogContains log m bs = true := by
  obtain ⟨hpk, rfl, rfl⟩ := transcript_eq_at_cell v w hc he
    (fun a b => hinj a b _) (fun a b => hinj a b _)
  exact ⟨hpk, by simpa only [SignatureAlg.signingLogContains, decide_eq_true_eq] using hmem⟩

end DualCurveSecurity.Source.Strong
