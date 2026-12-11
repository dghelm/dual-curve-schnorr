module

public import DualCurveSecurity.Source.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

theorem CacheExtends.lookup {s t : State} (h : CacheExtends s t) (b : Bytes) (e : Challenge)
    (hb : s.lookup b = some e) : t.lookup b = some e := by
  obtain ⟨cell, hc, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [State.lookup, h b cell hc, Option.map_some, he]

theorem privateSample_preservesInv (Inv : State → Prop) {V : Type} (p : ProbComp V) :
    StateT.PreservesInv (privateSample p) Inv := StateT.preservesInv_monadLift _ _

/-- Only non-64 fresh queries can create an inner-origin cell. -/
def NoInner64 (s : State) : Prop :=
  ∀ b e, b.length = 64 → s.cache.lookup b ≠ some (e, .inner)

theorem HashStep.noInner64 {side adv b s z} (h : HashStep side adv b s z)
    (hs : NoInner64 s) : NoInner64 z.2 := by
  intro x e hx hcell
  by_cases he : x = b
  · subst x
    cases h with
    | innerHit e o hb hc => exact hb hx
    | innerMiss e hb hc => exact hb hx
    | combineHit e o hb hc => exact hs b _ hx hcell
    | combineMiss f hb hc => cases adv <;> simp [fresh64, Managed.Table.lookup_insert] at hcell
  · exact hs x e hx ((h.other x he).symm.trans hcell)

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- A signing cell carries the actual returned bytes, both actual inner replies,
and membership in the concrete source's reply log. -/
structure Recorded (P : Parameters A₁ A₂) (pk : A₁ × A₂) (s : State)
    (input : Bytes) (e : Challenge) where
  message : Message
  signature : Signature F₁ F₂
  firstDigest : Challenge
  secondDigest : Challenge
  reply : ⟨message, some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ signature)⟩ ∈ s.replyLog
  valid : Source.earlyValid P pk message signature
  challenge : signature.challenge = e
  input_eq : input = Source.combineInput firstDigest secondDigest
  first_lookup : s.lookup
    (Source.innerInput P.encoding₁ (P.reconstructed pk signature).1 pk.1 message.2) = some firstDigest
  second_lookup : s.lookup
    (Source.innerInput P.encoding₂ (P.reconstructed pk signature).2 pk.2 message.2) = some secondDigest

def ReturnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (s : State) : Prop :=
  ∀ input e, s.cache.lookup input = some (e, .signing) → Nonempty (Recorded P pk s input e)

theorem returnedGood_empty (P : Parameters A₁ A₂) (pk : A₁ × A₂) : ReturnedGood P pk {} := by
  intro input e hc
  cases hc

def Recorded.weaken {P : Parameters A₁ A₂} {pk : A₁ × A₂} {s t : State}
    {input : Bytes} {e : Challenge} (w : Recorded P pk s input e) (hc : CacheExtends s t)
    (hl : ∀ x ∈ s.replyLog, x ∈ t.replyLog) : Recorded P pk t input e where
  message := w.message
  signature := w.signature
  firstDigest := w.firstDigest
  secondDigest := w.secondDigest
  reply := hl _ w.reply
  valid := w.valid
  challenge := w.challenge
  input_eq := w.input_eq
  first_lookup := hc.lookup _ _ w.first_lookup
  second_lookup := hc.lookup _ _ w.second_lookup

theorem ReturnedGood.frame {P : Parameters A₁ A₂} {pk : A₁ × A₂} {s t : State}
    (h : ReturnedGood P pk s) (hc : CacheExtends s t)
    (hback : ∀ input e, t.cache.lookup input = some (e, .signing) → s.cache.lookup input = some (e, .signing))
    (hl : ∀ x ∈ s.replyLog, x ∈ t.replyLog) : ReturnedGood P pk t := by
  intro input e he
  obtain ⟨w⟩ := h input e (hback input e he)
  exact ⟨w.weaken hc hl⟩

def Recorded.transcript {P : Parameters A₁ A₂} {pk : A₁ × A₂} {s : State}
    {input : Bytes} {e : Challenge} (w : Recorded P pk s input e) :
    Source.Strong.Transcript P pk w.message
      (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ w.signature)) s.lookup :=
  ⟨_, rfl, w.signature, signature_roundtrip _ _ _, w.valid, w.firstDigest, w.secondDigest,
    w.first_lookup, w.second_lookup⟩

theorem hash_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (side : Survivor) (adv : Bool) (b : Bytes)
    (s : State) (hs : ReturnedGood P pk s) (z : Challenge × State)
    (hz : z ∈ support ((answerHash side adv b).run s)) : ReturnedGood P pk z.2 := by
  have h := answerHash_step side adv b s z hz
  exact hs.frame h.extends h.signing_back (by rw [h.replyLog]; exact fun _ h => h)

theorem base_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (side : Survivor) (adv : Bool) :
    QueryImpl.PreservesInv (baseImpl side adv) (ReturnedGood P pk) := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · exact hash_returnedGood P pk side adv b

theorem returnReply_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    StateT.PreservesInv (returnReply m bs) (ReturnedGood P pk) := by
  intro s hs z hz
  rw [returnReply_run, mem_support_pure_iff] at hz
  subst z
  exact hs.frame (DualCurveSecurity.Strong.Extends.refl _) (fun _ _ h => h)
    (fun _ h => List.mem_append_left _ h)

theorem fail_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) :
    StateT.PreservesInv (fail m) (ReturnedGood P pk) := by
  intro s hs z hz
  rw [fail_run, mem_support_pure_iff] at hz
  subst z
  exact hs.frame (DualCurveSecurity.Strong.Extends.refl _) (fun _ _ h => h)
    (fun _ h => List.mem_append_left _ h)

theorem program_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (side : Survivor)
    (w : StoredReply) (s : State) (hs : ReturnedGood P pk s)
    (hv : Source.earlyValid P pk w.message w.signature)
    (hf : s.lookup (Source.innerInput P.encoding₁ (P.reconstructed pk w.signature).1 pk.1 w.message.2) = some w.firstDigest)
    (ht : s.lookup (Source.innerInput P.encoding₂ (P.reconstructed pk w.signature).2 pk.2 w.message.2) = some w.secondDigest)
    (z : Envelope × State) (hz : z ∈ support ((program side w).run s)) : ReturnedGood P pk z.2 := by
  cases hc : s.cache.lookup w.input with
  | some cell =>
    rw [program_hit side s w (by simp [hc])] at hz
    exact fail_returnedGood P pk w.message s hs z hz
  | none =>
    rw [program_miss side s w hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    have hext : CacheExtends s (programState side s w) := DualCurveSecurity.Strong.extends_insert _ _ _ hc
    intro input e hcell
    by_cases hi : input = w.input
    · subst input
      have hh : w.signature.challenge = e := congrArg Prod.fst (Option.some.inj
        ((Managed.Table.lookup_insert _ _ _).symm.trans hcell))
      exact ⟨⟨w.message, w.signature, w.firstDigest, w.secondDigest,
        List.mem_append_right _ (by simp [StoredReply.envelope]), hv, hh, rfl,
        hext.lookup _ _ hf, hext.lookup _ _ ht⟩⟩
    · rw [show (programState side s w).cache = s.cache.insert w.input (w.signature.challenge, .signing) from rfl,
        Managed.Table.lookup_insert_ne _ _ _ _ hi] at hcell
      obtain ⟨old⟩ := hs input e hcell
      exact ⟨old.weaken hext (fun _ h => List.mem_append_left _ h)⟩

/-- The same global collision charge excludes both the changed-key branch and
fresh returned-byte branches at a programmed cell. -/
theorem signing_cell_replay (side : Survivor) (P : Parameters A₁ A₂) (honest actual : A₁ × A₂)
    (m : Message) (bs : Envelope) (s t : State)
    (v : VerificationWitness side P actual m bs s t) (hg : ReturnedGood P honest t)
    (hi : (innerTable t.cache).AnswerInjective)
    (hc : t.cache.lookup (Source.combineInput v.firstDigest v.secondDigest) =
      some (v.sig.challenge, .signing)) :
    actual = honest ∧ SignatureAlg.signingLogContains t.replyLog m bs = true := by
  obtain ⟨w⟩ := hg _ _ hc
  apply Source.Strong.signing_cell_replay v.toTranscript w.transcript w.input_eq w.challenge.symm
  · intro a b e ha hb hea heb
    apply hi a b e
    · simpa only [innerTable_lookup, ha, ↓reduceIte, State.lookup] using hea
    · simpa only [innerTable_lookup, hb, ↓reduceIte, State.lookup] using heb
  · exact w.reply

end DualCurveSecurity.Source.Reduction
