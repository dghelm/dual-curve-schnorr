module

public import DualCurveSecurity.Flat.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
open Source.Reduction (returnReply_run fail_run)
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Flat evidence is stored as an invariant, never in the nested registry. -/
structure Recorded (P : Parameters A₁ A₂) (pk : A₁ × A₂) (s : State) (input : Bytes) (e : Challenge) where
  message : Message
  signature : Signature F₁ F₂
  reply : ⟨message,some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ signature)⟩ ∈ s.replyLog
  valid : Flat.earlyValid P pk message signature
  challenge : signature.challenge = e
  input_eq : input = Flat.flatInput P (P.reconstructed pk signature).1 (P.reconstructed pk signature).2 pk.1 pk.2 message

def ReturnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (s : State) : Prop :=
  ∀ input e, s.cache.lookup input = some (e,.signing) → Nonempty (Recorded P pk s input e)

theorem returnedGood_empty (P : Parameters A₁ A₂) (pk : A₁ × A₂) : ReturnedGood P pk {} := by
  intro b e h; cases h

def Recorded.weaken {P : Parameters A₁ A₂} {pk : A₁ × A₂} {s t : State} {input : Bytes} {e : Challenge}
    (w : Recorded P pk s input e) (hl : ∀ x ∈ s.replyLog, x ∈ t.replyLog) : Recorded P pk t input e :=
  { w with reply := hl _ w.reply }

theorem ReturnedGood.frame {P : Parameters A₁ A₂} {pk : A₁ × A₂} {s t : State}
    (h : ReturnedGood P pk s)
    (hback : ∀ b e, t.cache.lookup b = some (e,.signing) → s.cache.lookup b = some (e,.signing))
    (hl : ∀ x ∈ s.replyLog, x ∈ t.replyLog) : ReturnedGood P pk t := by
  intro b e he
  obtain ⟨w⟩ := h b e (hback b e he)
  exact ⟨w.weaken hl⟩

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
theorem HashStep.signing_back {adv b s z} (h : HashStep adv b s z) (input : Bytes) (e : Challenge)
    (he : z.2.cache.lookup input = some (e,.signing)) : s.cache.lookup input = some (e,.signing) := by
  by_cases hi : input = b
  · subst input
    cases h with
    | hit => exact he
    | miss => cases adv <;> simp [fresh,Managed.Table.lookup_insert] at he
  · exact (h.other input hi).symm.trans he

theorem hash_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (adv : Bool) (b : Bytes) :
    StateT.PreservesInv (answerHash adv b) (ReturnedGood P pk) := by
  intro s hs z hz
  have h := answerHash_step adv b s z hz
  exact hs.frame h.signing_back (by rw [h.replyLog]; exact fun _ h => h)

theorem base_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (adv : Bool) :
    QueryImpl.PreservesInv (baseImpl adv) (ReturnedGood P pk) := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · exact hash_returnedGood P pk adv b

theorem returnReply_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    StateT.PreservesInv (returnReply m bs) (ReturnedGood P pk) := by
  intro s hs z hz
  rw [returnReply_run,mem_support_pure_iff] at hz
  subst z
  exact hs.frame (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)

theorem fail_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) :
    StateT.PreservesInv (fail m) (ReturnedGood P pk) := by
  intro s hs z hz
  rw [fail_run,mem_support_pure_iff] at hz
  subst z
  exact hs.frame (fun _ _ h => h) (fun _ h => List.mem_append_left _ h)

theorem program_returnedGood (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (sig : Signature F₁ F₂) (b : Bytes) (hv : Flat.earlyValid P pk m sig)
    (hi : b = Flat.flatInput P (P.reconstructed pk sig).1 (P.reconstructed pk sig).2 pk.1 pk.2 m) :
    StateT.PreservesInv (program b sig.challenge m (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ sig)))
      (ReturnedGood P pk) := by
  intro s hs z hz
  cases hc : s.cache.lookup b with
  | some cell =>
    rw [program_hit _ _ _ _ _ (by simp [hc])] at hz
    exact fail_returnedGood P pk m s hs z hz
  | none =>
    rw [program_miss _ _ _ _ _ hc,support_map] at hz
    obtain ⟨_,_,rfl⟩ := hz
    intro input e he
    change (s.cache.insert b (sig.challenge,.signing)).lookup input = some (e,.signing) at he
    by_cases hb : input = b
    · subst input
      rw [Managed.Table.lookup_insert,Option.some.injEq,Prod.mk.injEq] at he
      refine ⟨⟨m,sig,?_,hv,he.1,hi⟩⟩
      exact List.mem_append_right _ (by simp)
    · obtain ⟨w⟩ := hs input e ((Managed.Table.lookup_insert_ne _ _ _ _ hb).symm.trans he)
      exact ⟨w.weaken (fun _ h => List.mem_append_left _ h)⟩

/-- Predicate-independent deterministic replay: same flat input and raw e
recover the honest keys and the exact returned message/byte-envelope pair. -/
theorem signing_cell_replay (P : Parameters A₁ A₂) (actual honest : A₁ × A₂)
    (m : Message) (bs : Envelope) (s : State) (v : Verified P actual m bs s)
    (hg : ReturnedGood P honest s)
    (hc : s.cache.lookup (Flat.flatInput P (P.reconstructed actual v.sig).1
      (P.reconstructed actual v.sig).2 actual.1 actual.2 m) = some (v.sig.challenge,.signing)) :
    actual = honest ∧ SignatureAlg.signingLogContains s.replyLog m bs = true := by
  obtain ⟨w⟩ := hg _ _ hc
  obtain ⟨hpk,hm,hbytes⟩ := Flat.canonical_bytes_at_input P v.decoded
    (signature_roundtrip RealEnvelope.codec₁ RealEnvelope.codec₂ w.signature)
    v.valid w.valid w.challenge.symm w.input_eq
  refine ⟨hpk,?_⟩
  rw [SignatureAlg.signingLogContains,decide_eq_true_eq]
  rw [v.envelope_eq,hbytes]
  exact Eq.mpr (congrArg (fun msg : Message =>
    ⟨msg,some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ w.signature)⟩ ∈ s.replyLog) hm) w.reply

end DualCurveSecurity.Flat.Reduction
