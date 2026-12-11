module

public import DualCurveSecurity.Flat.Games
public import DualCurveSecurity.Strong.Canonical

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat
open DCS OracleSpec OracleComp ENNReal

/-- Interpret the dedicated flat role by its fixed total function. -/
def evalWorld (h : Hash) : QueryImpl Base ProbComp := unifFwdAnswerImpl h

@[simp] theorem evalWorld_queryHash (h : Hash) (b : Bytes) :
    simulateQ (evalWorld h) (queryHash b) = pure (h b) := by
  simp [evalWorld, queryHash, unifFwdAnswerImpl, HasQuery.query]
  rfl

@[simp] theorem evalWorld_sample (h : Hash) {V : Type} (p : ProbComp V) :
    simulateQ (evalWorld h) (liftM p : OracleComp Base V) = p := by
  simp [evalWorld, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_left]

/-- Every caller reuses the answer at the same flat byte address. -/
theorem queryHash_cached (c : HashSpec.QueryCache) (b : Bytes) (e : Challenge) (hc : c b = some e) :
    (simulateQ HashSpec.romImpl (queryHash b)).run c = pure (e, c) := by
  simp only [queryHash, HasQuery.query, simulateQ_spec_query]
  exact QueryImpl.withCaching_run_some _ hc

/-- Strip one nonidentity point field of known width from equal payloads. -/
private theorem splitPoint {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    {r t : A} {a b : Bytes} (hr : r ≠ 0) (ht : t ≠ 0)
    (h : enc.encode r ++ a = enc.encode t ++ b) : r = t ∧ a = b := by
  obtain ⟨he, hab⟩ := Encoding.split_fixed_prefix _ _ _ _ w (enc.length _ hr) (enc.length _ ht) h
  exact ⟨enc.injective _ _ hr ht he, hab⟩

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- The real-suite instantiation of the single role uses the exact tagged-hash
payload from the frozen variant, including the framed context and message. -/
theorem functionalTranscript_hashOfRaw (P : Parameters A₁ A₂) (hash : Hash)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (ctx msg : Bytes) :
    functionalTranscript P (hashOfRaw hash) r₁ r₂ p₁ p₂ ctx msg =
      taggedHash hash (ascii "DCS/v0/secp256k1+P-521/SHA-256" ++ ascii "/flat")
        (P.encoding₁.encode r₁ ++ P.encoding₂.encode r₂ ++ P.encoding₁.encode p₁ ++
          P.encoding₂.encode p₂ ++ messageBlock ctx msg) := rfl

/-- The tagged SHA input length includes the two 32-byte tag digests. -/
theorem tagged_input_length (P : Parameters A₁ A₂) (r p : A₁ × A₂) (m : Message)
    (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    64 + (flatInput P r.1 r.2 p.1 p.2 m).length = m.1.length + m.2.length + hashOverhead := by
  simp [flatInput, messageBlock, P.encoding₁.length _ hr.1, P.encoding₂.length _ hr.2,
    P.encoding₁.length _ hp.1, P.encoding₂.length _ hp.2, hashOverhead]
  omega

theorem flatInput_injective (P : Parameters A₁ A₂) {r r' p p' : A₁ × A₂} {m m' : Message}
    (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (hr' : r'.1 ≠ 0 ∧ r'.2 ≠ 0)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hp' : p'.1 ≠ 0 ∧ p'.2 ≠ 0)
    (hm : inDomain m) (hm' : inDomain m')
    (h : flatInput P r.1 r.2 p.1 p.2 m = flatInput P r'.1 r'.2 p'.1 p'.2 m') :
    r = r' ∧ p = p' ∧ m = m' := by
  simp only [flatInput, List.append_assoc] at h
  obtain ⟨hr₁, h⟩ := splitPoint P.encoding₁ hr.1 hr'.1 h
  obtain ⟨hr₂, h⟩ := splitPoint P.encoding₂ hr.2 hr'.2 h
  obtain ⟨hp₁, h⟩ := splitPoint P.encoding₁ hp.1 hp'.1 h
  obtain ⟨hp₂, h⟩ := splitPoint P.encoding₂ hp.2 hp'.2 h
  exact ⟨Prod.ext hr₁ hr₂, Prod.ext hp₁ hp₂, Encoding.messageBlock_injective m m' hm.1 hm'.1 h⟩

@[simp] theorem evalWorld_transcript (P : Parameters A₁ A₂) (h : Hash)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (m : Message) :
    simulateQ (evalWorld h) (oracleTranscript P r₁ r₂ p₁ p₂ m) =
      pure (functionalTranscript P h r₁ r₂ p₁ p₂ m.1 m.2) := by
  simp [oracleTranscript, functionalTranscript]

@[simp] theorem evalWorld_signWithNonces (P : Parameters A₁ A₂) (h : Hash)
    (x : Secrets) (k : Nonces) (m : Message) :
    simulateQ (evalWorld h) (signWithNonces P x k m) =
      pure (Suite.envelope ((core P h).sign x.1.val k.1.val x.2.val k.2.val m.1 m.2)) := by
  simp [signWithNonces, Construction.sign, core, Suite.publicKey, Suite.response]

variable [DecidableEq A₁] [DecidableEq A₂]

/-- Lemmas U and E at an identical flat address and raw challenge. The two
keys may initially differ. Both byte strings must decode canonically. -/
theorem canonical_bytes_at_input (P : Parameters A₁ A₂) {pk pk' : A₁ × A₂} {m m' : Message}
    {a b : Bytes} {s t : Signature F₁ F₂}
    (ha : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ a = .ok s)
    (hb : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ b = .ok t)
    (hv : earlyValid P pk m s) (hv' : earlyValid P pk' m' t) (he : s.challenge = t.challenge)
    (hi : flatInput P (P.reconstructed pk s).1 (P.reconstructed pk s).2 pk.1 pk.2 m =
      flatInput P (P.reconstructed pk' t).1 (P.reconstructed pk' t).2 pk'.1 pk'.2 m') :
    pk = pk' ∧ m = m' ∧ a = b := by
  obtain ⟨hr, hpk, hm⟩ := flatInput_injective P (r := P.reconstructed pk s)
    (r' := P.reconstructed pk' t) (p := pk) (p' := pk') hv.2.2.2 hv'.2.2.2
    ⟨hv.1, hv.2.1⟩ ⟨hv'.1, hv'.2.1⟩ hv.2.2.1 hv'.2.2.1 hi
  subst pk'
  exact ⟨rfl, hm, Strong.canonical_bytes_eq P pk a b s t ha hb he hr⟩

theorem core_verify_accept (P : Parameters A₁ A₂) (h : Hash) (pk : A₁ × A₂)
    (m : Message) (bytes : Bytes) :
    decide (verifyBytes P h pk m bytes = .ok ()) =
      match decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
      | .error _ => false
      | .ok sig => if earlyValid P pk m sig then
          decide (functionalTranscript P h (P.reconstructed pk sig).1
            (P.reconstructed pk sig).2 pk.1 pk.2 m.1 m.2 = sig.challenge)
        else false := by
  cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
  | error er => simp [verifyBytes, DCS.verifyBytes, hd]
  | ok sig =>
    by_cases hp₁ : pk.1 = 0 <;> by_cases hp₂ : pk.2 = 0 <;>
      by_cases hm : Flat.inDomain m <;>
      by_cases hr₁ : (P.reconstructed pk sig).1 = 0 <;>
      by_cases hr₂ : (P.reconstructed pk sig).2 = 0 <;>
      by_cases he : functionalTranscript P h (P.reconstructed pk sig).1
        (P.reconstructed pk sig).2 pk.1 pk.2 m.1 m.2 = sig.challenge <;>
      simp_all [verifyBytes, DCS.verifyBytes, Construction.verifyAlgebraic,
        Construction.commitments, core, earlyValid, Suite.reconstructed,
        inDomain, InputLengthsValid]

@[simp] theorem evalWorld_verify (P : Parameters A₁ A₂) (h : Hash)
    (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    simulateQ (evalWorld h) (verify P pk m bs) = (functionalSignature P h).verify pk m bs := by
  cases bs with
  | none => simp [verify, functionalSignature]
  | some bytes =>
    simp only [functionalSignature, core_verify_accept]
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
    | error er => simp [verify, hd]
    | ok sig => by_cases hv : earlyValid P pk m sig <;> simp [verify, hd, hv]

/-- Exact fixed-world equality, including key sampling, the entire signing
reply distribution and verification of arbitrary/rejected byte envelopes. -/
theorem signature_fixedWorld (P : Parameters A₁ A₂) (h : Hash) :
    (signature P).map (simulateQ' (evalWorld h)) = functionalSignature P h := by
  apply SignatureAlg.ext
  · simp [signature, functionalSignature]
  · funext pk x m
    by_cases hm : inDomain m <;> simp [signature, functionalSignature, sign, hm]
  · funext pk m bs
    exact evalWorld_verify P h pk m bs

theorem verify_outside_domain (P : Parameters A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (hm : ¬ inDomain m) (bs : Envelope) : verify P pk m bs = pure false := by
  cases bs with
  | none => rfl
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes <;>
      simp [verify, hd, earlyValid, hm]

theorem functional_complete (P : Parameters A₁ A₂) (h : Hash) (m : Message) (hm : inDomain m) :
    Pr{let result ← (do
      let (pk, sk) ← (functionalSignature P h).keygen
      let sig ← (functionalSignature P h).sign pk sk m
      (functionalSignature P h).verify pk m sig)}[result = true] = 1 := by
  have hv (x : Secrets) (k : Nonces) :
      verifyBytes P h (P.publicKey x) m
        (Suite.envelope ((core P h).sign x.1.val k.1.val x.2.val k.2.val m.1 m.2)) = .ok () := by
    exact (honest_byte_correctness (core P h) RealEnvelope.codec₁ RealEnvelope.codec₂
      x.1.val k.1.val x.2.val k.2.val m.1 m.2 x.1.property k.1.property
      x.2.property k.2.property hm).2
  simp only [functionalSignature, hm, ↓reduceIte, bind_assoc, pure_bind, hv]
  simp [prEvent_norm]

noncomputable def correctnessGame (P : Parameters A₁ A₂) (m : Message) : OracleComp Base Bool := do
  let (pk, sk) ← (signature P).keygen
  let sig ← (signature P).sign pk sk m
  (signature P).verify pk m sig

/-- Honest signing and verification agree in the actual one-table flat ROM. -/
theorem valid_complete (P : Parameters A₁ A₂) (m : Message) (hm : inDomain m) :
    runtime.evalDist (correctnessGame P m) {true} = 1 := by
  change 𝒟[(simulateQ HashSpec.romImpl (correctnessGame P m)).run' ∅] {b | b = true} = 1
  apply (evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff
    (correctnessGame P m) ∅ (fun b => b = true)).mpr
  intro f _hf
  change 𝒟[simulateQ (evalWorld f) (correctnessGame P m)] {b | b = true} = 1
  have he := SignatureAlg.map_correctnessGame (simulateQ' (evalWorld f)) (signature P) m
  rw [signature_fixedWorld] at he
  rw [show simulateQ (evalWorld f) (correctnessGame P m) = _ from he.symm]
  simpa only [prEvent_eq_evalDist_of_discrete] using functional_complete P f m hm

end DualCurveSecurity.Flat
