module

public import DualCurveSecurity.FlatSource.Games

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp ENNReal

/-- All roles interpret the same total function, preserving cross-role reuse. -/
def evalWorld (h : Hash) : QueryImpl Base ProbComp := unifFwdAnswerImpl h

@[simp] theorem evalWorld_queryHash (h : Hash) (b : Bytes) :
    simulateQ (evalWorld h) (queryHash b) = pure (h b) := by
  simp [evalWorld, queryHash, unifFwdAnswerImpl, HasQuery.query]
  rfl

@[simp] theorem evalWorld_sample (h : Hash) {V : Type} (p : ProbComp V) :
    simulateQ (evalWorld h) (liftM p : OracleComp Base V) = p := by
  simp [evalWorld, unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_left]

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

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
  | error er => simp [verifyBytes, hd, Except.mapError]
  | ok sig =>
    by_cases hp₁ : pk.1 = 0 <;> by_cases hp₂ : pk.2 = 0 <;>
      by_cases hc : m.1 = [] <;> by_cases hm : Flat.inDomain m <;>
      by_cases hr₁ : (P.reconstructed pk sig).1 = 0 <;>
      by_cases hr₂ : (P.reconstructed pk sig).2 = 0 <;>
      by_cases he : functionalTranscript P h (P.reconstructed pk sig).1
        (P.reconstructed pk sig).2 pk.1 pk.2 m.1 m.2 = sig.challenge <;>
      simp_all [verifyBytes, DCS.verifyBytes, Construction.verifyAlgebraic,
        Construction.commitments, core, earlyValid, Suite.reconstructed,
        inDomain, hashOverhead, Flat.inDomain, Flat.hashOverhead, InputLengthsValid, Except.mapError]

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

/-- The core-based byte verifier rejects nonempty context after successful
scalar decoding and nonidentity key checks, with the frozen error precedence. -/
theorem context_unsupported (P : Parameters A₁ A₂) (h : Hash) (pk : A₁ × A₂)
    (m : Message) (bs : Bytes) (sig : Signature F₁ F₂)
    (hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bs = .ok sig)
    (hp₁ : pk.1 ≠ 0) (hp₂ : pk.2 ≠ 0) (hc : m.1 ≠ []) :
    verifyBytes P h pk m bs = .error .contextUnsupported := by
  simp [verifyBytes, hd, hp₁, hp₂, hc, Except.mapError]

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
    have hv := (honest_byte_correctness (core P h) RealEnvelope.codec₁ RealEnvelope.codec₂
      x.1.val k.1.val x.2.val k.2.val m.1 m.2 x.1.property k.1.property
      x.2.property k.2.property hm.2).2
    change DCS.verifyBytes (core P h) RealEnvelope.codec₁ RealEnvelope.codec₂
      (P.publicKey x).1 (P.publicKey x).2 m.1 m.2
      (Suite.envelope ((core P h).sign x.1.val k.1.val x.2.val k.2.val m.1 m.2)) = .ok () at hv
    have hp := P.publicKey_nonzero x
    simpa [verifyBytes, Suite.envelope, signature_roundtrip, hp.1, hp.2, hm.1, Except.mapError] using
      congrArg (fun z : DCS.Verdict => z.mapError Reject.core) hv
  simp only [functionalSignature, hm, ↓reduceIte, bind_assoc, pure_bind, hv]
  simp [prEvent_norm]

noncomputable def correctnessGame (P : Parameters A₁ A₂) (m : Message) : OracleComp Base Bool := do
  let (pk, sk) ← (signature P).keygen
  let sig ← (signature P).sign pk sk m
  (signature P).verify pk m sig

/-- Completeness in the actual SINGLE lazy random oracle, not three independent
roles and not merely an honest round trip under a chosen hash. -/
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

end DualCurveSecurity.FlatSource
