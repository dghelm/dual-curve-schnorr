module

public import DualCurveSecurity.CoreLift

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Suite
open DCS OracleSpec OracleComp ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def correctnessGame (P : Suite A₁ A₂) (m : Message) : OracleComp Base Bool := do
  let (pk, sk) ← P.signature.keygen
  let sig ← P.signature.sign pk sk m
  P.signature.verify pk m sig

theorem correctness_fixedWorld (P : Suite A₁ A₂) (H : HashWorld) (m : Message) :
    simulateQ (evalWorld H) (P.correctnessGame m) = (do
      let (pk, sk) ← (P.functionalSignature H).keygen
      let sig ← (P.functionalSignature H).sign pk sk m
      (P.functionalSignature H).verify pk m sig) := by
  have h := SignatureAlg.map_correctnessGame (simulateQ' (evalWorld H)) P.signature m
  rw [P.signature_fixedWorld H] at h
  exact h.symm

/-- Perfect completeness on SPEC's admitted input-length domain, under the
actual three lazily sampled oracles. No assumption that SHA is a random oracle
is asserted by this theorem: this is the explicitly defined H-ROM runtime. -/
theorem valid_complete (P : Suite A₁ A₂) (m : Message) (hm : inDomain m) :
    runtime.evalDist (P.correctnessGame m) {true} = 1 := by
  change 𝒟[(simulateQ HashSpec.romImpl (P.correctnessGame m)).run' ∅] {b | b = true} = 1
  apply (evalDist_apply_setOf_simulateQ_romImpl_run'_eq_one_iff
    (P.correctnessGame m) ∅ (fun b => b = true)).mpr
  intro f _hf
  let H := HashWorld.ofQueryImpl f
  have hi : unifFwdAnswerImpl f = evalWorld H := by
    simp [H, evalWorld, HashWorld.queryImpl_ofQueryImpl]
  rw [hi, P.correctness_fixedWorld H m]
  simpa only [prEvent_eq_evalDist_of_discrete] using P.functional_complete H m hm

abbrev ValidMessage := {m : Message // inDomain m}

noncomputable def validSignature (P : Suite A₁ A₂) :
    SignatureAlg (OracleComp Base) ValidMessage (A₁ × A₂) Secrets Envelope where
  keygen := P.signature.keygen
  sign pk sk m := P.signature.sign pk sk m.val
  verify pk m sig := P.signature.verify pk m.val sig

theorem perfectlyComplete (P : Suite A₁ A₂) :
    P.validSignature.PerfectlyComplete runtime := by
  intro m
  exact P.valid_complete m.val m.property

theorem verify_outside_domain (P : Suite A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (hm : ¬ inDomain m) (bs : Envelope) :
    P.verify pk m bs = pure false := by
  cases bs with
  | none => rfl
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes <;>
      simp [verify, hd, earlyValid, hm]

theorem verify_identity_key (P : Suite A₁ A₂) (pk : A₁ × A₂)
    (m : Message) (hpk : pk.1 = 0 ∨ pk.2 = 0) (bs : Envelope) :
    P.verify pk m bs = pure false := by
  cases bs with
  | none => rfl
  | some bytes =>
    cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes <;>
      rcases hpk with hpk | hpk <;> simp [verify, hd, earlyValid, hpk]

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
/-- Removing failed/out-of-domain requests from the freshness log cannot affect
any valid forgery. This addresses VCVio's all-requests logging convention. -/
theorem valid_freshness (log : QueryLog SignSpec) (m : Message) (hm : inDomain m) :
    QueryLog.wasQueried (log.filter (fun q => decide (inDomain q.1)) : QueryLog SignSpec) m =
      log.wasQueried m := by
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst, QueryLog.wasQueried_eq_decide_mem_map_fst]
  congr 1
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  apply propext
  constructor
  · rintro ⟨q, ⟨hq, _⟩, hqm⟩
    exact ⟨q, hq, hqm⟩
  · rintro ⟨q, hq, hqm⟩
    exact ⟨q, ⟨hq, hqm.symm ▸ hm⟩, hqm⟩

end DualCurveSecurity.Suite
