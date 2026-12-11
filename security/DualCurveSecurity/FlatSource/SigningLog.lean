module

public import DualCurveSecurity.FlatSource.Correspondence
public import VCVio.CryptoFoundations.SignatureAlg.Wire

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp

/-- Translate ambient calls, and forward precisely the supported-context
signing requests. Out-of-domain empty-context requests remain forwarded. -/
def translate : QueryImpl SigningBase (OracleComp Flat.SigningBase)
  | .inl (.inl n) => HasQuery.query (spec := Flat.SigningBase) (.inl (.inl n))
  | .inl (.inr b) => HasQuery.query (spec := Flat.SigningBase) (.inl (.inr (routeAddress b)))
  | .inr m => if m.1 = [] then HasQuery.query (spec := Flat.SigningBase) (.inr m) else pure none

def filterLog (log : QueryLog SignSpec) : QueryLog SignSpec :=
  log.filter fun entry => decide (entry.1.1 = [])

@[simp] theorem filterLog_nil : filterLog [] = [] := rfl
@[simp] theorem filterLog_cons (m : Message) (bs : Envelope) (log : QueryLog SignSpec) :
    filterLog (⟨m,bs⟩ :: log) = if m.1 = [] then ⟨m,bs⟩ :: filterLog log else filterLog log := by
  by_cases hc : m.1 = [] <;> simp [filterLog,hc]

theorem filterLog_pair (log : QueryLog SignSpec) (m : Message) (bs : Envelope) (hc : m.1 = []) :
    SignatureAlg.signingLogContains (filterLog log) m bs = SignatureAlg.signingLogContains log m bs := by
  simp [SignatureAlg.signingLogContains,filterLog,hc]

theorem filterLog_message (log : QueryLog SignSpec) (m : Message) (hc : m.1 = []) :
    (filterLog log).wasQueried m = log.wasQueried m := by
  simp only [QueryLog.wasQueried_eq_decide_mem_map_fst]
  have he : m ∈ List.map Sigma.fst (filterLog log) ↔ m ∈ List.map Sigma.fst log := by
    constructor
    · intro h
      obtain ⟨entry,he,hm⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨entry,(List.mem_filter.mp he).1,hm⟩
    · intro h
      obtain ⟨entry,he,hm⟩ := List.mem_map.mp h
      apply List.mem_map.mpr
      exact ⟨entry,List.mem_filter.mpr ⟨he,by simp [hm,hc]⟩,hm⟩
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using he)

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Exact reply-log coupling, including all empty-context `none` replies.
Only unsupported-context entries disappear in the target log. -/
theorem signing_log_transfer (P : Parameters A₁ A₂) (pk : A₁ × A₂) (x : Secrets)
    {V : Type} (oa : OracleComp SigningBase V) :
    (Flat.signature P).runWithSigningOracle pk x (simulateQ translate oa) =
      (fun z => (z.1,filterLog z.2)) <$>
        simulateQ routeBase ((signature P).runWithSigningOracle pk x oa) := by
  induction oa using OracleComp.inductionOn with
  | pure v => simp [SignatureAlg.runWithSigningOracle]
  | query_bind q next ih =>
    simp only [SignatureAlg.runWithSigningOracle,signature,Flat.signature,SignatureAlg.signingOracle,QueryImpl.passthrough_add] at ih
    cases q with
    | inl q =>
      rcases q with n | b <;> simp [signature,Flat.signature,routeBase,Flat.queryHash,HasQuery.query,SignatureAlg.runWithSigningOracle,SignatureAlg.signingOracle,translate,
        QueryImpl.passthrough_add,ih]
    | inr m =>
      by_cases hc : m.1 = []
      · simp [SignatureAlg.runWithSigningOracle,SignatureAlg.signingOracle,translate,
          QueryImpl.passthrough_add,signature,Flat.signature,route_sign,hc,ih,filterLog]
      · simp [SignatureAlg.runWithSigningOracle,SignatureAlg.signingOracle,translate,
          QueryImpl.passthrough_add,signature,Flat.signature,route_sign,hc,ih,filterLog]

end DualCurveSecurity.FlatSource
