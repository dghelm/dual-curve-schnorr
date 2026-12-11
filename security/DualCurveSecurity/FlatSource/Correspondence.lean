module

public import DualCurveSecurity.FlatSource.Adapter
public import DualCurveSecurity.FlatSource.Routing

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp

@[simp] theorem route_queryHash (b : Bytes) :
    simulateQ routeBase (queryHash b) = Flat.queryHash (routeAddress b) := by
  simp [routeBase,queryHash,HasQuery.query]

@[simp] theorem route_sample {V : Type} (p : ProbComp V) :
    simulateQ routeBase (liftM p : OracleComp Base V) = liftM p := by
  induction p using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q next ih =>
    simp only [liftM_bind,simulateQ_bind]
    change (HasQuery.query (spec := Base) (.inl q) >>= fun v => simulateQ routeBase (liftM (next v))) = _
    exact bind_congr ih

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

theorem route_input (P : Parameters A₁ A₂) (r p : A₁ × A₂) (m : Message)
    (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hc : m.1 = []) :
    routeAddress (flatInput P r.1 r.2 p.1 p.2 m) = Flat.flatInput P r.1 r.2 p.1 p.2 m := by
  let headBytes := P.encoding₁.encode r.1 ++ P.encoding₂.encode r.2 ++
    P.encoding₁.encode p.1 ++ P.encoding₂.encode p.2
  have hlen : headBytes.length = 200 := by
    simp [headBytes,P.encoding₁.length _ hr.1,P.encoding₂.length _ hr.2,
      P.encoding₁.length _ hp.1,P.encoding₂.length _ hp.2]
  exact (route_fields headBytes m.2 hlen).trans (by simp [Flat.flatInput,headBytes,hc])

/-- Untagged, unframed concrete transcript, exactly the frozen post-5 bytes. -/
theorem functionalTranscript_hashOfRaw (P : Parameters A₁ A₂) (hash : Hash)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (ctx msg : Bytes) :
    functionalTranscript P (hashOfRaw hash) r₁ r₂ p₁ p₂ ctx msg =
      hash (P.encoding₁.encode r₁ ++ P.encoding₂.encode r₂ ++
        P.encoding₁.encode p₁ ++ P.encoding₂.encode p₂ ++ msg) := rfl

/-- Fixed-width fields parse without any tag or length prefix. Context equality
comes from the actual supported-domain guard, not from hidden transcript bytes. -/
theorem flatInput_injective (P : Parameters A₁ A₂) {r r' p p' : A₁ × A₂} {m m' : Message}
    (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (hr' : r'.1 ≠ 0 ∧ r'.2 ≠ 0)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hp' : p'.1 ≠ 0 ∧ p'.2 ≠ 0)
    (hm : inDomain m) (hm' : inDomain m')
    (h : flatInput P r.1 r.2 p.1 p.2 m = flatInput P r'.1 r'.2 p'.1 p'.2 m') :
    r = r' ∧ p = p' ∧ m = m' := by
  have he := congrArg routeAddress h
  rw [route_input P r p m hr hp hm.1,route_input P r' p' m' hr' hp' hm'.1] at he
  exact Flat.flatInput_injective P (r := r) (r' := r') (p := p) (p' := p') hr hr' hp hp' hm.2 hm'.2 he

theorem route_signWithNonces (P : Parameters A₁ A₂) (x : Secrets) (k : Nonces)
    (m : Message) (hc : m.1 = []) :
    simulateQ routeBase (signWithNonces P x k m) = Flat.signWithNonces P x k m := by
  simp only [signWithNonces,oracleTranscript,simulateQ_bind,route_queryHash,simulateQ_pure]
  rw [route_input P (P.publicKey k) (P.publicKey x) m (P.publicKey_nonzero k) (P.publicKey_nonzero x) hc]
  rfl

theorem route_sign (P : Parameters A₁ A₂) (x : Secrets) (m : Message) :
    simulateQ routeBase (sign P x m) = if m.1 = [] then Flat.sign P x m else pure none := by
  by_cases hc : m.1 = []
  · simp only [hc,↓reduceIte]
    by_cases hm : Flat.inDomain m
    · simp [sign,inDomain,hc,hm,Flat.sign,route_signWithNonces P x _ m hc]
    · simp [sign,inDomain,hc,hm,Flat.sign]
  · simp [sign,inDomain,hc]

/-- Unsupported contexts become rejecting envelopes at the target boundary. -/
def cleanEnvelope (m : Message) (bs : Envelope) : Envelope := if m.1 = [] then bs else none

variable [DecidableEq A₁] [DecidableEq A₂]

theorem route_verify (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope) :
    simulateQ routeBase (verify P pk m bs) = Flat.verify P pk m (cleanEnvelope m bs) := by
  by_cases hc : m.1 = []
  · simp only [cleanEnvelope,hc,↓reduceIte]
    cases bs with
    | none => rfl
    | some bytes =>
      cases hd : decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes with
      | error er => simp [verify,Flat.verify,hd]
      | ok sig =>
        by_cases hv : Flat.earlyValid P pk m sig
        · have hsv : earlyValid P pk m sig := ⟨hv.1,hv.2.1,⟨hc,hv.2.2.1⟩,hv.2.2.2⟩
          simp only [verify,Flat.verify,hd,hv,hsv,↓reduceIte,oracleTranscript,
            simulateQ_bind,route_queryHash,simulateQ_pure]
          rw [route_input P (P.reconstructed pk sig) pk m hv.2.2.2 ⟨hv.1,hv.2.1⟩ hc]
          rfl
        · have hsv : ¬ earlyValid P pk m sig := by
            intro h; exact hv ⟨h.1,h.2.1,h.2.2.1.2,h.2.2.2⟩
          simp [verify,Flat.verify,hd,hv,hsv]
  · rw [verify_outside_domain P pk m (by simp [inDomain,hc]) bs]
    simp [cleanEnvelope,hc,Flat.verify]

end DualCurveSecurity.FlatSource
