module

public import Model.Signature

@[expose] public section

namespace DCS
variable {F₁ F₂ A₁ A₂ : Type}
variable [Field F₁] [Field F₂] [AddCommGroup A₁] [AddCommGroup A₂]
variable [Module F₁ A₁] [Module F₂ A₂]

/-- Scalar reduction and transcript are explicit parameters. Concrete serialization/hash
are supplied separately. These are not security assumptions. -/
structure Construction (F₁ F₂ A₁ A₂ : Type)
    [Field F₁] [Field F₂] [AddCommGroup A₁] [AddCommGroup A₂]
    [Module F₁ A₁] [Module F₂ A₂] where
  first : Component F₁ A₁
  second : Component F₂ A₂
  /-- Largest variable tagged-hash input overhead (84 toy, 210 real). -/
  hashOverhead : Nat
  reduce₁ : Challenge → F₁
  reduce₂ : Challenge → F₂
  transcript : A₁ → A₂ → A₁ → A₂ → Bytes → Bytes → Challenge

/-- Declared-length check can be tested at exabyte boundaries without allocations.
The message u64 prefix bound follows from the stricter SHA-256 bound. -/
abbrev InputLengthsValid (overhead ctxLen msgLen : Nat) : Prop :=
  ctxLen < 2^32 ∧ ctxLen + msgLen + overhead < 2^61

namespace Construction

def sign (C : Construction F₁ F₂ A₁ A₂) (x₁ k₁ : F₁) (x₂ k₂ : F₂)
    (ctx msg : Bytes) : Signature F₁ F₂ :=
  let e := C.transcript (k₁ • C.first.generator) (k₂ • C.second.generator)
    (x₁ • C.first.generator) (x₂ • C.second.generator) ctx msg
  ⟨k₁ + C.reduce₁ e * x₁, k₂ + C.reduce₂ e * x₂, e⟩

def commitments (C : Construction F₁ F₂ A₁ A₂) (p₁ : A₁) (p₂ : A₂)
    (sig : Signature F₁ F₂) : A₁ × A₂ :=
  (sig.s₁ • C.first.generator - C.reduce₁ sig.challenge • p₁,
   sig.s₂ • C.second.generator - C.reduce₂ sig.challenge • p₂)

/-- Steps 5–6 of SPEC v0.1 §7. Keys (step 3) and input-length validity
(step 4) are checked by the wrapper. -/
def verifyAlgebraic [DecidableEq A₁] [DecidableEq A₂]
    (C : Construction F₁ F₂ A₁ A₂) (p₁ : A₁) (p₂ : A₂)
    (ctx msg : Bytes) (sig : Signature F₁ F₂) : Verdict :=
  let r := C.commitments p₁ p₂ sig
  if r.1 = 0 then .error (.nonceIdentity 1)
  else if r.2 = 0 then .error (.nonceIdentity 2)
  else if C.transcript r.1 r.2 p₁ p₂ ctx msg = sig.challenge then .ok ()
  else .error .challengeMismatch

/-- Nonzero explicit secrets/nonces and representable lengths are signing preconditions.
`sign` is the total algebraic core; this wrapper enforces the public API preconditions. -/
def signChecked [DecidableEq F₁] [DecidableEq F₂]
    (C : Construction F₁ F₂ A₁ A₂) (x₁ k₁ : F₁) (x₂ k₂ : F₂)
    (ctx msg : Bytes) : Option (Signature F₁ F₂) :=
  if x₁ = 0 ∨ k₁ = 0 ∨ x₂ = 0 ∨ k₂ = 0 ∨
      ¬ InputLengthsValid C.hashOverhead ctx.length msg.length then none
  else some (C.sign x₁ k₁ x₂ k₂ ctx msg)
end Construction
end DCS
