module

public import DualCurveSecurity.Flat.Reduction.Provenance
public import DualCurveSecurity.DirectSampling

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- One program, no signing-internal H_f query. -/
def signTail (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r : A₂) (response : F₂) : Run Envelope := do
  let k ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  program (Flat.flatInput P (k.val • P.first.generator) r (x.val • P.first.generator) y m) e m
    (some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ (⟨k.val + RealEnvelope.reduce₁ e * x.val,response,e⟩ : Signature F₁ F₂)))

/-- Actual efficient simulator; nonzero nonce reparameterization is proof-only. -/
def sign (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (m : Message) : Run Envelope := do
  if ¬ Flat.inDomain m then returnReply m none
  else if y = 0 then fail m
  else
    let e ← privateSample ($ᵗ Challenge)
    let response ← privateSample ($ᵗ F₂)
    let r := response • P.second.generator - RealEnvelope.reduce₂ e • y
    if r = 0 then fail m else signTail P x y m e r response

def handler (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) : QueryImpl Flat.SigningBase Run :=
  baseImpl true + sign P x y

end DualCurveSecurity.Flat.Reduction.Second
