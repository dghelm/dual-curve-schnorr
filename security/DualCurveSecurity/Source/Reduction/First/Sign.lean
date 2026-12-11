module

public import DualCurveSecurity.Source.Reduction.Oracle
public import DualCurveSecurity.DirectSampling

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.First
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Companion-first evaluation protects the fresh surviving digest. Both inner
roles still consult the one shared cache; stored bytes remain in physical order. -/
def signTail (P : Parameters A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) : Run Envelope := do
  let k₂ ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let b₂ := Source.innerInput P.encoding₂ (k₂.val • P.second.generator)
    (x₂.val • P.second.generator) m.2
  let b₁ := Source.innerInput P.encoding₁ r₁ y m.2
  let before ← get
  if (before.cache.lookup b₁).isSome then fail m
  else
    let h₂ ← answerHash .first true b₂
    let h₁ ← answerHash .first true b₁
    program .first ⟨m, ⟨s₁, k₂.val + RealEnvelope.reduce₂ e * x₂.val, e⟩, h₁, h₂⟩

def sign (P : Parameters A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) : Run Envelope := do
  if ¬ Source.inDomain m then returnReply m none
  else if y = 0 then fail m
  else
    let e ← privateSample ($ᵗ Challenge)
    let response ← privateSample ($ᵗ F₁)
    let r := response • P.first.generator - RealEnvelope.reduce₁ e • y
    if r = 0 then fail m else signTail P x₂ y m e r response

def handler (P : Parameters A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) : QueryImpl Source.SigningBase Run :=
  baseImpl .first true + sign P x₂ y

end DualCurveSecurity.Source.Reduction.First
