module

public import DualCurveSecurity.Source.Reduction.Oracle
public import DualCurveSecurity.DirectSampling

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- The old-target check sees the ONE global cache. The two valid inner inputs
of this call have different lengths, so evaluating the companion cannot define
that target afterward. Both actual inner replies are retained in the signing record. -/
def signTail (P : Parameters A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) : Run Envelope := do
  let k₁ ← privateSample (Sampling.directNonzero RealEnvelope.n₁ (by decide))
  let b₁ := Source.innerInput P.encoding₁ (k₁.val • P.first.generator)
    (x₁.val • P.first.generator) m.2
  let b₂ := Source.innerInput P.encoding₂ r₂ y m.2
  let before ← get
  if (before.cache.lookup b₂).isSome then fail m
  else
    let h₁ ← answerHash .second true b₁
    let h₂ ← answerHash .second true b₂
    program .second ⟨m, ⟨k₁.val + RealEnvelope.reduce₁ e * x₁.val, s₂, e⟩, h₁, h₂⟩

/-- Actual finite simulator: raw challenge and full surviving response are
private draws; identity and freshness/programming aborts set badSim. Every call
returns and logs exactly its actual reply. No surviving secret is an input. -/
def sign (P : Parameters A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) : Run Envelope := do
  if ¬ Source.inDomain m then returnReply m none
  else if y = 0 then fail m
  else
    let e ← privateSample ($ᵗ Challenge)
    let response ← privateSample ($ᵗ F₂)
    let r := response • P.second.generator - RealEnvelope.reduce₂ e • y
    if r = 0 then fail m else signTail P x₁ y m e r response

def handler (P : Parameters A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) : QueryImpl Source.SigningBase Run :=
  baseImpl .second true + sign P x₁ y

end DualCurveSecurity.Source.Reduction.Second
