module

public import DualCurveSecurity.First.ManagedOracle
public import DualCurveSecurity.First.Extraction
public import DualCurveSecurity.SecondReduction
public import DualCurveSecurity.ResidueFork

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstReduction
open DCS OracleSpec OracleComp FirstManaged

-- These result types contain canonical SPEC-order signatures and no direction tag.
export SecondReduction (Candidate Output primitiveImpl)

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Simulate signing without the secp256k1 secret. Keys and responses retain
SPEC order; only the independent companion inner query is evaluated first. -/
def sign (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message) : Run Envelope := do
  if ¬ inDomain m then return none
  let e ← privateSample ($ᵗ Challenge)
  let s₁ ← privateSample ($ᵗ F₁)
  let r₁ := s₁ • P.first.generator - RealEnvelope.reduce₁ e • y
  if r₁ = 0 then
    modify fun s => { s with badSim := true }
    return none
  let k₂ ← privateSample (Sampling.directNonzero RealEnvelope.n₂ (by decide))
  let p₂ := x₂.val • P.second.generator
  let r₂ := k₂.val • P.second.generator
  let b₁ := innerInput P.encoding₁ r₁ y m
  let before ← get
  let old := (before.first.lookup b₁).isSome
  let h₂ ← answerSecond (innerInput P.encoding₂ r₂ p₂ m)
  let h₁ ← answerFirst b₁
  if old then
    modify fun s => { s with badSim := true }
    return none
  let ok ← program (combineInput P.encoding₁ P.encoding₂ y p₂ h₁ h₂) e m
  if ok then
    return some (Suite.envelope ⟨s₁, k₂.val + RealEnvelope.reduce₂ e * x₂.val, e⟩)
  else return none

def handler (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) :
    QueryImpl SigningBase Run := baseImpl true + sign P x₂ y

def select (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (verified : Bool) (s : State) : Option (Candidate A₁) := do
  if !verified || s.badSim || s.collision || s.late || s.signed.contains m then none
  else do
    let bytes ← bs
    let sig ← (decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes).toOption
    let input ← s.lastCombine
    let (e, origin) ← s.combine.lookup input
    match origin with
    | .adversary ordinal position =>
      if e = sig.challenge then
        some ⟨sig, (P.reconstructed pk sig).1, ordinal, position⟩
      else none
    | _ => none

def main (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (y : A₁) : OracleComp FocusSpec (Output A₁) := do
  let x₂ ← (liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide)) :
    OracleComp FocusSpec (Nonzero F₂))
  let pk := (y, x₂.val • P.second.generator)
  let ((m, bs), s) ← (simulateQ (handler P x₂ y) (adv.main pk x₂.val)).run {}
  let (verified, t) ← (simulateQ (baseImpl false) (P.verify pk m bs)).run s
  pure ⟨select P pk m bs verified t, t⟩

def selector {A : Type} (qb : Nat) (out : Output A) : Option (Fin (qb + 1)) := do
  let c ← out.selected
  if h : c.ordinal < qb + 1 then some ⟨c.ordinal, h⟩ else none

def extract {A : Type} (result : Option (Output A × Output A)) : F₁ :=
  match result with
  | some (a, b) => match a.selected, b.selected with
    | some s, some t => Suite.extractFirst s.signature t.signature
    | _, _ => 0
  | none => 0

/-- Lemma F filters the rich witness before it is erased to two source outputs.
The filtering compares residues of raw focused answers before extraction. -/
def richFork (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) :=
  ResidueFork.residueFork (main P adv y) (fun _ => qb) (.inr (.inr ()))
    (selector qb) RealEnvelope.reduce₁

def fork (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) : OracleComp FocusSpec (Option (Output A₁ × Output A₁)) :=
  Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs <$> richFork P adv qb y

def solver (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .first)
    (qb : Nat) (y : A₁) : ProbComp F₁ :=
  extract <$> simulateQ primitiveImpl (fork P adv qb y)

end DualCurveSecurity.FirstReduction
