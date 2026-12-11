module

public import DualCurveSecurity.Source.Reduction.State
public import DualCurveSecurity.SecondExtraction
public import DualCurveSecurity.First.Extraction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

structure Candidate (A : Type) where
  signature : Signature F₁ F₂
  commitment : A
  ordinal : Nat
  position : Nat

structure Output (A : Type) where
  selected : Option (Candidate A)
  state : State

def selector {A : Type} (qb : Nat) (out : Output A) : Option (Fin (qb + 1)) := do
  let c ← out.selected
  if h : c.ordinal ≤ qb then some ⟨c.ordinal, by omega⟩ else none

/-- Selection identifies the candidate and its actual focus ordinal. -/
theorem selector_some {A : Type} (qb : Nat) (out : Output A) (n : Fin (qb + 1))
    (h : selector qb out = some n) :
    ∃ c, out.selected = some c ∧ c.ordinal = n.val := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact ⟨c, hc, congrArg Fin.val (Option.some.inj h)⟩
  · cases h

def extractSecond [Fact (Nat.Prime RealEnvelope.n₂)] {A : Type} (out : Option (Output A × Output A)) : F₂ :=
  match out with
  | some (l, r) => match l.selected, r.selected with
    | some a, some b => Suite.extractSecond a.signature b.signature
    | _, _ => 0
  | none => 0

def extractFirst [Fact (Nat.Prime RealEnvelope.n₁)] {A : Type} (out : Option (Output A × Output A)) : F₁ :=
  match out with
  | some (l, r) => match l.selected, r.selected with
    | some a, some b => Suite.extractFirst a.signature b.signature
    | _, _ => 0
  | none => 0

end DualCurveSecurity.Source.Reduction
