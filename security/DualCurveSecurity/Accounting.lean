module

public import DualCurveSecurity.Games
public import Mathlib.Data.List.Dedup

@[expose] public section
namespace DualCurveSecurity.Accounting
open DCS OracleComp OracleSpec

inductive Role where | first | second | combine deriving DecidableEq

def role : HashSpec.Domain → Role
  | .inl _ => .first
  | .inr (.inl _) => .second
  | .inr (.inr _) => .combine

/-- All protocol hash calls, including Sign and final Verify, are present when
this projection is applied to the log of the complete experiment. -/
def hashCalls (log : QueryLog Base) : List HashSpec.Domain :=
  log.filterMap fun q => match q.1 with
    | .inl _ => none
    | .inr t => some t

def evaluations (r : Role) (log : QueryLog Base) : Nat :=
  ((hashCalls log).filter (fun q => decide (role q = r))).length

/-- Honest games define a cell on its first evaluation. Programming in a
reduction will need an additional explicit definition log; it is not silently
counted as an adversary evaluation here. -/
def definitions (r : Role) (log : QueryLog Base) : Nat :=
  (((hashCalls log).filter (fun q => decide (role q = r))).dedup).length

theorem definitions_le_evaluations (r : Role) (log : QueryLog Base) :
    definitions r log ≤ evaluations r log := by
  exact (List.dedup_sublist _).length_le

def signingQueries (log : QueryLog SignSpec) : Nat := log.length

/-- Instrument the whole experiment rather than just the adversary so that
signing and verification evaluations are included. -/
def instrument {α : Type} (experiment : OracleComp Base α) :
    OracleComp Base (α × QueryLog Base) := experiment.withQueryLog

/-- Selector slots are a separate parameter from defined cells and evaluations.
VCVio indexes selectors by `Fin (qb + 1)`. -/
def selectorSlots (qb : Nat) : Nat := qb + 1

end DualCurveSecurity.Accounting
