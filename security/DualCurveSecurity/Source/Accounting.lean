module

public import DualCurveSecurity.Source.Games
public import Mathlib.Data.List.Dedup

@[expose] public section
namespace DualCurveSecurity.Source
open DCS OracleComp OracleSpec

abbrev hashQuery : SigningBase.Domain → Prop
  | .inl (.inr _) => True
  | _ => False
abbrev signQuery : SigningBase.Domain → Prop
  | .inr _ => True
  | _ => False
instance : DecidablePred hashQuery := fun q => by
  rcases q with (n | b) | m <;> dsimp [hashQuery] <;> infer_instance
instance : DecidablePred signQuery := fun q => by
  rcases q with q | m <;> dsimp [signQuery] <;> infer_instance

/-- Whole-experiment hash calls have byte addresses, not role/address pairs. -/
def hashCalls (log : QueryLog Base) : List Bytes :=
  log.filterMap fun q => match q.1 with
    | .inl _ => none
    | .inr b => some b

def evaluations (log : QueryLog Base) : Nat := (hashCalls log).length

/-- Honest-game first definitions. A simulated source must additionally account
for programming explicitly; it cannot infer programming from this query log. -/
def definitions (log : QueryLog Base) : Nat := (hashCalls log).dedup.length

theorem definitions_le_evaluations (log : QueryLog Base) : definitions log ≤ evaluations log :=
  (List.dedup_sublist _).length_le

def instrument {V : Type} (oa : OracleComp Base V) : OracleComp Base (V × QueryLog Base) :=
  oa.withQueryLog

end DualCurveSecurity.Source
