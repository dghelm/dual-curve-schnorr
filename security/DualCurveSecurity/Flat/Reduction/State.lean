module

public import DualCurveSecurity.Flat.Adapter
public import DualCurveSecurity.Source.Reduction.FocusCounting
public import DualCurveSecurity.Source.Reduction.Output
public import DualCurveSecurity.Source.Reduction.LogSign
public import DualCurveSecurity.Source.Reduction.Monotone

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp

/- Reuse one byte table and administrative replay provenance. The inherited
nested program registry and collision/late fields are unused by flat selection
and security bounds. No nested input projection fixes a flat commitment. -/
export Source.Reduction (State Cell Origin Spy FocusSpec Run Candidate Output selector
  selector_some extractFirst extractSecond primitiveImpl privateSample spyQuery
  observe recordCombine returnReply fail focusIndex focused focusEntry spyEntry
  countFocus isFocus Entry projectLog LocatedFocus FocusGood FocusPreserves
  Passive Traced logCache LogState logBase definitions)

def record (s : State) (b : Bytes) : State := recordCombine .second s b

def fresh (adv : Bool) (s : State) (b : Bytes) (e : Challenge) : State :=
  { record s b with
    cache := s.cache.insert b (e, if adv then .adversary s.focusCount s.trace.length else .verification)
    focusCount := if adv then s.focusCount+1 else s.focusCount }

def programmed (s : State) (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) : State :=
  { record s b with
    cache := s.cache.insert b (e, .signing)
    replyLog := s.replyLog ++ [⟨m, reply⟩] }

/-- All fresh adversary H_f misses focus, whatever their byte length. -/
def answerHash (adv : Bool) (b : Bytes) : Run Challenge := do
  let s ← get
  match s.cache.lookup b with
  | some (e, _) =>
    modify (fun t => record t b)
    observe (.combine b none)
    pure e
  | none =>
    modify (fun t => record t b)
    observe (.combine b (some (if adv then .adversary s.focusCount s.trace.length else .verification)))
    let e ← if adv then liftM focused else privateSample ($ᵗ Challenge)
    modify fun t => { t with
      cache := t.cache.insert b (e, if adv then .adversary s.focusCount s.trace.length else .verification)
      focusCount := if adv then s.focusCount+1 else t.focusCount }
    pure e

def baseImpl (adv : Bool) : QueryImpl Flat.Base Run :=
  (fun q => liftM (HasQuery.query (spec := FocusSpec) (.inl q) : OracleComp FocusSpec (unifSpec.Range q))) +
    answerHash adv

/-- Sign performs no H_f query apart from installing this ONE fresh cell. -/
def program (b : Bytes) (e : Challenge) (m : Message) (reply : Envelope) : Run Envelope := do
  let s ← get
  if (s.cache.lookup b).isSome then fail m
  else
    modify fun t => programmed t b e m reply
    observe (.combine b (some .signing))
    pure reply

end DualCurveSecurity.Flat.Reduction
