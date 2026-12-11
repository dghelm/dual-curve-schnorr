module

public import DualCurveSecurity.Source.Reduction.State
public import VCVio.CryptoFoundations.ReplayFork

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

noncomputable instance : UniformAnswerMeasure (Spy →ₒ Unit) :=
  UniformAnswerMeasure.ofFiniteNonempty _
noncomputable instance : UniformAnswerMeasure (Unit →ₒ Challenge) :=
  UniformAnswerMeasure.ofFiniteNonempty _

def spyQuery (event : Spy) : OracleComp FocusSpec Unit :=
  HasQuery.query (spec := FocusSpec) (.inr (.inl event))
def observe (event : Spy) : Run Unit := liftM (spyQuery event)
def privateSample {V : Type} (p : ProbComp V) : Run V :=
  liftM (liftM p : OracleComp FocusSpec V)

def primitiveImpl : QueryImpl FocusSpec ProbComp :=
  unifSpec.passthrough +
    (((fun _ : Spy => (pure () : ProbComp Unit)) : QueryImpl (Spy →ₒ Unit) ProbComp) +
      ((fun _ : Unit => ($ᵗ Challenge : ProbComp Challenge)) : QueryImpl (Unit →ₒ Challenge) ProbComp))

def recordInner (s : State) (b : Bytes) (h : Challenge) (fresh : Bool) : State :=
  { s with
    cache := if fresh then s.cache.insert b (h, .inner) else s.cache
    trace := s.trace ++ [.inner b h.bytes]
    collision := s.collision || (fresh && (innerTable s.cache).values.contains h)
    late := s.late || (fresh && s.combineFields.contains h.bytes) }

def recordCombine (side : Survivor) (s : State) (b : Bytes) : State :=
  { s with
    trace := s.trace ++ [.combine (targetField side b)]
    combineFields := s.combineFields.insert (targetField side b)
    lastCombine := some b }

/-- The one byte cache is consulted before any answer is sampled. Only fresh
adversarial 64-byte queries focus. All non-64 answers, in both inner roles,
use the same private lazy cache and feed the same collision/late flags. -/
def answerHash (side : Survivor) (adversarial : Bool) (b : Bytes) : Run Challenge := do
  let s ← get
  if b.length = 64 then
    match s.cache.lookup b with
    | some (h, _) =>
      modify (fun t => recordCombine side t b)
      observe (.combine b none)
      pure h
    | none =>
      let origin := if adversarial then .adversary s.focusCount s.trace.length else .verification
      modify (fun t => recordCombine side t b)
      observe (.combine b (some origin))
      let h ← if adversarial then
          liftM (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge)
        else privateSample ($ᵗ Challenge)
      modify fun t =>
        { t with
          cache := t.cache.insert b (h, origin)
          focusCount := if adversarial then s.focusCount + 1 else t.focusCount }
      pure h
  else
    match s.cache.lookup b with
    | some (h, _) =>
      modify (fun t => recordInner t b h false)
      observe (.inner b h)
      pure h
    | none =>
      let h ← privateSample ($ᵗ Challenge)
      modify (fun t => recordInner t b h true)
      observe (.inner b h)
      pure h

def baseImpl (side : Survivor) (adversarial : Bool) : QueryImpl Source.Base Run :=
  (fun q => liftM (HasQuery.query (spec := FocusSpec) (.inl q) : OracleComp FocusSpec (unifSpec.Range q))) +
    answerHash side adversarial

/-- Every returned signing reply, including None, is retained verbatim. -/
def returnReply (m : Message) (reply : Envelope) : Run Envelope := do
  modify fun s => { s with replyLog := s.replyLog ++ [⟨m, reply⟩] }
  pure reply

def fail (m : Message) : Run Envelope := do
  modify fun s => { s with badSim := true }
  returnReply m none

/-- Install only a fresh 64-byte combiner cell. The successful return's actual
canonical bytes and signing transcript are recorded together with that cell. -/
def program (side : Survivor) (w : StoredReply) : Run Envelope := do
  let s ← get
  if (s.cache.lookup w.input).isSome then fail w.message
  else
    modify fun t =>
      { recordCombine side t w.input with
        cache := t.cache.insert w.input (w.signature.challenge, .signing)
        programmed := w :: t.programmed
        replyLog := t.replyLog ++ [⟨w.message, w.envelope⟩] }
    observe (.combine w.input (some .signing))
    pure w.envelope

end DualCurveSecurity.Source.Reduction
