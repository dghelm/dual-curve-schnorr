module

public import DualCurveSecurity.Source.All
public import DualCurveSecurity.Strong.Tables

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

inductive Origin where
  | inner
  | adversary (ordinal position : Nat)
  | signing
  | verification
  deriving DecidableEq

abbrev Cell := Challenge × Origin

inductive Spy where
  | inner (input : Bytes) (answer : Challenge)
  | combine (input : Bytes) (fresh : Option Origin)
  deriving DecidableEq

abbrev FocusSpec := unifSpec + ((Spy →ₒ Unit) + (Unit →ₒ Challenge))

/-- The record preserves actual canonical reply data; its lookup/validity and
reply-log membership are proved as invariants of the concrete signer. -/
structure StoredReply where
  message : Message
  signature : Signature F₁ F₂
  firstDigest : Challenge
  secondDigest : Challenge

def StoredReply.input (w : StoredReply) : Bytes := Source.combineInput w.firstDigest w.secondDigest

def StoredReply.envelope (w : StoredReply) : Envelope :=
  some (encodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ w.signature)

/-- ONE actual oracle cache, not a product of role caches. Everything else is
deterministic bookkeeping for the reduction and its proofs. -/
structure State where
  cache : Managed.Table Cell := {}
  trace : Fixing.Trace Bytes Bytes := []
  combineFields : List Bytes := []
  focusCount : Nat := 0
  replyLog : QueryLog SignSpec := []
  programmed : List StoredReply := []
  badSim : Bool := false
  collision : Bool := false
  late : Bool := false
  lastCombine : Option Bytes := none

abbrev Run := StateT State (OracleComp FocusSpec)

def targetField : Survivor → Bytes → Bytes
  | .first, b => b.take 32
  | .second, b => b.drop 32

/-- An ANALYSIS projection of the one actual cache. Non-64 cells include both
inner roles and all other adversarial inputs of those lengths. No new oracle
is implemented by this projection. -/
def innerTable : Managed.Table Cell → Managed.Table Challenge
  | .empty => .empty
  | .entry t b v => if b.length = 64 then innerTable t else (innerTable t).insert b v.1

def State.lookup (s : State) (b : Bytes) : Option Challenge := (s.cache.lookup b).map Prod.fst

def State.innerLookup (s : State) : Bytes → Option Challenge := (innerTable s.cache).lookup

def State.romCache (s : State) : Source.HashSpec.QueryCache :=
  OracleSpec.QueryCache.ofFn s.lookup

theorem innerTable_lookup (t : Managed.Table Cell) (b : Bytes) :
    (innerTable t).lookup b = if b.length = 64 then none else (t.lookup b).map Prod.fst := by
  induction t with
  | empty => simp [innerTable]
  | entry t k v ih =>
    by_cases hb : b = k
    · subst b
      by_cases hk : k.length = 64 <;>
        simp [innerTable, hk, Managed.Table.insert, ih]
    · by_cases hk : k.length = 64 <;>
        simp [innerTable, hk, Managed.Table.insert, Managed.Table.lookup, hb, ih]

theorem innerLookup_eq (s : State) (b : Bytes) (hb : b.length ≠ 64) :
    s.innerLookup b = s.lookup b := by simp [State.innerLookup, State.lookup, innerTable_lookup, hb]

@[simp] theorem innerLookup_64 (s : State) (b : Bytes) (hb : b.length = 64) :
    s.innerLookup b = none := by simp [State.innerLookup, innerTable_lookup, hb]

@[simp] theorem targetField_combineInput (side : Survivor) (u v : Challenge) :
    targetField side (Source.combineInput u v) = (match side with | .first => u.bytes | .second => v.bytes) := by
  cases side <;> simp [targetField, Source.combineInput, ← u.width]

/-- Raw inner inputs from the two roles are disjoint WITHIN one signature,
where they carry the same message. Across different messages they may overlap. -/
theorem inner_roles_ne {A₁ A₂ : Type} [Zero A₁] [Zero A₂]
    (ea : PointEncoding A₁ 33) (eb : PointEncoding A₂ 67)
    (r₁ p₁ : A₁) (r₂ p₂ : A₂) (m : Bytes)
    (hr₁ : r₁ ≠ 0) (hp₁ : p₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hp₂ : p₂ ≠ 0) :
    Source.innerInput ea r₁ p₁ m ≠ Source.innerInput eb r₂ p₂ m := by
  intro h
  have hh := congrArg List.length h
  simp only [Source.innerInput, List.length_append, ea.length r₁ hr₁, ea.length p₁ hp₁,
    eb.length r₂ hr₂, eb.length p₂ hp₂] at hh
  omega

end DualCurveSecurity.Source.Reduction
