module

public import DualCurveSecurity.Transcript
public import DualCurveSecurity.Fixing
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

@[expose] public section
namespace DualCurveSecurity.Managed
open DCS OracleSpec OracleComp

/-- A persistent table containing exactly its finite update history. Lookup
builds the same chain of equality tests as functional updates. -/
inductive Table (V : Type) where
  | empty
  | entry (previous : Table V) (key : Bytes) (value : V)

instance {V : Type} : EmptyCollection (Table V) := ⟨.empty⟩

@[simp] def Table.lookup {V : Type} : Table V → Bytes → Option V
  | .empty => fun _ => none
  | .entry previous b v => Function.update previous.lookup b (some v)

@[simp] def Table.keys {V : Type} : Table V → List Bytes
  | .empty => []
  | .entry previous b _ => b :: previous.keys

@[simp] def Table.values {V : Type} : Table V → List V
  | .empty => []
  | .entry previous _ v => v :: previous.values

def Table.insert {V : Type} (t : Table V) (b : Bytes) (v : V) : Table V :=
  .entry t b v

@[simp] theorem Table.lookup_empty {V : Type} (b : Bytes) : ({} : Table V).lookup b = none := rfl
@[simp] theorem Table.keys_empty {V : Type} : ({} : Table V).keys = [] := rfl
@[simp] theorem Table.values_empty {V : Type} : ({} : Table V).values = [] := rfl

@[simp] theorem Table.lookup_insert {V : Type} (t : Table V) (b : Bytes) (v : V) :
    (t.insert b v).lookup b = some v := by simp [Table.insert]

theorem Table.lookup_insert_ne {V : Type} (t : Table V) (b x : Bytes) (v : V)
    (h : x ≠ b) : (t.insert b v).lookup x = t.lookup x := by simp [Table.insert, h]

theorem Table.lookup_mem_keys {V : Type} (t : Table V) (b : Bytes) (v : V)
    (h : t.lookup b = some v) : b ∈ t.keys := by
  induction t generalizing b v with
  | empty => cases h
  | entry previous key value ih =>
    by_cases hb : b = key
    · simp [hb]
    · apply List.mem_cons_of_mem
      exact ih b v (by simpa [Table.lookup, hb] using h)

theorem Table.keys_values_length {V : Type} (t : Table V) : t.keys.length = t.values.length := by
  induction t <;> simp_all

inductive Origin where
  | adversary (ordinal position : Nat)
  | signing
  | verification
  deriving DecidableEq

/-- Administrative trace metadata; the answer type of this service is Unit.
`combine` is emitted before its answer, and `inner` after its answer. -/
inductive Spy where
  | inner (input : Bytes) (answer : Challenge)
  | combine (input : Bytes) (fresh : Option Origin)
  deriving DecidableEq

/-- The only probabilistic focus is the final Unit-indexed Challenge service.
The middle service records deterministic, nonfocus trace events. -/
abbrev FocusSpec := unifSpec + ((Spy →ₒ Unit) + (Unit →ₒ Challenge))

structure State where
  first : Table Challenge := {}
  second : Table Challenge := {}
  combine : Table (Challenge × Origin) := {}
  trace : Fixing.Trace Bytes Bytes := []
  combineFields : List Bytes := []
  focusCount : Nat := 0
  signed : List Message := []
  programmed : List (Bytes × Message) := []
  badSim : Bool := false
  collision : Bool := false
  late : Bool := false
  lastCombine : Option Bytes := none

/-- On a well-formed combiner input, the surviving second digest starts after
33 + 67 + 32 bytes. Malformed inputs are conservatively included as targets. -/
def secondField (b : Bytes) : Bytes := b.drop 132

abbrev Run := StateT State (OracleComp FocusSpec)

def spyQuery (event : Spy) : OracleComp FocusSpec Unit :=
  HasQuery.query (spec := FocusSpec) (.inr (.inl event))

def observe (event : Spy) : Run Unit := liftM (spyQuery event)

def privateSample {V : Type} (p : ProbComp V) : Run V :=
  liftM (liftM p : OracleComp FocusSpec V)

def answerFirst (b : Bytes) : Run Challenge := do
  let s ← get
  match s.first.lookup b with
  | some h => pure h
  | none =>
    let h ← privateSample ($ᵗ Challenge)
    modify fun t => { t with first := t.first.insert b h }
    pure h

def recordSecond (s : State) (b : Bytes) (h : Challenge) (fresh : Bool) : State :=
  { s with
    second := if fresh then s.second.insert b h else s.second
    trace := s.trace ++ [.inner b h.bytes]
    collision := s.collision || (fresh && s.second.values.contains h)
    late := s.late || (fresh && s.combineFields.contains h.bytes) }

def answerSecond (b : Bytes) : Run Challenge := do
  let s ← get
  match s.second.lookup b with
  | some h =>
    modify (fun t => recordSecond t b h false)
    observe (.inner b h)
    pure h
  | none =>
    let h ← privateSample ($ᵗ Challenge)
    modify (fun t => recordSecond t b h true)
    observe (.inner b h)
    pure h

def recordCombine (s : State) (b : Bytes) : State :=
  { s with trace := s.trace ++ [.combine (secondField b)]
           combineFields := s.combineFields.insert (secondField b)
           lastCombine := some b }

/-- Cache hits never focus. A final-Verify miss is sampled privately and is
labelled separately, so it cannot later be selected as an adversarial miss. -/
def answerCombine (adversarial : Bool) (b : Bytes) : Run Challenge := do
  let s ← get
  match s.combine.lookup b with
  | some (h, _) =>
    modify (fun u => recordCombine u b)
    observe (.combine b none)
    pure h
  | none =>
    if adversarial then
      modify (fun u => recordCombine u b)
      observe (.combine b (some (.adversary s.focusCount s.trace.length)))
      let h ← liftM (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge)
      modify fun u => { u with
        combine := u.combine.insert b (h, .adversary s.focusCount s.trace.length)
        focusCount := s.focusCount + 1 }
      pure h
    else
      modify (fun u => recordCombine u b)
      observe (.combine b (some .verification))
      let h ← privateSample ($ᵗ Challenge)
      modify fun u => { u with combine := u.combine.insert b (h, .verification) }
      pure h

/-- Programming is fail-closed and never invokes focus. A programming event is
also a combiner definition for the late-preimage event. -/
def program (b : Bytes) (h : Challenge) (m : Message) : Run Bool := do
  let s ← get
  if (s.combine.lookup b).isSome then
    modify fun t => { t with badSim := true }
    pure false
  else
    modify fun u =>
      let t := recordCombine u b
      { t with combine := t.combine.insert b (h, .signing)
               programmed := (b, m) :: t.programmed
               signed := m :: t.signed }
    observe (.combine b (some .signing))
    pure true

def hashImpl (adversarial : Bool) : QueryImpl HashSpec Run
  | .inl b => answerFirst b
  | .inr (.inl b) => answerSecond b
  | .inr (.inr b) => answerCombine adversarial b

def baseImpl (adversarial : Bool) : QueryImpl Base Run :=
  (fun q => liftM (HasQuery.query (spec := FocusSpec) (.inl q) :
    OracleComp FocusSpec (unifSpec.Range q))) + hashImpl adversarial

/-- The local cache-hit equation certifies the absence of a focus query. -/
theorem answerCombine_hit (adversarial : Bool) (s : State) (b : Bytes)
    (h : Challenge) (o : Origin) (hc : s.combine.lookup b = some (h, o)) :
    (answerCombine adversarial b).run s =
      (fun _ => (h, recordCombine s b)) <$> spyQuery (.combine b none) := by
  simp [answerCombine, StateT.run_bind, hc, observe, Functor.map_map]

theorem answerSecond_hit (s : State) (b : Bytes) (h : Challenge)
    (hc : s.second.lookup b = some h) :
    (answerSecond b).run s =
      (fun _ => (h, recordSecond s b h false)) <$> spyQuery (.inner b h) := by
  simp [answerSecond, StateT.run_bind, hc, observe, Functor.map_map]

/-- Every recorded evaluation remains represented by the current cache. This
is the invariant used to turn managed executions into consistent fixing traces. -/
def History (s : State) : Prop :=
  ∀ b h, Fixing.Event.inner b h ∈ s.trace →
    ∃ e, s.second.lookup b = some e ∧ e.bytes = h

theorem history_empty : History ({} : State) := by
  intro b h he
  cases he

theorem History.consistent {s : State} (hs : History s) : Fixing.Consistent s.trace := by
  intro a b x h g ha hb
  obtain ⟨e, he, eh⟩ := hs x h (List.mem_of_getElem? ha)
  obtain ⟨f, hf, fg⟩ := hs x g (List.mem_of_getElem? hb)
  have ef : e = f := Option.some.inj (he.symm.trans hf)
  exact eh.symm.trans (ef ▸ fg)

theorem history_recordSecond (s : State) (b : Bytes) (h : Challenge) (fresh : Bool)
    (hs : History s)
    (hc : if fresh then s.second.lookup b = none else s.second.lookup b = some h) :
    History (recordSecond s b h fresh) := by
  intro x g hx
  simp only [recordSecond, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx
  · obtain ⟨e, he, eg⟩ := hs x g hx
    refine ⟨e, ?_, eg⟩
    cases fresh with
    | false => exact he
    | true =>
      have hne : x ≠ b := by
        intro hxb
        subst x
        simp_all
      exact (Table.lookup_insert_ne s.second b x h hne).trans he
  · cases hx
    refine ⟨h, ?_, rfl⟩
    cases fresh with
    | false => exact hc
    | true => exact Table.lookup_insert s.second b h

theorem history_recordCombine (s : State) (b : Bytes) (hs : History s) :
    History (recordCombine s b) := by
  intro x h hx
  simp only [recordCombine, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx
  · exact hs x h hx
  · cases hx

theorem answerSecond_history (b : Bytes) : StateT.PreservesInv (answerSecond b) History := by
  intro s hs z hz
  cases hc : s.second.lookup b with
  | some h =>
    rw [answerSecond_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact history_recordSecond s b h false hs hc
  | none =>
    have heq : (answerSecond b).run s =
        (do
          let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
          (fun _ => (h, recordSecond s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [heq] at hz
    obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    exact history_recordSecond s b h true hs hc

theorem answerFirst_history (b : Bytes) : StateT.PreservesInv (answerFirst b) History := by
  intro s hs z hz
  cases hc : s.first.lookup b with
  | some h =>
    have heq : (answerFirst b).run s = pure (h, s) := by
      simp [answerFirst, StateT.run_bind, hc]
    rw [heq, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact hs
  | none =>
    have heq : (answerFirst b).run s =
        (fun h => (h, { s with first := s.first.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample]
    rw [heq, support_map] at hz
    obtain ⟨h, _, rfl⟩ := hz
    exact hs

theorem answerCombine_history (adversarial : Bool) (b : Bytes) :
    StateT.PreservesInv (answerCombine adversarial b) History := by
  intro s hs z hz
  cases hc : s.combine.lookup b with
  | some entry =>
    rw [answerCombine_hit adversarial s b entry.1 entry.2 hc,
      support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact history_recordCombine s b hs
  | none =>
    cases adversarial with
    | false =>
      have heq : (answerCombine false b).run s = (do
          let _ ← spyQuery (.combine b (some .verification))
          (fun h => (h, { recordCombine s b with
            combine := (recordCombine s b).combine.insert b (h, .verification) })) <$>
            (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)) := by
        simp [answerCombine, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
      rw [heq] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, rfl⟩ := mem_support_map_peel _ _ hz
      exact history_recordCombine s b hs
    | true =>
      have heq : (answerCombine true b).run s = (do
          let _ ← spyQuery (.combine b (some (.adversary s.focusCount s.trace.length)))
          (fun h => (h, { recordCombine s b with
            combine := (recordCombine s b).combine.insert b
              (h, .adversary s.focusCount s.trace.length)
            focusCount := s.focusCount + 1 })) <$>
            (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge)) := by
        simp [answerCombine, StateT.run_bind, hc, observe, Functor.map_map]
      rw [heq] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, rfl⟩ := mem_support_map_peel _ _ hz
      exact history_recordCombine s b hs

theorem baseImpl_history (adversarial : Bool) :
    QueryImpl.PreservesInv (baseImpl adversarial) History := by
  apply QueryImpl.PreservesInv.add
  · intro q
    exact StateT.preservesInv_monadLift _ _
  · rintro (b | (b | b))
    · exact answerFirst_history b
    · exact answerSecond_history b
    · exact answerCombine_history adversarial b

theorem privateSample_history {V : Type} (p : ProbComp V) :
    StateT.PreservesInv (privateSample p) History :=
  StateT.preservesInv_monadLift _ _

theorem modify_history (f : State → State) (hf : ∀ s, History s → History (f s)) :
    StateT.PreservesInv (modify f : Run PUnit) History := by
  intro s hs z hz
  rw [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact hf s hs

theorem program_history (b : Bytes) (h : Challenge) (m : Message) :
    StateT.PreservesInv (program b h m) History := by
  intro s hs z hz
  by_cases hc : (s.combine.lookup b).isSome
  · have he : (program b h m).run s = pure (false, { s with badSim := true }) := by
      simp [program, StateT.run_bind, hc]
    rw [he, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact hs
  · have he : (program b h m).run s = (fun _ => (true,
        { recordCombine s b with
          combine := (recordCombine s b).combine.insert b (h, .signing)
          programmed := (b, m) :: (recordCombine s b).programmed
          signed := m :: (recordCombine s b).signed })) <$> spyQuery (.combine b (some .signing)) := by
      simp [program, StateT.run_bind, hc, observe, Functor.map_map]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact history_recordCombine s b hs

end DualCurveSecurity.Managed
