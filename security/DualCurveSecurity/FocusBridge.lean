module

public import DualCurveSecurity.TraceBridge
public import VCVio.CryptoFoundations.ReplayFork

@[expose] public section
namespace DualCurveSecurity.Managed
open DCS OracleSpec OracleComp
attribute [local implicit_reducible] PFunctor.Idx

abbrev Entry := Σ q, FocusSpec.Range q
abbrev focusIndex : FocusSpec.Domain := .inr (.inr ())
def focusEntry (e : Challenge) : Entry := ⟨focusIndex, e⟩
def spyEntry (s : Spy) : Entry := ⟨.inr (.inl s), ()⟩
def isFocus (e : Entry) : Bool := decide (e.1 = focusIndex)
def countFocus (log : QueryLog FocusSpec) : Nat := log.countP isFocus

def focused : OracleComp FocusSpec Challenge := HasQuery.query (spec := FocusSpec) focusIndex

theorem spyQuery_log (event : Spy) :
    (spyQuery event).withQueryLog =
      (do let u ← spyQuery event; pure (u, [spyEntry event])) := by
  change (liftM (OracleSpec.query (spec := FocusSpec) (.inr (.inl event))) : OracleComp FocusSpec Unit).withQueryLog =
    (do let u ← (liftM (OracleSpec.query (spec := FocusSpec) (.inr (.inl event))) : OracleComp FocusSpec Unit)
        pure (u, [spyEntry event]))
  rw [withQueryLog_query]
  congr 1

theorem focused_log : focused.withQueryLog =
    (do let e ← focused; pure (e, [focusEntry e])) := by
  exact withQueryLog_query (spec := FocusSpec) focusIndex

theorem log_spy_focus {V : Type} (event : Spy) (f : Challenge → V) :
    (do let _ ← spyQuery event; f <$> focused).withQueryLog =
      (do let _ ← spyQuery event; let h ← focused
          pure (f h, [spyEntry event, focusEntry h])) := by
  rw [withQueryLog_bind, spyQuery_log, logged_map, focused_log]
  simp [Functor.map_map]

@[simp] theorem countFocus_nil : countFocus [] = 0 := rfl
@[simp] theorem countFocus_append (a b : QueryLog FocusSpec) :
    countFocus (a ++ b) = countFocus a + countFocus b := by simp [countFocus]
@[simp] theorem countFocus_spy (event : Spy) : countFocus [spyEntry event] = 0 := by
  simp [countFocus, spyEntry, isFocus, focusIndex]
@[simp] theorem countFocus_answer (e : Challenge) : countFocus [focusEntry e] = 1 := by
  simp [countFocus, focusEntry, isFocus]
theorem countFocus_eq_countQ (log : QueryLog FocusSpec) :
    countFocus log = log.countQ (· = focusIndex) := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    by_cases h : entry.1 = focusIndex <;>
      simpa [countFocus, QueryLog.countQ_cons, isFocus, h] using ih
@[simp] theorem projectLog_spy (event : Spy) : projectLog [spyEntry event] = [event.project] := rfl
@[simp] theorem projectLog_focus (e : Challenge) : projectLog [focusEntry e] = [] := rfl

/-- A cache cell's provenance includes the actual adjacent administrative call
and focused reply, at their actual query ordinal and projected trace position.
No success-conditioned probability statement occurs in this invariant. -/
def LocatedFocus (log : QueryLog FocusSpec) (input : Bytes) (answer : Challenge)
    (ordinal position : Nat) : Prop :=
  ∃ before after,
    log = before ++ [spyEntry (.combine input (some (.adversary ordinal position))), focusEntry answer] ++ after ∧
    countFocus before = ordinal ∧ (projectLog before).length = position

theorem LocatedFocus.append {log : QueryLog FocusSpec} {input : Bytes}
    {answer : Challenge} {ordinal position : Nat} (h : LocatedFocus log input answer ordinal position)
    (tail : QueryLog FocusSpec) : LocatedFocus (log ++ tail) input answer ordinal position := by
  obtain ⟨before, after, he, hn, hp⟩ := h
  exact ⟨before, after ++ tail, by simp [he, List.append_assoc], hn, hp⟩

theorem LocatedFocus.query_value {log : QueryLog FocusSpec} {input : Bytes}
    {answer : Challenge} {ordinal position : Nat} (h : LocatedFocus log input answer ordinal position) :
    QueryLog.getQueryValue? log focusIndex ordinal = some answer := by
  obtain ⟨before, after, rfl, hn, _⟩ := h
  have hc : (before ++ [spyEntry (.combine input (some (.adversary ordinal position)))]).countQ
      (· = focusIndex) = ordinal := by
    rw [← countFocus_eq_countQ]
    rw [countFocus_append, countFocus_spy, Nat.add_zero, hn]
  have he := QueryLog.getQueryValue?_append_self_at_countQ
    (before ++ [spyEntry (.combine input (some (.adversary ordinal position)))]) after focusIndex answer
  rw [hc] at he
  convert he using 1; simp [List.append_assoc, focusEntry]

def FocusGood (s : State) (log : QueryLog FocusSpec) : Prop :=
  s.trace = projectLog log ∧ s.focusCount = countFocus log ∧
    ∀ input answer ordinal position,
      s.combine.lookup input = some (answer, .adversary ordinal position) →
      LocatedFocus log input answer ordinal position

theorem focusGood_empty : FocusGood ({} : State) [] := by
  refine ⟨rfl, rfl, ?_⟩
  intro input answer ordinal position h
  cases h

def FocusPreserves {V : Type} (p : Run V) : Prop :=
  ∀ s before, FocusGood s before → ∀ z,
    z ∈ support (p.run s).withQueryLog → FocusGood z.1.2 (before ++ z.2)

theorem FocusPreserves.pure {V : Type} (v : V) : FocusPreserves (pure v) := by
  intro s before hs z hz
  simp only [StateT.run_pure, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  simpa only [List.append_nil] using hs

theorem FocusPreserves.bind {V W : Type} {p : Run V} {f : V → Run W}
    (hp : FocusPreserves p) (hf : ∀ v, FocusPreserves (f v)) : FocusPreserves (p >>= f) := by
  intro s before hs z hz
  rw [StateT.run_bind, withQueryLog_bind] at hz
  obtain ⟨a, ha, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨b, hb, rfl⟩ := mem_support_map_peel _ _ hz
  exact List.append_assoc before a.2 b.2 ▸ hf a.1.1 a.1.2 (before ++ a.2) (hp s before hs a ha) b hb

theorem FocusPreserves.get : FocusPreserves (get : Run State) := by
  intro s before hs z hz
  simp only [StateT.run_get, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  simpa only [List.append_nil] using hs

/-- An operation is passive for focus provenance when it emits no focus reply,
does not advance the focus counter, and creates no adversarial-origin cache cell.
It may update or program other cells and append administrative events. -/
def Passive {V : Type} (p : Run V) : Prop :=
  ∀ s z, z ∈ support (p.run s).withQueryLog →
    z.1.2.focusCount = s.focusCount ∧ countFocus z.2 = 0 ∧
    ∀ input answer ordinal position,
      z.1.2.combine.lookup input = some (answer, .adversary ordinal position) →
      s.combine.lookup input = some (answer, .adversary ordinal position)

theorem Passive.pure {V : Type} (v : V) : Passive (pure v) := by
  intro s z hz
  simp only [StateT.run_pure, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact ⟨rfl, rfl, fun _ _ _ _ h => h⟩

theorem Passive.bind {V W : Type} {p : Run V} {f : V → Run W}
    (hp : Passive p) (hf : ∀ v, Passive (f v)) : Passive (p >>= f) := by
  intro s z hz
  rw [StateT.run_bind, withQueryLog_bind] at hz
  obtain ⟨a, ha, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨b, hb, rfl⟩ := mem_support_map_peel _ _ hz
  obtain ⟨ha₁, ha₂, ha₃⟩ := hp s a ha
  obtain ⟨hb₁, hb₂, hb₃⟩ := hf a.1.1 a.1.2 b hb
  refine ⟨hb₁.trans ha₁, ?_, fun input answer ordinal position he =>
    ha₃ input answer ordinal position (hb₃ input answer ordinal position he)⟩
  change countFocus (a.2 ++ b.2) = 0
  rw [countFocus_append, ha₂, hb₂, Nat.zero_add]

theorem Passive.get : Passive (get : Run State) := by
  intro s z hz
  simp only [StateT.run_get, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact ⟨rfl, rfl, fun _ _ _ _ h => h⟩

theorem Passive.modify (f : State → State) (hc : ∀ s, (f s).focusCount = s.focusCount)
    (hn : ∀ s input answer ordinal position,
      (f s).combine.lookup input = some (answer, .adversary ordinal position) →
        s.combine.lookup input = some (answer, .adversary ordinal position)) :
    Passive (modify f : Run PUnit) := by
  intro s z hz
  simp only [StateT.run_modify, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact ⟨hc s, rfl, hn s⟩

theorem passive_traced_preserves {V : Type} {p : Run V}
    (hp : Passive p) (ht : Traced p) : FocusPreserves p := by
  intro s before hs z hz
  obtain ⟨htrace, hcount, hcells⟩ := hs
  obtain ⟨hc, hn, he⟩ := hp s z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [ht s z hz, htrace, projectLog_append]
  · rw [hc, hcount, countFocus_append, hn, Nat.add_zero]
  · intro input answer ordinal position h
    exact (hcells input answer ordinal position (he input answer ordinal position h)).append z.2

@[simp] theorem countFocus_unif (log : QueryLog unifSpec) :
    countFocus (QueryLog.inl log) = 0 := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨q, answer⟩
    simpa only [countFocus, QueryLog.inl, List.map_cons, List.countP_cons,
      isFocus, focusIndex, Sum.inl.injEq, reduceCtorEq, decide_false, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero] using ih

theorem privateSample_passive {V : Type} (p : ProbComp V) : Passive (privateSample p) := by
  intro s z hz
  have he : ((liftM p : OracleComp FocusSpec V)).withQueryLog =
      (fun z => (z.1, QueryLog.inl z.2)) <$>
        (liftM p.withQueryLog : OracleComp FocusSpec (V × QueryLog unifSpec)) :=
    withQueryLog_liftComp_left p
  have hr : (privateSample p).run s =
      (fun v => (v, s)) <$> (liftM p : OracleComp FocusSpec V) := by simp [privateSample]
  rw [hr, logged_map, he, Functor.map_map, support_map] at hz
  obtain ⟨v, _, rfl⟩ := hz
  exact ⟨rfl, countFocus_unif v.2, fun _ _ _ _ h => h⟩

theorem observe_passive (event : Spy) : Passive (observe event) := by
  intro s z hz
  have hr : (observe event).run s = (fun u => (u, s)) <$> spyQuery event := by simp [observe]
  rw [hr, logged_map] at hz
  have hlog : (spyQuery event).withQueryLog =
      (do let u ← spyQuery event; pure (u, [spyEntry event])) := by
    change (liftM (OracleSpec.query (spec := FocusSpec) (.inr (.inl event))) : OracleComp FocusSpec Unit).withQueryLog =
      (do let u ← (liftM (OracleSpec.query (spec := FocusSpec) (.inr (.inl event))) : OracleComp FocusSpec Unit)
          pure (u, [spyEntry event]))
    rw [withQueryLog_query]
    congr 1
  rw [hlog, support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨_, _, hu⟩ := mem_support_bind_peel _ _ hu
  rw [support_pure, Set.mem_singleton_iff] at hu
  subst u
  exact ⟨rfl, countFocus_spy event, fun _ _ _ _ h => h⟩

theorem query_passive (q : FocusSpec.Domain) (hq : q ≠ focusIndex) :
    Passive (liftM (HasQuery.query (spec := FocusSpec) q : OracleComp FocusSpec (FocusSpec.Range q))) := by
  intro s z hz
  have hr : ((liftM (HasQuery.query (spec := FocusSpec) q : OracleComp FocusSpec (FocusSpec.Range q)) :
      Run (FocusSpec.Range q)).run s) =
      (fun a => (a, s)) <$> (HasQuery.query (spec := FocusSpec) q :
        OracleComp FocusSpec (FocusSpec.Range q)) := by simp
  rw [hr, logged_map] at hz
  have hlog : (HasQuery.query (spec := FocusSpec) q :
      OracleComp FocusSpec (FocusSpec.Range q)).withQueryLog =
      (do let a ← (HasQuery.query (spec := FocusSpec) q : OracleComp FocusSpec (FocusSpec.Range q))
          pure (a, [⟨q, a⟩])) := withQueryLog_query q
  rw [hlog, support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨a, _, hu⟩ := mem_support_bind_peel _ _ hu
  rw [support_pure, Set.mem_singleton_iff] at hu
  subst u
  refine ⟨rfl, ?_, fun _ _ _ _ h => h⟩
  simp [countFocus, isFocus, hq]

theorem Table.insert_no_new_adversary (t : Table (Challenge × Origin))
    (b : Bytes) (e : Challenge) (o : Origin)
    (ho : ∀ n p, o ≠ .adversary n p) (input : Bytes) (answer : Challenge) (n p : Nat)
    (h : (t.insert b (e, o)).lookup input = some (answer, .adversary n p)) :
    t.lookup input = some (answer, .adversary n p) := by
  by_cases hi : input = b
  · subst input
    rw [Table.lookup_insert, Option.some.injEq, Prod.mk.injEq] at h
    exact False.elim (ho n p h.2)
  · exact (Table.lookup_insert_ne t b input (e, o) hi).symm.trans h

theorem answerFirst_passive (b : Bytes) : Passive (answerFirst b) := by
  unfold answerFirst
  apply Passive.get.bind
  intro s
  cases hc : s.first.lookup b with
  | some h => exact Passive.pure h
  | none =>
    apply (privateSample_passive _).bind
    intro h
    apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro _ _ _ _ _ he
        exact he
    · intro _
      exact Passive.pure h

theorem answerSecond_passive (b : Bytes) : Passive (answerSecond b) := by
  unfold answerSecond
  apply Passive.get.bind
  intro s
  cases hc : s.second.lookup b with
  | some h =>
    apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro _ _ _ _ _ he
        exact he
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure h
  | none =>
    apply (privateSample_passive _).bind
    intro h
    apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro _ _ _ _ _ he
        exact he
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure h

theorem program_passive (b : Bytes) (h : Challenge) (m : Message) : Passive (program b h m) := by
  unfold program
  apply Passive.get.bind
  intro s
  split
  · apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro _ _ _ _ _ he
        exact he
    · intro _
      exact Passive.pure false
  · apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro t input answer n p he
        exact Table.insert_no_new_adversary t.combine b h .signing (fun _ _ h => by cases h)
          input answer n p he
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure true

theorem answerCombine_verify_passive (b : Bytes) : Passive (answerCombine false b) := by
  unfold answerCombine
  apply Passive.get.bind
  intro s
  cases hc : s.combine.lookup b with
  | some entry =>
    apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro _ _ _ _ _ he
        exact he
    · intro _
      apply (observe_passive _).bind
      intro _
      exact Passive.pure entry.1
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Passive.bind
    · apply Passive.modify
      · intro _
        rfl
      · intro _ _ _ _ _ he
        exact he
    · intro _
      apply (observe_passive _).bind
      intro _
      apply (privateSample_passive _).bind
      intro h
      apply Passive.bind
      · apply Passive.modify
        · intro _
          rfl
        · intro t input answer n p he
          exact Table.insert_no_new_adversary t.combine b h .verification (fun _ _ h => by cases h)
            input answer n p he
      · intro _
        exact Passive.pure h

theorem answerCombine_focus_preserves (adversarial : Bool) (b : Bytes) :
    FocusPreserves (answerCombine adversarial b) := by
  cases adversarial with
  | false => exact passive_traced_preserves (answerCombine_verify_passive b) (answerCombine_traced false b)
  | true =>
    intro s before hs z hz
    obtain ⟨ht, hc, hcells⟩ := hs
    cases hcache : s.combine.lookup b with
    | some entry =>
      rw [answerCombine_hit true s b entry.1 entry.2 hcache, logged_map, spyQuery_log,
        support_map] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨_, _, hu⟩ := mem_support_bind_peel _ _ hu
      rw [support_pure, Set.mem_singleton_iff] at hu
      subst u
      change FocusGood (recordCombine s b) (before ++ [spyEntry (.combine b none)])
      refine ⟨?_, ?_, ?_⟩
      · change s.trace ++ [.combine (secondField b)] = _
        rw [projectLog_append, projectLog_spy, ht]
        rfl
      · change s.focusCount = _
        rw [countFocus_append, countFocus_spy, Nat.add_zero, hc]
      · intro input answer ordinal position he
        exact (hcells input answer ordinal position he).append _
    | none =>
      let event := Spy.combine b (some (.adversary s.focusCount s.trace.length))
      let upd (h : Challenge) : State :=
        { recordCombine s b with
          combine := s.combine.insert b (h, .adversary s.focusCount s.trace.length)
          focusCount := s.focusCount + 1 }
      have heq : (answerCombine true b).run s =
          (do let _ ← spyQuery event; (fun h => (h, upd h)) <$> focused) := by
        simp [answerCombine, hcache, StateT.run_bind, observe, focused, focusIndex,
          event, upd, Functor.map_map]
        rfl
      rw [heq, log_spy_focus] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      change FocusGood (upd h) (before ++ [spyEntry event, focusEntry h])
      refine ⟨?_, ?_, ?_⟩
      · change s.trace ++ [.combine (secondField b)] = _
        rw [projectLog_append, ht]
        rfl
      · change s.focusCount + 1 = _
        rw [countFocus_append, hc]
        rfl
      · intro input answer ordinal position he
        change (s.combine.insert b (h, .adversary s.focusCount s.trace.length)).lookup input =
          some (answer, .adversary ordinal position) at he
        by_cases hi : input = b
        · subst input
          rw [Table.lookup_insert, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, horigin⟩ := he
          obtain ⟨rfl, rfl⟩ := Origin.adversary.inj horigin
          exact ⟨before, [], by simp [event], hc.symm, congrArg List.length ht.symm⟩
        · have hold := (Table.lookup_insert_ne s.combine b input
            (h, .adversary s.focusCount s.trace.length) hi).symm.trans he
          exact (hcells input answer ordinal position hold).append _

theorem baseImpl_focus_preserves (adversarial : Bool) (q : Base.Domain) :
    FocusPreserves (baseImpl adversarial q) := by
  rcases q with q | (b | (b | b))
  · exact passive_traced_preserves
      (query_passive (.inl q) (by intro h; cases h)) (query_traced (.inl q) (fun _ => rfl))
  · exact passive_traced_preserves (answerFirst_passive b) (answerFirst_traced b)
  · exact passive_traced_preserves (answerSecond_passive b) (answerSecond_traced b)
  · exact answerCombine_focus_preserves adversarial b

theorem baseImpl_verify_passive (q : Base.Domain) : Passive (baseImpl false q) := by
  rcases q with q | (b | (b | b))
  · exact query_passive (.inl q) (by intro h; cases h)
  · exact answerFirst_passive b
  · exact answerSecond_passive b
  · exact answerCombine_verify_passive b

theorem simulateQ_focus_preserves {ι V : Type} {spec : OracleSpec ι} (impl : QueryImpl spec Run)
    (hi : ∀ q, FocusPreserves (impl q)) (p : OracleComp spec V) : FocusPreserves (simulateQ impl p) := by
  induction p using OracleComp.inductionOn with
  | pure v => exact FocusPreserves.pure v
  | query_bind q next ih =>
    simpa only [simulateQ_bind, simulateQ_spec_query] using (hi q).bind ih

theorem simulateQ_passive {ι V : Type} {spec : OracleSpec ι} (impl : QueryImpl spec Run)
    (hi : ∀ q, Passive (impl q)) (p : OracleComp spec V) : Passive (simulateQ impl p) := by
  induction p using OracleComp.inductionOn with
  | pure v => exact Passive.pure v
  | query_bind q next ih =>
    simpa only [simulateQ_bind, simulateQ_spec_query] using (hi q).bind ih

/-- Two decompositions at the same numbered charged event have the same
strict prefix and answer. This is the list-level link to typed Cursor occurrences. -/
theorem split_countP_unique {V : Type} (charged : V → Bool)
    (a b c d : List V) (x y : V) (hx : charged x = true) (hy : charged y = true)
    (he : a ++ x :: b = c ++ y :: d) (hc : a.countP charged = c.countP charged) :
    a = c ∧ x = y ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simpa only [List.nil_append, List.cons.injEq, true_and] using he
    | cons z zs =>
      have hhead : x = z := (List.cons.inj he).1
      subst z
      simp [hx] at hc
  | cons z zs ih =>
    cases c with
    | nil =>
      have hhead : z = y := (List.cons.inj he).1
      subst z
      simp [hy] at hc
    | cons w ws =>
      obtain ⟨hzw, htail⟩ := List.cons.inj he
      subst w
      have hcount : zs.countP charged = ws.countP charged := by
        simpa only [List.countP_cons, Nat.add_right_cancel_iff] using hc
      obtain ⟨rfl, rfl, rfl⟩ := ih ws htail hcount
      exact ⟨rfl, rfl, rfl⟩

theorem countFocus_before {V : Type} {p : OracleComp FocusSpec V} {n : Nat}
    (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor) focusIndex p n) :
    countFocus occ.before.toList = n := by
  rw [countFocus_eq_countQ, QueryLog.countQ_eq_occurrences]
  simp

theorem completion_log_split {V : Type} {p : OracleComp FocusSpec V} {n : Nat}
    (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor) focusIndex p n)
    (c : occ.Completion) :
    (PFunctor.FreeM.Path.trace p c.path).toList =
      List.append (α := Entry) occ.before.toList
        (List.cons (α := Entry) (focusEntry c.answer)
          (PFunctor.FreeM.Path.trace (occ.resume c.answer) c.suffix).toList) := by
  simp [PFunctor.FreeM.Cursor.Occurrence.Completion.path,
    PFunctor.FreeM.Cursor.Occurrence.trace_plug, focusEntry]

/-- Cache provenance and the typed occurrence identify the same primitive
prefix. Its last projected event is exactly the selected combiner field. -/
theorem located_prefix {V : Type} {p : OracleComp FocusSpec V} {n : Nat}
    (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor) focusIndex p n)
    (c : occ.Completion) (input : Bytes) (answer : Challenge) (position : Nat)
    (hl : LocatedFocus (PFunctor.FreeM.Path.trace p c.path).toList input answer n position) :
    (projectLog occ.before.toList).length = position + 1 ∧
      (projectLog occ.before.toList)[position]? = some (.combine (secondField input)) ∧
      c.answer = answer := by
  obtain ⟨before, after, hlog, hn, hp⟩ := hl
  let marker := spyEntry (.combine input (some (.adversary n position)))
  have he : List.append (α := Entry) occ.before.toList
        (List.cons (α := Entry) (focusEntry c.answer)
          (PFunctor.FreeM.Path.trace (occ.resume c.answer) c.suffix).toList) =
      (before ++ [marker]) ++ focusEntry answer :: after := by
    rw [← completion_log_split occ c, hlog]
    simp [marker, List.append_assoc]
  have hc : (occ.before.toList).countP isFocus = (before ++ [marker]).countP isFocus := by
    change countFocus occ.before.toList = countFocus (before ++ [marker])
    rw [countFocus_before, countFocus_append, countFocus_spy, Nat.add_zero, hn]
  have hs := split_countP_unique isFocus occ.before.toList
    (PFunctor.FreeM.Path.trace (occ.resume c.answer) c.suffix).toList
    (before ++ [marker]) after (focusEntry c.answer) (focusEntry answer) rfl rfl he hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hs.1, projectLog_append, projectLog_spy, List.length_append, List.length_singleton, hp]
  · rw [hs.1, projectLog_append, projectLog_spy]
    simpa only [Spy.project, ← hp] using
      (show (projectLog before ++ [Fixing.Event.combine (secondField input)])[(projectLog before).length]? =
        some (.combine (secondField input)) by simp)
  · have h₁ := getQueryValue?_completion_path_eq_answer occ c
    have h₂ := (show LocatedFocus (PFunctor.FreeM.Path.trace p c.path).toList input answer n position from
      ⟨before, after, hlog, hn, hp⟩).query_value
    exact Option.some.inj (h₁.symm.trans h₂)

end DualCurveSecurity.Managed
