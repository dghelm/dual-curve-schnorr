module

public import DualCurveSecurity.First.ManagedOracle
public import VCVio.OracleComp.QueryTracking.QueryLog
public import PolyFun.PFunctor.Free.Cursor.Occurrence

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleSpec OracleComp
attribute [local implicit_reducible] PFunctor.Idx

def projectSpy : Spy → Fixing.Event Bytes Bytes
  | .inner b h => .inner b h.bytes
  | .combine b _ => .combine (firstField b)

def projectEntry : (Σ q, FocusSpec.Range q) → Option (Fixing.Event Bytes Bytes)
  | ⟨.inr (.inl event), _⟩ => some (projectSpy event)
  | _ => none

def projectLog (log : QueryLog FocusSpec) : Fixing.Trace Bytes Bytes :=
  log.filterMap projectEntry

@[simp] theorem projectLog_nil : projectLog [] = [] := rfl
@[simp] theorem projectLog_append (a b : QueryLog FocusSpec) :
    projectLog (a ++ b) = projectLog a ++ projectLog b := by
  simp [projectLog]

@[simp] theorem projectLog_unif (log : QueryLog unifSpec) :
    projectLog (QueryLog.inl log) = [] := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨q, answer⟩
    change projectLog (QueryLog.inl rest) = []
    exact ih

theorem logged_map {ι V W : Type} {spec : OracleSpec ι}
    (p : OracleComp spec V) (f : V → W) :
    (f <$> p).withQueryLog = Prod.map f id <$> p.withQueryLog := by
  simp [withQueryLog, WriterT.run_map]
  rfl

/-- A computation's managed trace is exactly its administrative primitive log,
with the input trace retained. This statement is entirely structural. -/
def Traced {V : Type} (p : Run V) : Prop :=
  ∀ s z, z ∈ support (p.run s).withQueryLog →
    z.1.2.trace = s.trace ++ projectLog z.2

theorem Traced.pure {V : Type} (v : V) : Traced (pure v) := by
  intro s z hz
  simp only [StateT.run_pure, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  simp

theorem Traced.bind {V W : Type} {p : Run V} {f : V → Run W}
    (hp : Traced p) (hf : ∀ v, Traced (f v)) : Traced (p >>= f) := by
  intro s z hz
  rw [StateT.run_bind, withQueryLog_bind] at hz
  obtain ⟨a, ha, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨b, hb, rfl⟩ := mem_support_map_peel _ _ hz
  change b.1.2.trace = s.trace ++ projectLog (a.2 ++ b.2)
  rw [projectLog_append, hf a.1.1 a.1.2 b hb, hp s a ha, List.append_assoc]

theorem Traced.get : Traced (get : Run State) := by
  intro s z hz
  simp only [StateT.run_get, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  simp

theorem Traced.modify (f : State → State) (hf : ∀ s, (f s).trace = s.trace) :
    Traced (modify f : Run PUnit) := by
  intro s z hz
  simp only [StateT.run_modify, withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  simp [hf]

theorem Traced.map {V W : Type} {p : Run V} (f : V → W) (hp : Traced p) :
    Traced (f <$> p) := by
  simpa only [map_eq_pure_bind] using hp.bind (fun v => Traced.pure (f v))

/-- Uniform private randomness has no projected trace entries, even if the
sampler internally consumes several primitive integer draws. -/
theorem privateSample_traced {V : Type} (p : ProbComp V) : Traced (privateSample p) := by
  intro s z hz
  have he : ((liftM p : OracleComp FocusSpec V)).withQueryLog =
      (fun z => (z.1, QueryLog.inl z.2)) <$>
        (liftM p.withQueryLog : OracleComp FocusSpec (V × QueryLog unifSpec)) :=
    withQueryLog_liftComp_left p
  have hr : (privateSample p).run s =
      (fun v => (v, s)) <$> (liftM p : OracleComp FocusSpec V) := by
    simp [privateSample]
  rw [hr, logged_map, he, Functor.map_map, support_map] at hz
  obtain ⟨v, _, rfl⟩ := hz
  simp

/-- One administrative event, paired with its deterministic state update. -/
theorem modify_observe_traced (event : Spy) (f : State → State)
    (hf : ∀ s, (f s).trace = s.trace ++ [projectSpy event]) :
    Traced (do modify f; observe event) := by
  intro s z hz
  have he : ((do modify f; observe event : Run Unit).run s) =
      (fun u => (u, f s)) <$> spyQuery event := by
    simp [StateT.run_bind, observe]
  rw [he, logged_map] at hz
  have hq : (spyQuery event).withQueryLog =
      (do let u ← spyQuery event; pure (u, [⟨.inr (.inl event), u⟩])) := by
    exact withQueryLog_query _
  rw [hq, support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨answer, _, hu⟩ := mem_support_bind_peel _ _ hu
  rw [support_pure, Set.mem_singleton_iff] at hu
  subst u
  simpa only [Prod.map_apply, projectLog, List.filterMap_cons, projectEntry,
    List.filterMap_nil, projectSpy, id_eq] using hf s

theorem modify_observe_return_traced {V : Type} (event : Spy) (f : State → State)
    (hf : ∀ s, (f s).trace = s.trace ++ [projectSpy event]) (v : V) :
    Traced (do modify f; observe event; pure v) := by
  simpa only [bind_assoc] using (modify_observe_traced event f hf).bind (fun _ => Traced.pure v)

theorem query_traced (q : FocusSpec.Domain)
    (hq : ∀ a, projectEntry ⟨q, a⟩ = none) :
    Traced (liftM (HasQuery.query (spec := FocusSpec) q : OracleComp FocusSpec (FocusSpec.Range q))) := by
  intro s z hz
  have he : ((liftM (HasQuery.query (spec := FocusSpec) q : OracleComp FocusSpec (FocusSpec.Range q)) :
      Run (FocusSpec.Range q)).run s) =
      (fun a => (a, s)) <$> (HasQuery.query (spec := FocusSpec) q :
        OracleComp FocusSpec (FocusSpec.Range q)) := by simp
  rw [he, logged_map] at hz
  have hlog : (HasQuery.query (spec := FocusSpec) q :
      OracleComp FocusSpec (FocusSpec.Range q)).withQueryLog =
      (do let a ← (HasQuery.query (spec := FocusSpec) q : OracleComp FocusSpec (FocusSpec.Range q))
          pure (a, [⟨q, a⟩])) := withQueryLog_query q
  rw [hlog, support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨a, _, hu⟩ := mem_support_bind_peel _ _ hu
  rw [support_pure, Set.mem_singleton_iff] at hu
  subst u
  simp [projectLog, hq]

theorem answerSecond_traced (b : Bytes) : Traced (answerSecond b) := by
  unfold answerSecond
  apply Traced.get.bind
  intro s
  cases hc : s.second.lookup b with
  | some h => exact Traced.pure h
  | none =>
    apply (privateSample_traced _).bind
    intro h
    apply Traced.bind
    · apply Traced.modify
      intro _
      rfl
    · intro _
      exact Traced.pure h

theorem answerFirst_traced (b : Bytes) : Traced (answerFirst b) := by
  unfold answerFirst
  apply Traced.get.bind
  intro s
  cases hc : s.first.lookup b with
  | some h => exact modify_observe_return_traced _ _ (fun _ => rfl) h
  | none =>
    apply (privateSample_traced _).bind
    intro h
    exact modify_observe_return_traced _ _ (fun _ => rfl) h

theorem answerCombine_traced (adversarial : Bool) (b : Bytes) :
    Traced (answerCombine adversarial b) := by
  unfold answerCombine
  apply Traced.get.bind
  intro s
  cases hc : s.combine.lookup b with
  | some entry => exact modify_observe_return_traced _ _ (fun _ => rfl) entry.1
  | none =>
    cases adversarial with
    | true =>
      dsimp only
      rw [← bind_assoc]
      apply (modify_observe_traced _ _ (fun _ => rfl)).bind
      intro _
      apply (query_traced (.inr (.inr ())) (fun _ => rfl)).bind
      intro h
      apply Traced.bind
      · apply Traced.modify
        intro _
        rfl
      · intro _
        exact Traced.pure h
    | false =>
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← bind_assoc]
      apply (modify_observe_traced _ _ (fun _ => rfl)).bind
      intro _
      apply (privateSample_traced _).bind
      intro h
      apply Traced.bind
      · apply Traced.modify
        intro _
        rfl
      · intro _
        exact Traced.pure h

theorem program_traced (b : Bytes) (h : Challenge) (m : Message) : Traced (program b h m) := by
  unfold program
  apply Traced.get.bind
  intro s
  split
  · apply Traced.bind
    · apply Traced.modify
      intro _
      rfl
    · intro _
      exact Traced.pure false
  · exact modify_observe_return_traced _ _ (fun _ => rfl) true

theorem baseImpl_traced (adversarial : Bool) (q : Base.Domain) :
    Traced (baseImpl adversarial q) := by
  rcases q with q | (b | (b | b))
  · exact query_traced (.inl q) (fun _ => rfl)
  · exact answerFirst_traced b
  · exact answerSecond_traced b
  · exact answerCombine_traced adversarial b

theorem simulateQ_traced {ι V : Type} {spec : OracleSpec ι} (impl : QueryImpl spec Run)
    (hi : ∀ q, Traced (impl q)) (p : OracleComp spec V) : Traced (simulateQ impl p) := by
  induction p using OracleComp.inductionOn with
  | pure v => exact Traced.pure v
  | query_bind q next ih =>
    simpa only [simulateQ_bind, simulateQ_spec_query] using (hi q).bind ih

/-- The focused answer contributes no fixing-trace event. Thus both
completions literally retain the projection of the same primitive prefix. -/
theorem project_completion_trace {V : Type} {p : OracleComp FocusSpec V} {n : Nat}
    (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor) (.inr (.inr ())) p n)
    (c : occ.Completion) :
    projectLog (PFunctor.FreeM.Path.trace p c.path).toList =
      projectLog occ.before.toList ++
        projectLog (PFunctor.FreeM.Path.trace (occ.resume c.answer) c.suffix).toList := by
  rw [PFunctor.FreeM.Cursor.Occurrence.Completion.path,
    PFunctor.FreeM.Cursor.Occurrence.trace_plug]
  simp [projectLog, projectEntry]
  rfl

theorem completion_prefix_eq {V : Type} {p : OracleComp FocusSpec V} {n : Nat}
    (occ : PFunctor.FreeM.Cursor.Occurrence (P := FocusSpec.toPFunctor) (.inr (.inr ())) p n)
    (a b : occ.Completion) (k : Nat) (hk : k < (projectLog occ.before.toList).length) :
    (projectLog (PFunctor.FreeM.Path.trace p a.path).toList)[k]? =
      (projectLog (PFunctor.FreeM.Path.trace p b.path).toList)[k]? := by
  rw [project_completion_trace occ a, project_completion_trace occ b,
    List.getElem?_append_left hk, List.getElem?_append_left hk]

end DualCurveSecurity.FirstManaged
