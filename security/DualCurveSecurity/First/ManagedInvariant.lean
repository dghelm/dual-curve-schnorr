module

public import DualCurveSecurity.First.ManagedOracle

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleSpec OracleComp

/-- Local proof obligations for invariants of the surviving-inner table and
projected trace. Cache updates in other roles and signing bookkeeping are frames. -/
structure InvariantRules (Inv : State → Prop) : Prop where
  frame : ∀ s t, s.first = t.first → s.trace = t.trace →
    s.combineFields = t.combineFields → s.collision = t.collision → s.late = t.late →
    Inv s → Inv t
  inner : ∀ s b h fresh, Inv s →
    (if fresh then s.first.lookup b = none else s.first.lookup b = some h) →
    Inv (recordFirst s b h fresh)
  combine : ∀ s b, Inv s → Inv (recordCombine s b)

theorem privateSample_inv {V : Type} (Inv : State → Prop) (p : ProbComp V) :
    StateT.PreservesInv (privateSample p) Inv := StateT.preservesInv_monadLift _ _

theorem modify_inv (Inv : State → Prop) (f : State → State)
    (hf : ∀ s, Inv s → Inv (f s)) : StateT.PreservesInv (modify f : Run PUnit) Inv := by
  intro s hs z hz
  rw [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact hf s hs

variable {Inv : State → Prop}

theorem InvariantRules.second (I : InvariantRules Inv) (b : Bytes) :
    StateT.PreservesInv (answerSecond b) Inv := by
  intro s hs z hz
  cases hc : s.second.lookup b with
  | some h =>
    have he : (answerSecond b).run s = pure (h, s) := by simp [answerSecond, StateT.run_bind, hc]
    rw [he, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact hs
  | none =>
    have he : (answerSecond b).run s =
        (fun h => (h, { s with second := s.second.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨h, _, rfl⟩ := hz
    exact I.frame s _ rfl rfl rfl rfl rfl hs

theorem InvariantRules.first (I : InvariantRules Inv) (b : Bytes) :
    StateT.PreservesInv (answerFirst b) Inv := by
  intro s hs z hz
  cases hc : s.first.lookup b with
  | some h =>
    rw [answerFirst_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact I.inner s b h false hs hc
  | none =>
    have he : (answerFirst b).run s =
        (do
          let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
          (fun _ => (h, recordFirst s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    exact I.inner s b h true hs hc

theorem InvariantRules.combiner (I : InvariantRules Inv) (adversarial : Bool) (b : Bytes) :
    StateT.PreservesInv (answerCombine adversarial b) Inv := by
  intro s hs z hz
  cases hc : s.combine.lookup b with
  | some entry =>
    rw [answerCombine_hit adversarial s b entry.1 entry.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact I.combine s b hs
  | none =>
    cases adversarial with
    | false =>
      have he : (answerCombine false b).run s = (do
          let _ ← spyQuery (.combine b (some .verification))
          (fun h => (h, { recordCombine s b with
            combine := (recordCombine s b).combine.insert b (h, .verification) })) <$>
            (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)) := by
        simp [answerCombine, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
      rw [he] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, rfl⟩ := mem_support_map_peel _ _ hz
      exact I.frame (recordCombine s b) _ rfl rfl rfl rfl rfl (I.combine s b hs)
    | true =>
      have he : (answerCombine true b).run s = (do
          let _ ← spyQuery (.combine b (some (.adversary s.focusCount s.trace.length)))
          (fun h => (h, { recordCombine s b with
            combine := (recordCombine s b).combine.insert b (h, .adversary s.focusCount s.trace.length)
            focusCount := s.focusCount + 1 })) <$>
            (HasQuery.query (spec := FocusSpec) (.inr (.inr ())) : OracleComp FocusSpec Challenge)) := by
        simp [answerCombine, StateT.run_bind, hc, observe, Functor.map_map]
      rw [he] at hz
      obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨h, _, rfl⟩ := mem_support_map_peel _ _ hz
      exact I.frame (recordCombine s b) _ rfl rfl rfl rfl rfl (I.combine s b hs)

theorem InvariantRules.program_inv (I : InvariantRules Inv) (b : Bytes) (h : Challenge) (m : Message) :
    StateT.PreservesInv (program b h m) Inv := by
  intro s hs z hz
  by_cases hc : (s.combine.lookup b).isSome
  · have he : (program b h m).run s = pure (false, { s with badSim := true }) := by
      simp [program, StateT.run_bind, hc]
    rw [he, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact I.frame s _ rfl rfl rfl rfl rfl hs
  · have he : (program b h m).run s = (fun _ => (true,
        { recordCombine s b with
          combine := (recordCombine s b).combine.insert b (h, .signing)
          programmed := (b, m) :: (recordCombine s b).programmed
          signed := m :: (recordCombine s b).signed })) <$> spyQuery (.combine b (some .signing)) := by
      simp [program, StateT.run_bind, hc, observe, Functor.map_map]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact I.frame (recordCombine s b) _ rfl rfl rfl rfl rfl (I.combine s b hs)

theorem InvariantRules.base (I : InvariantRules Inv) (adversarial : Bool) :
    QueryImpl.PreservesInv (baseImpl adversarial) Inv := by
  apply QueryImpl.PreservesInv.add
  · intro q
    exact StateT.preservesInv_monadLift _ _
  · rintro (b | (b | b))
    · exact I.first b
    · exact I.second b
    · exact I.combiner adversarial b

end DualCurveSecurity.FirstManaged
