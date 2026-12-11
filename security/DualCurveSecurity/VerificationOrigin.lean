module

public import DualCurveSecurity.SigningOrigin

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Managed
open DCS OracleComp OracleSpec

/-- Before the final Verify there are no verifier-origin combiner cells. -/
def NoVerify (s : State) : Prop :=
  ∀ b e, s.combine.lookup b ≠ some (e, .verification)

theorem noVerify_empty : NoVerify {} := by intro b e h; cases h

theorem noVerify_insert {s : State} (hs : NoVerify s) (b : Bytes) (e : Challenge)
    (o : Origin) (ho : o ≠ .verification) :
    NoVerify { s with combine := s.combine.insert b (e, o) } := by
  intro x v hc
  by_cases hx : x = b
  · subst x
    rw [Table.lookup_insert] at hc
    exact ho (congrArg Prod.snd (Option.some.inj hc))
  · exact hs x v ((Table.lookup_insert_ne s.combine b x (e, o) hx).symm.trans hc)

theorem answerFirst_noVerify (b : Bytes) :
    StateT.PreservesInv (answerFirst b) NoVerify := by
  intro s hs z hz
  cases hc : s.first.lookup b with
  | some h =>
    have he : (answerFirst b).run s = pure (h, s) := by simp [answerFirst, StateT.run_bind, hc]
    rw [he, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact hs
  | none =>
    have he : (answerFirst b).run s =
        (fun h => (h, { s with first := s.first.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨h, _, rfl⟩ := hz
    exact hs

theorem answerSecond_noVerify (b : Bytes) :
    StateT.PreservesInv (answerSecond b) NoVerify := by
  intro s hs z hz
  cases hc : s.second.lookup b with
  | some h =>
    rw [answerSecond_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  | none =>
    have he : (answerSecond b).run s = (do
        let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        (fun _ => (h, recordSecond s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    exact hs

theorem answerCombine_noVerify (a : Bool) (ha : a = true) (b : Bytes) :
    StateT.PreservesInv (answerCombine a b) NoVerify := by
  intro s hs z hz
  cases hc : s.combine.lookup b with
  | some entry =>
    rw [answerCombine_hit a s b entry.1 entry.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  | none =>
    cases a with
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
      cases ha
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
      exact noVerify_insert hs b h _ (by simp)

theorem base_noVerify :
    QueryImpl.PreservesInv (baseImpl true) NoVerify := by
  apply QueryImpl.PreservesInv.add
  · intro q
    exact StateT.preservesInv_monadLift _ _
  · rintro (b | (b | b))
    · exact answerFirst_noVerify b
    · exact answerSecond_noVerify b
    · exact answerCombine_noVerify true rfl b

theorem program_noVerify (b : Bytes) (e : Challenge) (m : Message) :
    StateT.PreservesInv (program b e m) NoVerify := by
  intro s hs z hz
  by_cases hc : (s.combine.lookup b).isSome
  · simp [program, StateT.run_bind, hc] at hz
    subst z
    exact hs
  · have he : (program b e m).run s = (fun _ => (true,
        { recordCombine s b with
          combine := s.combine.insert b (e, .signing)
          programmed := (b, m) :: s.programmed
          signed := m :: s.signed })) <$> spyQuery (.combine b (some .signing)) := by
      simp [program, StateT.run_bind, hc, observe, Functor.map_map, recordCombine]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact noVerify_insert hs b e .signing (by decide)

end DualCurveSecurity.Managed

namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] in
theorem sign_noVerify (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) :
    StateT.PreservesInv (sign P x₁ y m) NoVerify := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ NoVerify (privateSample_inv _ _)
    intro e
    apply StateT.preservesInv_bind _ _ NoVerify (privateSample_inv _ _)
    intro s₂
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ NoVerify
        (modify_inv NoVerify (fun s => { s with badSim := true }) (fun _ hs => hs))
      intro _
      exact StateT.preservesInv_pure _ _
    · apply StateT.preservesInv_bind _ _ NoVerify (privateSample_inv _ _)
      intro k₁
      apply StateT.preservesInv_get_bind NoVerify
      intro before _
      apply StateT.preservesInv_bind _ _ NoVerify (answerFirst_noVerify _)
      intro h₁
      apply StateT.preservesInv_bind _ _ NoVerify (answerSecond_noVerify _)
      intro h₂
      split
      · apply StateT.preservesInv_bind _ _ NoVerify
          (modify_inv NoVerify (fun s => { s with badSim := true }) (fun _ hs => hs))
        intro _
        exact StateT.preservesInv_pure _ _
      · apply StateT.preservesInv_bind _ _ NoVerify (program_noVerify _ _ _)
        intro ok
        split <;> exact StateT.preservesInv_pure _ _

omit [DecidableEq A₁] in
theorem handler_noVerify (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (handler P x₁ y) NoVerify :=
  base_noVerify.add (fun m => sign_noVerify P x₁ y m)

end DualCurveSecurity.SecondReduction
