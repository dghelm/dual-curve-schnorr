module

public import DualCurveSecurity.SigningOrigin

@[expose] public section
namespace DualCurveSecurity.Companion
open DCS OracleComp OracleSpec Managed

/-- Only the specialized honest-pair signer can create a signing-origin cell.
`allowed` describes its entire combiner input, including both public keys. -/
def SigningKeys (allowed : Bytes → Prop) (s : State) : Prop :=
  ∀ input e, s.combine.lookup input = some (e, .signing) → allowed input

theorem signingKeys_empty (allowed : Bytes → Prop) : SigningKeys allowed {} := by
  intro input e hc
  cases hc

theorem SigningKeys.frame {allowed : Bytes → Prop} {s t : State} (hs : SigningKeys allowed s)
    (hc : ∀ input e, t.combine.lookup input = some (e, .signing) →
      s.combine.lookup input = some (e, .signing)) : SigningKeys allowed t := by
  intro input e he
  exact hs input e (hc input e he)

theorem SigningKeys.record_second {allowed : Bytes → Prop} {s : State}
    (hs : SigningKeys allowed s) (b : Bytes) (h : Challenge) (fresh : Bool) :
    SigningKeys allowed (recordSecond s b h fresh) := hs

theorem SigningKeys.record_combine {allowed : Bytes → Prop} {s : State}
    (hs : SigningKeys allowed s) (b : Bytes) : SigningKeys allowed (recordCombine s b) := hs

theorem SigningKeys.insert_other {allowed : Bytes → Prop} {s : State}
    (hs : SigningKeys allowed s) (b : Bytes) (e : Challenge) (o : Origin) (ho : o ≠ .signing) :
    SigningKeys allowed { s with combine := s.combine.insert b (e, o) } :=
  hs.frame (Table.insert_no_new_signing s.combine b e o ho)

theorem SigningKeys.program_preserves {allowed : Bytes → Prop} {s : State}
    (hs : SigningKeys allowed s) (input : Bytes) (e : Challenge) (m : Message)
    (hi : allowed input) (z : Bool × State)
    (hz : z ∈ support ((program input e m).run s)) : SigningKeys allowed z.2 := by
  by_cases hc : (s.combine.lookup input).isSome
  · simp [program, StateT.run_bind, hc] at hz
    subst z
    exact hs
  · have he : (program input e m).run s = (fun _ => (true,
        { recordCombine s input with
          combine := (recordCombine s input).combine.insert input (e, .signing)
          programmed := (input, m) :: (recordCombine s input).programmed
          signed := m :: (recordCombine s input).signed })) <$>
        spyQuery (.combine input (some .signing)) := by
      simp [program, StateT.run_bind, hc, observe, Functor.map_map]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    intro other reply hlookup
    by_cases hj : other = input
    · subst other
      exact hi
    · change (s.combine.insert input (e, .signing)).lookup other = some (reply, .signing) at hlookup
      rw [Table.lookup_insert_ne s.combine input other (e, .signing) hj] at hlookup
      exact hs other reply hlookup

theorem answerFirst_signingKeys (allowed : Bytes → Prop) (b : Bytes) :
    StateT.PreservesInv (answerFirst b) (SigningKeys allowed) := by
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

theorem answerSecond_signingKeys (allowed : Bytes → Prop) (b : Bytes) :
    StateT.PreservesInv (answerSecond b) (SigningKeys allowed) := by
  intro s hs z hz
  cases hc : s.second.lookup b with
  | some h =>
    rw [answerSecond_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs.record_second b h false
  | none =>
    have he : (answerSecond b).run s = (do
        let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        (fun _ => (h, recordSecond s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    exact hs.record_second b h true

theorem answerCombine_signingKeys (allowed : Bytes → Prop) (a : Bool) (b : Bytes) :
    StateT.PreservesInv (answerCombine a b) (SigningKeys allowed) := by
  intro s hs z hz
  cases hc : s.combine.lookup b with
  | some entry =>
    rw [answerCombine_hit a s b entry.1 entry.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs.record_combine b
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
      exact (hs.record_combine b).insert_other b h .verification (by decide)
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
      exact (hs.record_combine b).insert_other b h _ (by simp)

theorem base_signingKeys (allowed : Bytes → Prop) (a : Bool) :
    QueryImpl.PreservesInv (baseImpl a) (SigningKeys allowed) := by
  apply QueryImpl.PreservesInv.add
  · intro q
    exact StateT.preservesInv_monadLift _ _
  · rintro (b | (b | b))
    · exact answerFirst_signingKeys allowed b
    · exact answerSecond_signingKeys allowed b
    · exact answerCombine_signingKeys allowed a b


end DualCurveSecurity.Companion
