module

public import DualCurveSecurity.FailureAccumulation

@[expose] public section
set_option linter.concreteInstances false
set_option maxHeartbeats 1000000
namespace DualCurveSecurity.Managed
open DCS OracleComp OracleSpec

theorem Table.insert_no_new_signing (t : Table (Challenge × Origin)) (b : Bytes)
    (e : Challenge) (o : Origin) (ho : o ≠ .signing) (input : Bytes) (answer : Challenge)
    (hc : (t.insert b (e, o)).lookup input = some (answer, .signing)) :
    t.lookup input = some (answer, .signing) := by
  by_cases hi : input = b
  · rw [hi, Table.lookup_insert] at hc
    exact (ho (congrArg Prod.snd (Option.some.inj hc))).elim
  · rwa [Table.lookup_insert_ne t b input (e, o) hi] at hc

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

/-- Each signing-origin cell has a real surviving-inner evaluation on a valid
signed message. The witness is independent of the cell's reply challenge. -/
def SigningGood (P : Suite A₁ A₂) (y : A₂) (s : State) : Prop :=
  ∀ input e, s.combine.lookup input = some (e, .signing) →
    ∃ (m : Message) (r : A₂) (h : Challenge), m ∈ s.signed ∧ inDomain m ∧ r ≠ 0 ∧ secondField input = h.bytes ∧
      Fixing.Event.inner (innerInput P.encoding₂ r y m) h.bytes ∈ s.trace

theorem signingGood_empty (P : Suite A₁ A₂) (y : A₂) : SigningGood P y {} := by
  intro input e hc
  cases hc

theorem SigningGood.frame {P : Suite A₁ A₂} {y : A₂} {s t : State} (hs : SigningGood P y s)
    (hc : ∀ input e, t.combine.lookup input = some (e, .signing) →
      s.combine.lookup input = some (e, .signing))
    (ht : ∀ event, event ∈ s.trace → event ∈ t.trace)
    (hm : ∀ m, m ∈ s.signed → m ∈ t.signed) : SigningGood P y t := by
  intro input e he
  obtain ⟨m, r, h, hms, hmd, hr, hfield, hinner⟩ := hs input e (hc input e he)
  exact ⟨m, r, h, hm m hms, hmd, hr, hfield, ht _ hinner⟩

theorem SigningGood.record_second {P : Suite A₁ A₂} {y : A₂} {s : State} (hs : SigningGood P y s)
    (b : Bytes) (h : Challenge) (fresh : Bool) : SigningGood P y (recordSecond s b h fresh) := by
  apply hs.frame
  · exact fun _ _ he => he
  · intro event he
    exact List.mem_append_left _ he
  · exact fun _ he => he

theorem SigningGood.record_combine {P : Suite A₁ A₂} {y : A₂} {s : State} (hs : SigningGood P y s)
    (b : Bytes) : SigningGood P y (recordCombine s b) := by
  apply hs.frame
  · exact fun _ _ he => he
  · intro event he
    exact List.mem_append_left _ he
  · exact fun _ he => he

theorem SigningGood.insert_other {P : Suite A₁ A₂} {y : A₂} {s : State} (hs : SigningGood P y s)
    (b : Bytes) (e : Challenge) (o : Origin) (ho : o ≠ .signing) :
    SigningGood P y { s with combine := s.combine.insert b (e, o) } := by
  apply hs.frame
  · exact Table.insert_no_new_signing s.combine b e o ho
  · exact fun _ he => he
  · exact fun _ he => he

theorem SigningGood.program_preserves {P : Suite A₁ A₂} {y : A₂} {s : State}
    (hs : SigningGood P y s) (input : Bytes) (e : Challenge) (m : Message) (r : A₂) (h : Challenge)
    (hm : inDomain m) (hr : r ≠ 0) (hfield : secondField input = h.bytes)
    (hinner : Fixing.Event.inner (innerInput P.encoding₂ r y m) h.bytes ∈ s.trace)
    (z : Bool × State) (hz : z ∈ support ((program input e m).run s)) : SigningGood P y z.2 := by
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
    by_cases hi : other = input
    · subst other
      exact ⟨m, r, h, by simp, hm, hr, hfield, List.mem_append_left _ hinner⟩
    · change (s.combine.insert input (e, .signing)).lookup other = some (reply, .signing) at hlookup
      rw [Table.lookup_insert_ne s.combine input other (e, .signing) hi] at hlookup
      obtain ⟨old, r', h', hms, hmd, hr', hf, hin⟩ := hs other reply hlookup
      exact ⟨old, r', h', List.mem_cons_of_mem _ hms, hmd, hr', hf, List.mem_append_left _ hin⟩

theorem answerFirst_signingGood (P : Suite A₁ A₂) (y : A₂) (b : Bytes) :
    StateT.PreservesInv (answerFirst b) (SigningGood P y) := by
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

theorem answerSecond_signingGood (P : Suite A₁ A₂) (y : A₂) (b : Bytes) :
    StateT.PreservesInv (answerSecond b) (SigningGood P y) := by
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

theorem answerCombine_signingGood (P : Suite A₁ A₂) (y : A₂) (a : Bool) (b : Bytes) :
    StateT.PreservesInv (answerCombine a b) (SigningGood P y) := by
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

theorem base_signingGood (P : Suite A₁ A₂) (y : A₂) (a : Bool) :
    QueryImpl.PreservesInv (baseImpl a) (SigningGood P y) := by
  apply QueryImpl.PreservesInv.add
  · intro q
    exact StateT.preservesInv_monadLift _ _
  · rintro (b | (b | b))
    · exact answerFirst_signingGood P y b
    · exact answerSecond_signingGood P y b
    · exact answerCombine_signingGood P y a b

end DualCurveSecurity.Managed

namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_signingGood (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) (hm : inDomain m) (e : Challenge) (r₂ : A₂) (hr : r₂ ≠ 0) (s₂ : F₂) :
    StateT.PreservesInv (signTail P x₁ y m e r₂ s₂) (SigningGood P y) := by
  intro s hs z hz
  have he : (signTail P x₁ y m e r₂ s₂).run s = (do
      let k₁ ← (liftM (Sampling.directNonzero RealEnvelope.n₁ (by decide)) :
        OracleComp FocusSpec (Nonzero F₁))
      let z₁ ← (answerFirst (innerInput P.encoding₁ (k₁.val • P.first.generator)
        (x₁.val • P.first.generator) m)).run s
      let z₂ ← (answerSecond (innerInput P.encoding₂ r₂ y m)).run z₁.2
      (afterSecond P x₁ y m e k₁ s₂ (s.second.lookup (innerInput P.encoding₂ r₂ y m)).isSome
        z₁.1 z₂.1).run z₂.2) := by
    simp [signTail, StateT.run_bind, privateSample]
  rw [he] at hz
  obtain ⟨k₁, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₁, hz₁, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₂, hz₂, hz⟩ := mem_support_bind_peel _ _ hz
  have hs₁ := answerFirst_signingGood P y _ s hs z₁ hz₁
  have hs₂ := answerSecond_signingGood P y _ z₁.2 hs₁ z₂ hz₂
  unfold afterSecond at hz
  split at hz
  · simp at hz
    subst z
    exact hs₂
  · rw [StateT.run_bind] at hz
    obtain ⟨z₃, hz₃, hz⟩ := mem_support_bind_peel _ _ hz
    have ht := answerSecond_trace (innerInput P.encoding₂ r₂ y m) z₁.2 z₂ hz₂
    have hin : Fixing.Event.inner (innerInput P.encoding₂ r₂ y m) z₂.1.bytes ∈ z₂.2.trace := by
      rw [ht]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hg := hs₂.program_preserves (combineInput P.encoding₁ P.encoding₂
        (x₁.val • P.first.generator) y z₁.1 z₂.1) e m r₂ z₂.1 hm hr
      (secondField_combineInput P (x₁.val • P.first.generator, y) z₁.1 z₂.1
        (P.first.smul_ne_zero x₁.property) hy)
      hin z₃ hz₃
    split at hz <;> simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz <;>
      subst z <;> exact hg

omit [DecidableEq A₁] in
theorem sign_signingGood (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (hy : y ≠ 0)
    (m : Message) : StateT.PreservesInv (sign P x₁ y m) (SigningGood P y) := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  · rename_i hm
    apply StateT.preservesInv_bind _ _ (SigningGood P y) (privateSample_inv _ _)
    intro e
    apply StateT.preservesInv_bind _ _ (SigningGood P y) (privateSample_inv _ _)
    intro s₂
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ (SigningGood P y)
        (modify_inv (SigningGood P y) (fun s => { s with badSim := true }) (fun _ hs => hs))
      intro _
      exact StateT.preservesInv_pure _ _
    · rename_i hr
      exact signTail_signingGood P x₁ y hy m (Classical.not_not.mp hm) e _ hr s₂

theorem main_signingGood (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (hy : y ≠ 0) (out : Output A₂) (h : out ∈ support (main P adv y)) :
    SigningGood P y out.state := by
  rw [main] at h
  obtain ⟨x₁, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨result, hresult, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨last, hlast, hout⟩ := mem_support_bind_peel _ _ h
  rw [support_pure, Set.mem_singleton_iff] at hout
  subst out
  have hi := simulateQ_run_preservesInv _ (SigningGood P y)
    ((base_signingGood P y true).add (fun m => sign_signingGood P x₁ y hy m))
    (adv.main (x₁.val • P.first.generator, y) x₁.val) {} (signingGood_empty P y) result hresult
  exact simulateQ_run_preservesInv _ (SigningGood P y) (base_signingGood P y false) _ _ hi last hlast

end DualCurveSecurity.SecondReduction
