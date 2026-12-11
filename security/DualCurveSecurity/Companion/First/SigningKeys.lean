module

public import DualCurveSecurity.Companion.SigningKeys
public import DualCurveSecurity.Companion.Second.SigningKeys
public import DualCurveSecurity.Companion.First.Session

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Companion
open DCS OracleComp OracleSpec FirstManaged

theorem SigningKeys.record_first {allowed : Bytes → Prop} {s : State}
    (hs : SigningKeys allowed s) (b : Bytes) (h : Challenge) (fresh : Bool) :
    SigningKeys allowed (recordFirst s b h fresh) := hs

theorem SigningKeys.program_preserves_first {allowed : Bytes → Prop} {s : State}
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
      rw [DualCurveSecurity.Managed.Table.lookup_insert_ne s.combine input other (e, .signing) hj] at hlookup
      exact hs other reply hlookup

end DualCurveSecurity.Companion

namespace DualCurveSecurity.Companion.First
open DCS OracleComp OracleSpec FirstManaged
open DualCurveSecurity.FirstReduction
open DualCurveSecurity.Companion.Second (HonestInput)
theorem answerSecond_signingKeys (allowed : Bytes → Prop) (b : Bytes) :
    StateT.PreservesInv (answerSecond b) (SigningKeys allowed) := by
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
    exact hs

theorem answerFirst_signingKeys (allowed : Bytes → Prop) (b : Bytes) :
    StateT.PreservesInv (answerFirst b) (SigningKeys allowed) := by
  intro s hs z hz
  cases hc : s.first.lookup b with
  | some h =>
    rw [answerFirst_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs.record_first b h false
  | none =>
    have he : (answerFirst b).run s = (do
        let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        (fun _ => (h, recordFirst s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨h, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    exact hs.record_first b h true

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


variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁] [DecidableEq A₂] [DecidableEq A₁]

omit [DecidableEq A₂] [DecidableEq A₁] in
theorem signTail_signingKeys (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (m : Message) (e : Challenge) (r₁ : A₁) (s₁ : F₁) :
    StateT.PreservesInv (signTail P x₂ y m e r₁ s₁) (SigningKeys (HonestInput P (y, x₂.val • P.second.generator))) := by
  intro s hs z hz
  have he : (signTail P x₂ y m e r₁ s₁).run s = (do
      let k₂ ← (liftM (Sampling.directNonzero RealEnvelope.n₂ (by decide)) :
        OracleComp FocusSpec (Nonzero F₂))
      let z₁ ← (answerSecond (innerInput P.encoding₂ (k₂.val • P.second.generator)
        (x₂.val • P.second.generator) m)).run s
      let z₂ ← (answerFirst (innerInput P.encoding₁ r₁ y m)).run z₁.2
      (afterFirst P x₂ y m e k₂ s₁ (s.first.lookup (innerInput P.encoding₁ r₁ y m)).isSome
        z₁.1 z₂.1).run z₂.2) := by
    simp [signTail, StateT.run_bind, privateSample]
  rw [he] at hz
  obtain ⟨k₂, _, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₁, hz₁, hz⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨z₂, hz₂, hz⟩ := mem_support_bind_peel _ _ hz
  have hs₂ := answerSecond_signingKeys _ _ s hs z₁ hz₁
  have hs₁ := answerFirst_signingKeys _ _ z₁.2 hs₂ z₂ hz₂
  unfold afterFirst at hz
  split at hz
  · simp at hz
    subst z
    exact hs₁
  · rw [StateT.run_bind] at hz
    obtain ⟨z₃, hz₃, hz⟩ := mem_support_bind_peel _ _ hz
    have hg := hs₁.program_preserves_first (P.combineForFirst
      (x₂.val • P.second.generator) y z₁.1 z₂.1) e m ⟨z₂.1, z₁.1, rfl⟩ z₃ hz₃
    split at hz <;> simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz <;>
      subst z <;> exact hg

omit [DecidableEq A₂] in
theorem sign_signingKeys (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁)
    (m : Message) : StateT.PreservesInv (sign P x₂ y m) (SigningKeys (HonestInput P (y, x₂.val • P.second.generator))) := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  ·
    apply StateT.preservesInv_bind _ _ (SigningKeys (HonestInput P (y, x₂.val • P.second.generator))) (privateSample_inv _ _)
    intro e
    apply StateT.preservesInv_bind _ _ (SigningKeys (HonestInput P (y, x₂.val • P.second.generator))) (privateSample_inv _ _)
    intro s₁
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ (SigningKeys (HonestInput P (y, x₂.val • P.second.generator)))
        (modify_inv (SigningKeys (HonestInput P (y, x₂.val • P.second.generator))) (fun s => { s with badSim := true }) (fun _ hs => hs))
      intro _
      exact StateT.preservesInv_pure _ _
    ·
      exact signTail_signingKeys P x₂ y m e _ s₁

omit [DecidableEq A₂] in
theorem session_signingKeys (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) :
    QueryImpl.PreservesInv (sessionImpl P x₂ y)
      (SigningKeys (HonestInput P (y, x₂.val • P.second.generator))) :=
  ((base_signingKeys _ true).add (fun m => sign_signingKeys P x₂ y m)).add
    (base_signingKeys _ false)

end DualCurveSecurity.Companion.First
