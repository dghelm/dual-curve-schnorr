module

public import DualCurveSecurity.First.FullDomination
public import DualCurveSecurity.HonestROM

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec

-- These projections and the generic adaptive projection theorem do not depend
-- on which inner oracle is monitored.
export Managed (LogState logCache logBase mapped_run)

theorem first_signed (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerFirst b).run s)) : z.2.signed = s.signed := by
  cases hc : s.first.lookup b with
  | some h =>
    rw [answerFirst_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | none =>
    have he : (answerFirst b).run s = (do
        let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        (fun _ => (h, recordFirst s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    rfl

theorem second_signed (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerSecond b).run s)) : z.2.signed = s.signed := by
  cases hc : s.second.lookup b with
  | some h =>
    have he : (answerSecond b).run s = pure (h, s) := by simp [answerSecond, StateT.run_bind, hc]
    rw [he, mem_support_pure_iff] at hz
    subst z
    rfl
  | none =>
    have he : (answerSecond b).run s =
        (fun h => (h, { s with second := s.second.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl

theorem combine_signed (a : Bool) (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerCombine a b).run s)) : z.2.signed = s.signed := by
  cases hc : s.combine.lookup b with
  | some pair =>
    rw [answerCombine_hit a s b pair.1 pair.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | none =>
    cases a <;> simp [answerCombine, StateT.run_bind, hc, observe, privateSample] at hz
    all_goals
      obtain ⟨_, _, _, _, rfl⟩ := hz
      rfl

theorem base_signed (a : Bool) (q : Base.Domain) (s : State) (z : Base.Range q × State)
    (hz : z ∈ support ((baseImpl a q).run s)) : z.2.signed = s.signed := by
  rcases q with q | (b | (b | b))
  · have he : (baseImpl a (.inl q)).run s =
        (fun v => (v, s)) <$> (HasQuery.query (spec := FocusSpec) (.inl q)) := by
      simp [baseImpl]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  · exact first_signed b s z hz
  · exact second_signed b s z hz
  · exact combine_signed a b s z hz

theorem log_base_projection (a : Bool) (q : Base.Domain) (s : State) :
    Prod.map id logCache <$> (erasedBase a q).run s = (logBase q).run (logCache s) := by
  have hf : Prod.map id logCache <$> (erasedBase a q).run s =
      (fun z => (z.1, (cache z.2, s.signed))) <$> (erasedBase a q).run s := by
    simp only [map_eq_bind_pure_comp]
    apply bind_congr_of_forall_mem_support
    intro z hz
    have hs := base_signed a q s z (support_simulateQ_subset FirstReduction.primitiveImpl _ hz)
    simp only [Function.comp_def, Prod.map, logCache, hs, id_eq]
  rw [hf]
  have h := congrArg (fun p => (fun z : Base.Range q × HashSpec.QueryCache =>
    (z.1, (z.2, s.signed))) <$> p) (base_projection a q s)
  simpa only [Functor.map_map, Function.comp_def, Prod.map, id_eq, logBase, logCache, StateT.run_mk] using h

end DualCurveSecurity.FirstManaged

namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁]

def standardAfter (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message)
    (k₂ : Nonzero F₂) (k₁ : Nonzero F₁) (h₂ h₁ : Challenge) : Run Envelope := do
  let e ← answerCombine false (P.combineForFirst
    (x₂.val • P.second.generator) (x₁ • P.first.generator) h₂ h₁)
  modify fun s => { s with signed := m :: s.signed }
  pure (some (Suite.envelopeForFirst (k₂.val + RealEnvelope.reduce₂ e * x₂.val) (k₁.val + RealEnvelope.reduce₁ e * x₁) (e)))

theorem averaged_after_projection (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁)
    (m : Message) (k₂ : Nonzero F₂) (k₁ : Nonzero F₁) (h₂ h₁ : Challenge) (s : State) :
    (do let e ← $ᵗ Challenge
        Prod.map id logCache <$> simulateQ primitiveImpl
          ((honestAfterFirst P x₂ x₁ m e k₂ k₁ h₂ h₁).run s)) =ᵈ
      Prod.map id logCache <$> simulateQ primitiveImpl
        ((standardAfter P x₂ x₁ m k₂ k₁ h₂ h₁).run s) := by
  let input := P.combineForFirst
    (x₂.val • P.second.generator) (x₁ • P.first.generator) h₂ h₁
  cases hc : s.combine.lookup input with
  | none =>
    have hcache (e : Challenge) : cache
        { recordCombine s input with
          combine := s.combine.insert input (e, .signing)
          programmed := (input, m) :: s.programmed
          signed := m :: s.signed } =
        (cache s).cacheQuery (.inr (.inr input)) e :=
      cache_combine s input e .signing s.focusCount
    have hcache' (e : Challenge) : cache
        { recordCombine s input with
          combine := s.combine.insert input (e, .verification)
          signed := m :: s.signed } = (cache s).cacheQuery (.inr (.inr input)) e :=
      cache_combine s input e .verification s.focusCount
    simp [honestAfterFirst, standardAfter, program, answerCombine, StateT.run_bind, hc, input,
      privateSample, observe, Functor.map_map, logCache]
    let : MeasurableSpace (Envelope × LogState) := ⊤
    apply EvalDistEq.of_evalDist_eq
    apply congrArg evalDist
    congr 1
    funext e
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact (hcache e).trans (hcache' e).symm
      · rfl
  | some entry =>
    have he : ∀ e, (honestAfterFirst P x₂ x₁ m e k₂ k₁ h₂ h₁).run s =
        (standardAfter P x₂ x₁ m k₂ k₁ h₂ h₁).run s := by
      intro e
      simp [honestAfterFirst, standardAfter, StateT.run_bind, hc, input]
    simp only [he]
    exact OracleComp.EvalDistEq.bind_const _ _

end DualCurveSecurity.FirstReduction
