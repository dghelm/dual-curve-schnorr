module

public import DualCurveSecurity.HonestSigner

@[expose] public section
namespace DualCurveSecurity.Managed
open DCS OracleComp OracleSpec

theorem first_fault (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerFirst b).run s)) : z.2.badSim = s.badSim := by
  cases hc : s.first.lookup b with
  | some h =>
    have he : (answerFirst b).run s = pure (h, s) := by simp [answerFirst, StateT.run_bind, hc]
    rw [he, mem_support_pure_iff] at hz
    subst z
    rfl
  | none =>
    have he : (answerFirst b).run s =
        (fun h => (h, { s with first := s.first.insert b h })) <$>
          (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge) := by
      simp [answerFirst, StateT.run_bind, hc, privateSample]
    rw [he, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl

theorem second_fault (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerSecond b).run s)) : z.2.badSim = s.badSim := by
  cases hc : s.second.lookup b with
  | some h =>
    rw [answerSecond_hit s b h hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | none =>
    have he : (answerSecond b).run s = (do
        let h ← (liftM ($ᵗ Challenge) : OracleComp FocusSpec Challenge)
        (fun _ => (h, recordSecond s b h true)) <$> spyQuery (.inner b h)) := by
      simp [answerSecond, StateT.run_bind, hc, privateSample, observe, Functor.map_map]
    rw [he] at hz
    obtain ⟨_, _, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨_, _, rfl⟩ := mem_support_map_peel _ _ hz
    rfl

theorem combine_fault (a : Bool) (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerCombine a b).run s)) : z.2.badSim = s.badSim := by
  cases hc : s.combine.lookup b with
  | some pair =>
    rw [answerCombine_hit a s b pair.1 pair.2 hc, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  | none =>
    cases a <;> simp [answerCombine, StateT.run_bind, hc, observe, privateSample] at hz
    · obtain ⟨_, _, _, _, rfl⟩ := hz
      rfl
    · obtain ⟨_, _, _, _, rfl⟩ := hz
      rfl

theorem base_fault (a : Bool) (v : Bool) :
    QueryImpl.PreservesInv (baseImpl a) (fun s => s.badSim = v) := by
  apply QueryImpl.PreservesInv.add
  · intro q
    exact StateT.preservesInv_monadLift _ _
  · rintro (b | (b | b)) s hs z hz
    · exact (first_fault b s z hz).trans hs
    · exact (second_fault b s z hz).trans hs
    · exact (combine_fault a b s z hz).trans hs

theorem program_fault_sticky (b : Bytes) (h : Challenge) (m : Message) :
    StateT.PreservesInv (program b h m) (fun s => s.badSim = true) := by
  intro s hs z hz
  by_cases hc : (s.combine.lookup b).isSome
  · simp [program, StateT.run_bind, hc] at hz
    subst z
    rfl
  · simp [program, StateT.run_bind, hc, observe] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs

end DualCurveSecurity.Managed

namespace DualCurveSecurity.SecondReduction
open DCS OracleComp OracleSpec Managed
set_option linter.concreteInstances false
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

theorem afterSecond_fault_sticky (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (k₁ : Nonzero F₁) (s₂ : F₂) (old : Bool) (h₁ h₂ : Challenge) :
    StateT.PreservesInv (afterSecond P x₁ y m e k₁ s₂ old h₁ h₂) (fun s => s.badSim = true) := by
  unfold afterSecond
  split
  · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
      (modify_inv (fun s : State => s.badSim = true) (fun s => { s with badSim := true }) (fun _ _ => rfl))
    intro _
    exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (program_fault_sticky _ _ _)
    intro ok
    split <;> exact StateT.preservesInv_pure _ _

theorem tail_fault_sticky (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message)
    (e : Challenge) (r₂ : A₂) (s₂ : F₂) :
    StateT.PreservesInv (signTail P x₁ y m e r₂ s₂) (fun s => s.badSim = true) := by
  unfold signTail
  apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (privateSample_inv (fun s : State => s.badSim = true) _)
  intro k₁
  apply StateT.preservesInv_get_bind (fun s : State => s.badSim = true)
  intro before _
  apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
    (fun s hs z hz => (first_fault _ s z hz).trans hs)
  intro h₁
  apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
    (fun s hs z hz => (second_fault _ s z hz).trans hs)
  intro h₂
  exact afterSecond_fault_sticky P x₁ y m e k₁ s₂ _ h₁ h₂

theorem nonzero_sign_fault_sticky (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) (m : Message) :
    StateT.PreservesInv (nonzeroSign P x₁ x₂ m) (fun s => s.badSim = true) := by
  unfold nonzeroSign
  split
  · exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (privateSample_inv (fun s : State => s.badSim = true) _)
    intro e
    apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (privateSample_inv (fun s : State => s.badSim = true) _)
    intro k₂
    exact tail_fault_sticky P x₁ _ m e _ _

theorem nonzero_handler_fault_sticky (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (x₂ : F₂) :
    QueryImpl.PreservesInv (nonzeroRawHandler P x₁ x₂) (fun s => s.badSim = true) :=
  (base_fault true true).add (nonzero_sign_fault_sticky P x₁ x₂)

theorem full_sign_fault_sticky [DecidableEq A₂] (P : Suite A₁ A₂) (x₁ : Nonzero F₁)
    (y : A₂) (m : Message) :
    StateT.PreservesInv (sign P x₁ y m) (fun s => s.badSim = true) := by
  unfold sign
  split
  · exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
      (privateSample_inv (fun s : State => s.badSim = true) _)
    intro e
    apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
      (privateSample_inv (fun s : State => s.badSim = true) _)
    intro response
    dsimp only
    split
    · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
        (modify_inv (fun s : State => s.badSim = true)
          (fun s => { s with badSim := true }) (fun _ _ => rfl))
      intro _
      exact StateT.preservesInv_pure _ _
    · exact tail_fault_sticky P x₁ y m e _ response

theorem full_handler_fault_sticky [DecidableEq A₂] (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (handler P x₁ y) (fun s => s.badSim = true) :=
  (base_fault true true).add (full_sign_fault_sticky P x₁ y)

end DualCurveSecurity.SecondReduction
