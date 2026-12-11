module

public import DualCurveSecurity.First.HonestSigner
public import DualCurveSecurity.First.ManagedInvariant

@[expose] public section
namespace DualCurveSecurity.FirstManaged
open DCS OracleComp OracleSpec

theorem second_fault (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerSecond b).run s)) : z.2.badSim = s.badSim := by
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

theorem first_fault (b : Bytes) (s : State) (z : Challenge × State)
    (hz : z ∈ support ((answerFirst b).run s)) : z.2.badSim = s.badSim := by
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

end DualCurveSecurity.FirstManaged

namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged
set_option linter.concreteInstances false
variable [Fact (Nat.Prime RealEnvelope.n₂)] [Fact (Nat.Prime RealEnvelope.n₁)]
variable {A₂ A₁ : Type} [AddCommGroup A₂] [AddCommGroup A₁]
  [Module F₂ A₂] [Module F₁ A₁]

theorem afterFirst_fault_sticky (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (k₂ : Nonzero F₂) (s₁ : F₁) (old : Bool) (h₂ h₁ : Challenge) :
    StateT.PreservesInv (afterFirst P x₂ y m e k₂ s₁ old h₂ h₁) (fun s => s.badSim = true) := by
  unfold afterFirst
  split
  · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
      (modify_inv (fun s : State => s.badSim = true) (fun s => { s with badSim := true }) (fun _ _ => rfl))
    intro _
    exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (program_fault_sticky _ _ _)
    intro ok
    split <;> exact StateT.preservesInv_pure _ _

theorem tail_fault_sticky (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (m : Message)
    (e : Challenge) (r₁ : A₁) (s₁ : F₁) :
    StateT.PreservesInv (signTail P x₂ y m e r₁ s₁) (fun s => s.badSim = true) := by
  unfold signTail
  apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (privateSample_inv (fun s : State => s.badSim = true) _)
  intro k₂
  apply StateT.preservesInv_get_bind (fun s : State => s.badSim = true)
  intro before _
  apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
    (fun s hs z hz => (second_fault _ s z hz).trans hs)
  intro h₂
  apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true)
    (fun s hs z hz => (first_fault _ s z hz).trans hs)
  intro h₁
  exact afterFirst_fault_sticky P x₂ y m e k₂ s₁ _ h₂ h₁

theorem nonzero_sign_fault_sticky (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : F₁) (m : Message) :
    StateT.PreservesInv (nonzeroSign P x₂ x₁ m) (fun s => s.badSim = true) := by
  unfold nonzeroSign
  split
  · exact StateT.preservesInv_pure _ _
  · apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (privateSample_inv (fun s : State => s.badSim = true) _)
    intro e
    apply StateT.preservesInv_bind _ _ (fun s : State => s.badSim = true) (privateSample_inv (fun s : State => s.badSim = true) _)
    intro k₁
    exact tail_fault_sticky P x₂ _ m e _ _

theorem full_sign_fault_sticky [DecidableEq A₁] (P : Suite A₁ A₂) (x₂ : Nonzero F₂)
    (y : A₁) (m : Message) :
    StateT.PreservesInv (sign P x₂ y m) (fun s => s.badSim = true) := by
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
    · exact tail_fault_sticky P x₂ y m e _ response

theorem full_handler_fault_sticky [DecidableEq A₁] (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) :
    QueryImpl.PreservesInv (handler P x₂ y) (fun s => s.badSim = true) :=
  (base_fault true true).add (full_sign_fault_sticky P x₂ y)

end DualCurveSecurity.FirstReduction
