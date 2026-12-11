module

public import DualCurveSecurity.Source.Reduction.Second.Source
public import DualCurveSecurity.Source.Reduction.CacheShape

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable {Inv : State → Prop}

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_protocol (I : ProtocolRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁)
    (y : A₂) (m : Message) (e : Challenge) (r : A₂) (response : F₂) :
    StateT.PreservesInv (signTail P x y m e r response) Inv := by
  unfold signTail
  apply StateT.preservesInv_bind _ _ Inv (privateSample_preservesInv Inv _)
  intro k
  apply StateT.preservesInv_get_bind
  intro before _
  split
  · exact I.fail m
  · apply StateT.preservesInv_bind _ _ _ (I.hash _ _ _)
    intro h
    apply StateT.preservesInv_bind _ _ _ (I.hash _ _ _)
    intro h'
    exact I.program _ _

omit [DecidableEq A₁] in
theorem sign_protocol (I : ProtocolRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁)
    (y : A₂) (m : Message) : StateT.PreservesInv (sign P x y m) Inv := by
  unfold sign
  split
  · exact I.reply m none
  · split
    · exact I.fail m
    · apply StateT.preservesInv_bind _ _ Inv (privateSample_preservesInv Inv _)
      intro e
      apply StateT.preservesInv_bind _ _ Inv (privateSample_preservesInv Inv _)
      intro response
      dsimp only
      split
      · exact I.fail m
      · exact signTail_protocol I P x y m e _ response

omit [DecidableEq A₁] in
theorem handler_protocol (I : ProtocolRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (handler P x y) Inv :=
  (I.base .second true).add (fun m => sign_protocol I P x y m)

theorem main_protocol (I : ProtocolRules Inv) (hzero : Inv {}) (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) : Inv out.state := by
  rw [main] at hout
  obtain ⟨x, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, hr, hout⟩ := mem_support_bind_peel _ _ hout
  rw [finish] at hout
  obtain ⟨v, hv, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  have hi := simulateQ_run_preservesInv _ Inv (handler_protocol I P x y) _ {} hzero r hr
  exact simulateQ_run_preservesInv _ Inv (I.base .second false) _ _ hi v hv

theorem main_noInner64 (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) : NoInner64 out.state :=
  main_protocol noInner64Rules noInner64_empty P adv y out hout

end DualCurveSecurity.Source.Reduction.Second
