module

public import DualCurveSecurity.Source.Reduction.Second.Source
public import DualCurveSecurity.Source.Reduction.VerificationOrigin

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable {Inv : State → Prop}

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_adversary_invariant (I : AdversaryRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁)
    (y : A₂) (m : Message) (e : Challenge) (r : A₂) (response : F₂) :
    StateT.PreservesInv (signTail P x y m e r response) Inv := by
  unfold signTail
  apply StateT.preservesInv_bind _ _ Inv (privateSample_preservesInv Inv _)
  intro k
  apply StateT.preservesInv_get_bind
  intro before _
  split
  · exact I.fail m
  · apply StateT.preservesInv_bind _ _ _ (I.hash _ _)
    intro h
    apply StateT.preservesInv_bind _ _ _ (I.hash _ _)
    intro h'
    exact I.program _ _

omit [DecidableEq A₁] in
theorem sign_adversary_invariant (I : AdversaryRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁)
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
      · exact signTail_adversary_invariant I P x y m e _ response

omit [DecidableEq A₁] in
theorem handler_adversary_invariant (I : AdversaryRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (handler P x y) Inv :=
  (I.base .second).add (fun m => sign_adversary_invariant I P x y m)


end DualCurveSecurity.Source.Reduction.Second
