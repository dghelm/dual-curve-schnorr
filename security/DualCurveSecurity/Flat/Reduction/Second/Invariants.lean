module

public import DualCurveSecurity.Flat.Reduction.Second.Source
public import DualCurveSecurity.Flat.Reduction.Invariants

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable {Inv : State → Prop}

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem signTail_protocol (I : SignRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁)
    (y : A₂) (m : Message) (e : Challenge) (r : A₂) (response : F₂) :
    StateT.PreservesInv (signTail P x y m e r response) Inv := by
  unfold signTail
  apply StateT.preservesInv_bind _ _ Inv (Source.Reduction.privateSample_preservesInv Inv _)
  intro k
  exact I.program _ _ _ _

omit [DecidableEq A₁] in
theorem sign_protocol (I : SignRules Inv) (P : Parameters A₁ A₂) (x : Nonzero F₁)
    (y : A₂) (m : Message) : StateT.PreservesInv (sign P x y m) Inv := by
  unfold sign
  split
  · exact I.reply m none
  · split
    · exact I.fail m
    · apply StateT.preservesInv_bind _ _ Inv (Source.Reduction.privateSample_preservesInv Inv _)
      intro e
      apply StateT.preservesInv_bind _ _ Inv (Source.Reduction.privateSample_preservesInv Inv _)
      intro response
      dsimp only
      split
      · exact I.fail m
      · exact signTail_protocol I P x y m e _ response

end DualCurveSecurity.Flat.Reduction.Second
