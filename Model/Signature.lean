module

public import Model.Group
public import Model.Hash

@[expose] public section

namespace DCS
structure Signature (F₁ F₂ : Type) where
  s₁ : F₁
  s₂ : F₂
  challenge : Challenge
  deriving DecidableEq

inductive Reject where
  | badLength | scalarOutOfRange (component : Nat)
  | badPublicKey (component : Nat) | badInputLength
  | nonceIdentity (component : Nat) | challengeMismatch
  deriving DecidableEq, Repr

abbrev Verdict := Except Reject Unit
end DCS
