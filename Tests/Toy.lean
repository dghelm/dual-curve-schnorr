module

public import Scheme.Toy
public meta import Scheme.Toy
public import Tests.SHA256
public meta import Tests.SHA256

@[expose] public section
namespace DCS.Tests

def zeroChallenge : Challenge := ⟨List.replicate 32 0, by simp⟩
def p₁ : Toy.F₁ := 7 * 3
def p₂ : Toy.F₂ := 13 * 5

def fixture : Signature Toy.F₁ Toy.F₂ := Toy.signAlgebraic 7 11 13 17 (ascii "ctx") (ascii "message")
def envelope : Bytes := encodeSignature Toy.codec₁ Toy.codec₂ fixture

def decodeToy (bs : Bytes) := decodeSignature Toy.codec₁ Toy.codec₂ bs

def zeros : Bytes := List.replicate 38 0
#guard envelope.length = 38
#guard Toy.verify p₁ p₂ (ascii "ctx") (ascii "message") envelope = .ok ()
#guard Toy.sign 7 11 13 17 (ascii "ctx") (ascii "message") |>.isSome
#guard (Toy.sign 0 11 13 17 [] []).isNone
#guard (Toy.sign 7 0 13 17 [] []).isNone
#guard (Toy.sign 7 11 0 17 [] []).isNone
#guard (Toy.sign 7 11 13 0 [] []).isNone
#guard Toy.verify p₁ p₂ [] [] (envelope.take 37) = .error .badLength
#guard Toy.verify p₁ p₂ [] [] (envelope ++ [0]) = .error .badLength
#guard Toy.verify p₁ p₂ [] [] (encodeBE 2 65521 ++ List.replicate 36 0) = .error (.scalarOutOfRange 1)
#guard Toy.verify p₁ p₂ [] [] (encodeBE 2 0 ++ encodeBE 4 4294967291 ++ List.replicate 32 0) =
  .error (.scalarOutOfRange 2)
#guard Toy.verify 0 p₂ [] [] zeros = .error (.badPublicKey 1)
#guard Toy.verify p₁ 0 [] [] zeros = .error (.badPublicKey 2)
#guard Toy.verify p₁ p₂ [] [] zeros = .error (.nonceIdentity 1)
#guard Toy.verify p₁ p₂ [] [] (encodeBE 2 1 ++ List.replicate 36 0) = .error (.nonceIdentity 2)
#guard Toy.verify p₁ p₂ [] [] (encodeBE 2 1 ++ encodeBE 4 1 ++ List.replicate 32 0) = .error .challengeMismatch
#guard Toy.verify p₁ p₂ (ascii "ctx") (ascii "wrong") envelope = .error .challengeMismatch
#guard Toy.verify p₁ p₂ (ascii "wrong") (ascii "message") envelope = .error .challengeMismatch
#guard Toy.verify (p₁+1) p₂ (ascii "ctx") (ascii "message") envelope = .error .challengeMismatch
#guard Toy.verify p₁ (p₂+1) (ascii "ctx") (ascii "message") envelope = .error .challengeMismatch
#guard Toy.verify 65 21 (ascii "ctx") (ascii "message") envelope = .error .challengeMismatch
-- Canonical boundary responses decode successfully; this says nothing about hash acceptance.
#guard match decodeToy (encodeBE 2 65520 ++ encodeBE 4 4294967290 ++ zeroChallenge.bytes) with
  | .ok s => s.s₁.val = 65520 ∧ s.s₂.val = 4294967290
  | .error _ => False
-- Substitute a response component from an independently nonced signature.
def other := Toy.signAlgebraic 7 19 13 23 (ascii "ctx") (ascii "message")
#guard Toy.verify p₁ p₂ (ascii "ctx") (ascii "message")
  (encodeSignature Toy.codec₁ Toy.codec₂ {fixture with s₁ := other.s₁}) = .error .challengeMismatch
#guard Toy.verify p₁ p₂ (ascii "ctx") (ascii "message")
  (encodeSignature Toy.codec₁ Toy.codec₂ {fixture with challenge := zeroChallenge}) = .error .challengeMismatch
end DCS.Tests

namespace DCS.Tests
/-- Same toy groups and envelope, altered suite domain: this specifically exercises
SID binding rather than relying on the real/toy envelope-width difference. -/
def wrongSuite : Construction Toy.F₁ Toy.F₂ Toy.F₁ Toy.F₂ :=
  { Toy.construction with
    transcript := transcriptHash SHA256.digest (ascii "DCS/v0/WRONG/SHA-256")
      Toy.codec₁.encode Toy.codec₂.encode }
#guard verifyBytes wrongSuite Toy.codec₁ Toy.codec₂ p₁ p₂ (ascii "ctx") (ascii "message") envelope =
  .error .challengeMismatch
end DCS.Tests
