module

public import Scheme.Toy
public meta import Scheme.Toy
public import Tests.SHA256
public meta import Tests.SHA256

@[expose] public section
namespace DCS.Tests
open RealEnvelope

def realZero : Bytes := List.replicate 130 0
#guard realZero.length = 130
#guard decodeSignature codec₁ codec₂ (encodeBE 32 n₁ ++ List.replicate 98 0) =
  .error (.scalarOutOfRange 1)
#guard decodeSignature codec₁ codec₂ (List.replicate 32 0 ++ encodeBE 66 n₂ ++ List.replicate 32 0) =
  .error (.scalarOutOfRange 2)
#guard match decodeSignature codec₁ codec₂
    (encodeBE 32 (n₁-1) ++ encodeBE 66 (n₂-1) ++ List.replicate 32 0) with
  | .ok s => s.s₁.val = n₁-1 ∧ s.s₂.val = n₂-1
  | .error _ => False
#guard decodeSignature codec₁ codec₂ (realZero.take 129) = .error .badLength
#guard decodeSignature codec₁ codec₂ (realZero ++ [0]) = .error .badLength
#guard decodeSignature codec₁ codec₂ (List.replicate 38 0) = .error .badLength
#guard decodeSignature Toy.codec₁ Toy.codec₂ realZero = .error .badLength
#guard (encodeBE 66 (n₂-1)).length = 66
#guard (encodeBE 66 (n₂-1)).head! = 1
#guard (encodeBE 32 n₁) = hex "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141"
#guard (encodeBE 66 n₂) = hex "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409"
end DCS.Tests

namespace DCS.Tests
-- Declared-length boundaries exercise the actual public API predicate, without
-- allocating exabytes. Both suites reject equality at the SHA-256 length limit.
#guard InputLengthsValid 84 0 (2^61 - 85)
#guard ¬ InputLengthsValid 84 0 (2^61 - 84)
#guard InputLengthsValid 210 0 (2^61 - 211)
#guard ¬ InputLengthsValid 210 0 (2^61 - 210)
#guard InputLengthsValid 84 (2^32 - 1) (2^61 - 84 - (2^32 - 1) - 1)
#guard ¬ InputLengthsValid 84 (2^32) 0
#guard ¬ InputLengthsValid 210 (2^32) 0
end DCS.Tests
