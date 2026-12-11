module

public import Scheme.Toy
import Mathlib.Tactic.Primality

/-!
# Primality of the two SPEC scalar orders

Each Lucas witness supplies a primitive root and the distinct prime divisors of the
predecessor. Mathlib recovers the multiplicities, checks their product and modular powers,
and recursively proves the listed factors prime. The lists use factor hints from HOL Light's
`PRIME_N256K1` and `PRIME_N521` (revision `709290c7`).

Open the `DualCurveSecurity.OrderPrimality` scope to use these proofs as `Fact` instances.
-/

public section

namespace DualCurveSecurity.OrderPrimality

open DCS

/-- The secp256k1 scalar order defined in the core is prime. -/
theorem prime_n₁ : Nat.Prime RealEnvelope.n₁ := by
  unfold RealEnvelope.n₁
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 149, 631, 107361793816595537,
      174723607534414371449, 341948486974166000522343609283189] },
    .lucas { root := 2, primeFactors := [2, 3, 109, 29047611873442575647497758179] },
    .lucas { root := 2, primeFactors := [2, 293, 305873, 545358713, 297159362677] },
    .lucas { root := 3, primeFactors := [2, 17, 59, 4051, 120233, 44706919] },
    .lucas { root := 3, primeFactors := [2, 16699, 85831, 4681609] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 461, 1627771] },
    .lucas { root := 5, primeFactors := [2, 41, 59, 28181] },
    .lucas { root := 6, primeFactors := [2, 3, 797, 9349] },
    .lucas { root := 23, primeFactors := [2, 3, 97, 2011] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 29, 1871] },
    .lucas { root := 3, primeFactors := [2, 7, 2731] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 113] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 2861] },
    .lucas { root := 2, primeFactors := [2, 5, 1409] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 23] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 41] },
    .lucas { root := 10, primeFactors := [2, 3, 5] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 67] },
    .lucas { root := 14, primeFactors := [2, 5, 11, 17] },
    .lucas { root := 3, primeFactors := [2, 11] }])

/-- The P-521 scalar order defined in the core is prime. -/
theorem prime_n₂ : Nat.Prime RealEnvelope.n₂ := by
  unfold RealEnvelope.n₂
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 7, 11, 1283, 1458105463, 1647781915921980690468599,
      3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 31, 161969,
      3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511] },
    .lucas { root := 19, primeFactors := [2, 5, 19, 263, 5449, 15601, 370471,
      144471089338257942164514676806340723,
      15994076126984618329123851002118749004583184815459808099] },
    .lucas { root := 2, primeFactors := [2, 10577321, 101785224689,
      7427946019382605513260578233234962521] },
    .lucas { root := 3, primeFactors := [2, 5, 43800962361397, 4239602065187190872179] },
    .lucas { root := 11, primeFactors := [2, 3, 11, 109, 14461, 133279, 3473195323567808068309] },
    .lucas { root := 13, primeFactors := [2, 17, 547, 88599952463812275001] },
    .lucas { root := 2, primeFactors := [2, 3, 61, 193, 60018716061994831] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 19, 59, 9227, 65677, 10924559] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 19, 281, 1187, 186406729] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 7, 19, 777241, 19353437] },
    .lucas { root := 6, primeFactors := [2, 3, 41, 10861, 8196883] },
    .lucas { root := 3, primeFactors := [2, 7, 131, 6937379] },
    .lucas { root := 3, primeFactors := [2, 3, 11, 311, 877] },
    .lucas { root := 7, primeFactors := [2, 3, 61, 157, 811] },
    .lucas { root := 2, primeFactors := [2, 277, 17467] },
    .lucas { root := 7, primeFactors := [2, 59, 92581] },
    .lucas { root := 17, primeFactors := [2, 5, 13, 20341] },
    .lucas { root := 2, primeFactors := [2, 3, 79, 17293] },
    .lucas { root := 2, primeFactors := [2, 7, 495527] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 17, 127] },
    .lucas { root := 5, primeFactors := [2, 41, 6043] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 53, 233] },
    .lucas { root := 3, primeFactors := [2, 53, 191] },
    .lucas { root := 3, primeFactors := [2, 3, 97, 229] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 1543] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 421] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 113] },
    .lucas { root := 3, primeFactors := [2, 3, 41, 71] },
    .lucas { root := 7, primeFactors := [2, 3, 11, 131] },
    .lucas { root := 23, primeFactors := [2, 3, 5, 13] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 241] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 181] },
    .lucas { root := 2, primeFactors := [2, 7, 659] },
    .lucas { root := 5, primeFactors := [2, 3, 19, 53] },
    .lucas { root := 7, primeFactors := [2, 3, 227] },
    .lucas { root := 5, primeFactors := [2, 3, 257] },
    .lucas { root := 2, primeFactors := [2, 641] },
    .lucas { root := 2, primeFactors := [2, 593] }])

scoped instance factPrimeN₁ : Fact (Nat.Prime RealEnvelope.n₁) := ⟨prime_n₁⟩
scoped instance factPrimeN₂ : Fact (Nat.Prime RealEnvelope.n₂) := ⟨prime_n₂⟩

end DualCurveSecurity.OrderPrimality
