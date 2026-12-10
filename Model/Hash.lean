module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace DCS
abbrev Byte := Fin 256
abbrev Bytes := List Byte
/-- A raw 256-bit string, rather than a scalar residue. -/
structure Challenge where
  bytes : Bytes
  width : bytes.length = 32
  deriving DecidableEq

def intLE : Bytes → Nat
  | [] => 0
  | b :: bs => b.val + 256 * intLE bs

def intBE (bs : Bytes) : Nat := intLE bs.reverse

def Challenge.value (e : Challenge) : Nat := intBE e.bytes

/-- Arbitrary deterministic hash interface; no collision or security assumption. -/
abbrev Hash := Bytes → Challenge
end DCS
