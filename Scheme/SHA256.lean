module

public import Scheme.Codec

@[expose] public section

/-! Executable SHA-256 following FIPS 180-4 §5–6. Known-answer tests are in
Tests/SHA256.lean. This is not a formal refinement proof of FIPS 180-4. -/
namespace DCS.SHA256

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
def big0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def big1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def small0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def small1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)
def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def compress (s : State) (block : Bytes) : State := Id.run do
  let mut w : Array UInt32 := ((List.range 16).map fun i =>
    UInt32.ofNat (intBE ((block.drop (4*i)).take 4))).toArray
  for i in [16:64] do
    w := w.push (small1 w[i-2]! + w[i-7]! + small0 w[i-15]! + w[i-16]!)
  let mut v := s
  for i in [:64] do
    let t₁ := v.h + big1 v.e + ch v.e v.f v.g + constants[i]! + w[i]!
    let t₂ := big0 v.a + maj v.a v.b v.c
    v := ⟨t₁+t₂, v.a, v.b, v.c, v.d+t₁, v.e, v.f, v.g⟩
  return ⟨s.a+v.a, s.b+v.b, s.c+v.c, s.d+v.d,
    s.e+v.e, s.f+v.f, s.g+v.g, s.h+v.h⟩

def pad (bs : Bytes) : Bytes :=
  bs ++ [128] ++ List.replicate ((55 + 64 - bs.length % 64) % 64) 0 ++
    encodeBE 8 (bs.length * 8)

def state (bs : Bytes) : State :=
  let padded := pad bs
  (List.range (padded.length / 64)).foldl
    (fun s i => compress s ((padded.drop (i*64)).take 64)) initial

def digest (bs : Bytes) : Challenge :=
  let s := state bs
  ⟨encodeBE 4 s.a.toNat ++ encodeBE 4 s.b.toNat ++
   encodeBE 4 s.c.toNat ++ encodeBE 4 s.d.toNat ++
   encodeBE 4 s.e.toNat ++ encodeBE 4 s.f.toNat ++
   encodeBE 4 s.g.toNat ++ encodeBE 4 s.h.toNat, by simp⟩
end DCS.SHA256

namespace DCS
/-- UTF-8 conversion; all protocol tags/SIDs are ASCII literals. -/
def ascii (s : String) : Bytes := s.toUTF8.data.toList.map fun b => ⟨b.toNat, b.toNat_lt⟩

def taggedHash (hash : Hash) (tag payload : Bytes) : Challenge :=
  let t := (hash tag).bytes
  hash (t ++ t ++ payload)

/-- Length preconditions enforced by checked signing and verification. -/
def messageBlock (ctx msg : Bytes) : Bytes :=
  encodeBE 4 ctx.length ++ ctx ++ encodeBE 8 msg.length ++ msg

def transcriptHash {A₁ A₂ : Type} (hash : Hash) (sid : Bytes)
    (ser₁ : A₁ → Bytes) (ser₂ : A₂ → Bytes)
    (r₁ : A₁) (r₂ : A₂) (p₁ : A₁) (p₂ : A₂) (ctx msg : Bytes) : Challenge :=
  let m := messageBlock ctx msg
  let h₁ := taggedHash hash (sid ++ ascii "/inner1") (ser₁ r₁ ++ ser₁ p₁ ++ m)
  let h₂ := taggedHash hash (sid ++ ascii "/inner2") (ser₂ r₂ ++ ser₂ p₂ ++ m)
  taggedHash hash (sid ++ ascii "/combine") (ser₁ p₁ ++ ser₂ p₂ ++ h₁.bytes ++ h₂.bytes)
end DCS
