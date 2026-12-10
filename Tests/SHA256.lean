module

public meta import Scheme.SHA256
public import Scheme.SHA256

@[expose] public section

namespace DCS.Tests
/-- Literal hex parser for test fixtures only. -/
def hex (s : String) : Bytes :=
  let cs := s.toList.toArray
  (List.range (cs.size / 2)).map fun i =>
    let nibble := fun c : Char => if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    ⟨(16 * nibble cs[2*i]! + nibble cs[2*i+1]!) % 256, Nat.mod_lt _ (by decide)⟩

-- FIPS 180-4 SHA-256 examples: empty, abc, and the 448-bit two-block case.
#guard (SHA256.digest []).bytes = hex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard (SHA256.digest (ascii "abc")).bytes = hex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard (SHA256.digest (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")).bytes =
  hex "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
end DCS.Tests
