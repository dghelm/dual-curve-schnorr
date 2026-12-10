"""SHA-256 known answers (FIPS 180-4 examples) and the SPEC §4.1 tagged hash."""

import hashlib
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dcs  # noqa: E402

# Transcribed from https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf (one- and two-block
# examples) and SHA2_Additional.pdf (SHA-256 test data #1-#10).
NIST = [
    (b"abc", "BA7816BF 8F01CFEA 414140DE 5DAE2223 B00361A3 96177A9C B410FF61 F20015AD"),
    (b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
     "248D6A61 D20638B8 E5C02693 0C3E6039 A33CE459 64FF2167 F6ECEDD4 19DB06C1"),
    (bytes([0xBD]), "68325720 aabd7c82 f30f554b 313d0570 c95accbb 7dc4b5aa e11204c0 8ffe732b"),
    (bytes.fromhex("c98c8e55"), "7abc22c0 ae5af26c e93dbb94 433a0e0b 2e119d01 4f8e7f65 bd56c61c cccd9504"),
    (bytes(55), "02779466 cdec1638 11d07881 5c633f21 90141308 1449002f 24aa3e80 f0b88ef7"),
    (bytes(56), "d4817aa5 497628e7 c77e6b60 6107042b bba31308 88c5f47a 375e6179 be789fbb"),
    (bytes(57), "65a16cb7 861335d5 ace3c607 18b5052e 44660726 da4cd13b b745381b 235a1785"),
    (bytes(64), "f5a5fd42 d16a2030 2798ef6e d309979b 43003d23 20d9f0e8 ea9831a9 2759fb4b"),
    (bytes(1000), "541b3e9d aa09b20b f85fa273 e5cbd3e8 0185aa4e c298e765 db87742b 70138a53"),
    (b"A" * 1000, "c2e68682 3489ced2 017f6059 b8b23931 8b6364f6 dcd835d0 a519105a 1eadd6e4"),
    (b"U" * 1005, "f4d62dde c0f3dd90 ea1380fa 16a5ff8d c4c54b21 740650f2 4afc4120 903552b0"),
    (bytes(1000000), "d29751f2 649b32ff 572b5e0a 9f541ea6 60a50f94 ff0beedf b0b692b9 24cc8025"),
]

# FIPS 180-4 one-million-'a' example (also in FIPS 180-2 Appendix B.3).
MILLION_A = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"


def norm(h):
    return "".join(h.split()).lower()


class TestSha256(unittest.TestCase):
    def test_nist_examples(self):
        for msg, digest in NIST:
            with self.subTest(n=len(msg)):
                self.assertEqual(dcs.sha256(msg).hex(), norm(digest))

    def test_million_a(self):
        self.assertEqual(dcs.sha256(b"a" * 1000000).hex(), MILLION_A)

    def test_incremental_matches_oneshot(self):
        h = hashlib.sha256()
        for _ in range(1000):
            h.update(b"a" * 1000)
        self.assertEqual(h.hexdigest(), MILLION_A)


class TestTaggedHash(unittest.TestCase):
    def test_definition(self):
        tag, x = b"DCS/v0/test", b"payload"
        t = hashlib.sha256(tag).digest()
        self.assertEqual(dcs.tagged_hash(tag, x), hashlib.sha256(t + t + x).digest())

    def test_bip340_challenge_tag_shape(self):
        # BIP340 uses the same construction; its vectors are checked in test_curves.
        self.assertEqual(len(dcs.tagged_hash(b"BIP0340/challenge", b"")), 32)

    def test_suite_tags_distinct(self):
        tags = [s.tag1 for s in dcs.SUITES.values()] + [s.tag2 for s in dcs.SUITES.values()] + \
               [s.tagc for s in dcs.SUITES.values()]
        self.assertEqual(len(set(tags)), 6)
        self.assertEqual(len({dcs.sha256(t) for t in tags}), 6)

    def test_sids_match_spec(self):
        self.assertEqual(dcs.REAL.sid, b"DCS/v0/secp256k1+P-521/SHA-256")
        self.assertEqual(dcs.TOY.sid, b"DCS/v0/TOY-65521+4294967291/SHA-256")


if __name__ == "__main__":
    unittest.main()
