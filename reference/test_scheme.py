"""SPEC v0.1 sign/verify behavior, transcript layout and challenge interpretation."""

import os
import random
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dcs  # noqa: E402

N1R, N2R = dcs.SECP256K1.n, dcs.P521.n


class TestLayout(unittest.TestCase):
    def test_widths(self):
        self.assertEqual(dcs.REAL.sig_len, 130)
        self.assertEqual(dcs.TOY.sig_len, 38)
        self.assertEqual((dcs.SECP256K1.point_width, dcs.P521.point_width), (33, 67))
        self.assertEqual((dcs.TOY1.point_width, dcs.TOY2.point_width), (2, 4))

    def test_message_block(self):
        self.assertEqual(dcs.message_block(b"", b""), bytes(12))
        self.assertEqual(dcs.message_block(b"ab", b"c"),
                         b"\x00\x00\x00\x02ab" + b"\x00" * 7 + b"\x01c")
        self.assertNotEqual(dcs.message_block(b"ab", b"c"), dcs.message_block(b"a", b"bc"))

    def test_transcript_rebuilt_by_hand(self):
        """Re-derive h1, h2, e from SPEC §4.3 without calling dcs.transcript."""
        import hashlib

        def th(tag, x):
            t = hashlib.sha256(tag).digest()
            return hashlib.sha256(t + t + x).digest()

        s = dcs.REAL
        out = dcs.sign(s, 3, 5, 7, 11, b"ctx", b"msg")
        M = (3).to_bytes(4, "big") + b"ctx" + (3).to_bytes(8, "big") + b"msg"
        h1 = th(b"DCS/v0/secp256k1+P-521/SHA-256/inner1", out["R1"] + out["P1"] + M)
        h2 = th(b"DCS/v0/secp256k1+P-521/SHA-256/inner2", out["R2"] + out["P2"] + M)
        e = th(b"DCS/v0/secp256k1+P-521/SHA-256/combine", out["P1"] + out["P2"] + h1 + h2)
        self.assertEqual((out["h1"], out["h2"], out["e"]), (h1, h2, e))
        c = int.from_bytes(e, "big")
        s1 = (7 + (c % N1R) * 3) % N1R
        s2 = (11 + (c % N2R) * 5) % N2R
        self.assertEqual(out["sig"], s1.to_bytes(32, "big") + s2.to_bytes(66, "big") + e)


class TestChallengeInterpretation(unittest.TestCase):
    def test_real_c2_is_identity(self):
        rng = random.Random(1)
        for _ in range(200):
            e = rng.randbytes(32)
            c = int.from_bytes(e, "big")
            self.assertEqual(dcs.residues(dcs.REAL, e)[1], c)

    def test_coincident_c1(self):
        for c in (0, 1, 5, 2**256 - N1R - 1):
            a, b = c.to_bytes(32, "big"), (c + N1R).to_bytes(32, "big")
            self.assertNotEqual(a, b)
            self.assertEqual(dcs.residues(dcs.REAL, a)[0], dcs.residues(dcs.REAL, b)[0])
            self.assertNotEqual(dcs.residues(dcs.REAL, a)[1], dcs.residues(dcs.REAL, b)[1])
        # The partner c + n1 fits in 32 bytes only for c < 2^256 - n1 (about 2^128.3 values).
        with self.assertRaises(OverflowError):
            (2**256 - N1R + N1R).to_bytes(32, "big")

    def test_toy_both_residues_coincide(self):
        nn = dcs.TOY1.n * dcs.TOY2.n
        a, b = (7).to_bytes(32, "big"), (7 + nn).to_bytes(32, "big")
        self.assertEqual(dcs.residues(dcs.TOY, a), dcs.residues(dcs.TOY, b))


class TestSignVerify(unittest.TestCase):
    def test_random_roundtrip_and_mutation(self):
        rng = random.Random(20261210)
        for suite, rounds in ((dcs.TOY, 200), (dcs.REAL, 12)):
            g1, g2 = suite.g1, suite.g2
            for i in range(rounds):
                with self.subTest(suite=suite.name, i=i):
                    x1, k1 = rng.randrange(1, g1.n), rng.randrange(1, g1.n)
                    x2, k2 = rng.randrange(1, g2.n), rng.randrange(1, g2.n)
                    ctx, msg = rng.randbytes(rng.randrange(0, 20)), rng.randbytes(rng.randrange(0, 80))
                    o = dcs.sign(suite, x1, x2, k1, k2, ctx, msg)
                    self.assertEqual(dcs.verify(suite, o["P1"], o["P2"], ctx, msg, o["sig"]), dcs.ACCEPT)
                    # Reconstruction recovers the honest commitments.
                    s1, s2, e = dcs.split_sig(suite, o["sig"])
                    R1, R2 = dcs.reconstruct(suite, g1.deser(o["P1"]), g2.deser(o["P2"]), s1, s2, e)
                    self.assertEqual((g1.ser(R1), g2.ser(R2)), (o["R1"], o["R2"]))
                    # A sampled single-byte change does not verify for this hash.
                    # (Not a claim about arbitrary hashes.)
                    sig = bytearray(o["sig"])
                    j = rng.randrange(len(sig))
                    sig[j] ^= 1 + rng.randrange(255)
                    self.assertNotEqual(dcs.verify(suite, o["P1"], o["P2"], ctx, msg, bytes(sig)), dcs.ACCEPT)

    def test_wrong_suite_same_widths(self):
        """A different SID with identical widths changes every tag, so the challenge mismatches."""
        other = dcs.Suite("real-alt", b"DCS/v0/secp256k1+P-521/SHA-256/alt", dcs.SECP256K1, dcs.P521)
        o = dcs.sign(dcs.REAL, 3, 5, 7, 11, b"c", b"m")
        self.assertEqual(dcs.verify(other, o["P1"], o["P2"], b"c", b"m", o["sig"]), "ChallengeMismatch")

    def test_cross_suite_lengths(self):
        t = dcs.sign(dcs.TOY, 2, 3, 5, 7, b"", b"")
        r = dcs.sign(dcs.REAL, 2, 3, 5, 7, b"", b"")
        self.assertEqual(dcs.verify(dcs.REAL, r["P1"], r["P2"], b"", b"", t["sig"]), "BadLength")
        self.assertEqual(dcs.verify(dcs.TOY, t["P1"], t["P2"], b"", b"", r["sig"]), "BadLength")

    def test_bad_input_length(self):
        o = dcs.sign(dcs.TOY, 2, 3, 5, 7, b"", b"")
        v = lambda **kw: dcs.verify(dcs.TOY, o["P1"], o["P2"], b"", b"", o["sig"], **kw)
        self.assertEqual(v(ctx_len=2**32), "BadInputLength")
        self.assertEqual(v(msg_len=2**64), "BadInputLength")
        # The largest representable lengths pass this step (the override does not change the hashed bytes).
        self.assertEqual(v(ctx_len=2**32 - 1, msg_len=2**61 - 85 - (2**32 - 1)), dcs.ACCEPT)
        # Precedence: invalid key is reported before input length.
        self.assertEqual(dcs.verify(dcs.TOY, b"\x00\x00", o["P2"], b"", b"", o["sig"], ctx_len=2**32),
                         "BadPublicKey1")
        # SHA-256 input bound: |ctx| + |msg| + overhead < 2^61 (overhead 84 toy, 210 real).
        self.assertEqual(dcs.inner_overhead(dcs.TOY), 84)
        self.assertEqual(dcs.inner_overhead(dcs.REAL), 210)
        for suite in (dcs.TOY, dcs.REAL):
            lim = 2**61 - 1 - dcs.inner_overhead(suite)
            self.assertTrue(dcs.input_lengths_ok(0, lim, suite))
            self.assertFalse(dcs.input_lengths_ok(0, lim + 1, suite))
            self.assertFalse(dcs.input_lengths_ok(2**32 - 1, lim - 2**32 + 2, suite))
        self.assertEqual(v(msg_len=2**61 - 84), "BadInputLength")
        self.assertEqual(v(msg_len=2**61 - 85), dcs.ACCEPT)
        self.assertFalse(dcs.input_lengths_ok(2**32, 0))
        self.assertTrue(dcs.input_lengths_ok(2**32 - 1, 2**64 - 1))
        self.assertFalse(dcs.input_lengths_ok(0, 2**64))

    def test_signing_preconditions(self):
        for args in ((0, 3, 5, 7), (2, 0, 5, 7), (2, 3, 0, 7), (2, 3, 5, 0),
                     (dcs.TOY1.n, 3, 5, 7), (2, dcs.TOY2.n, 5, 7)):
            with self.subTest(args=args), self.assertRaises(dcs.SigningError):
                dcs.sign(dcs.TOY, *args, b"", b"")

    def test_zero_residue_signature_is_not_special_cased(self):
        """SPEC v0.1 does not reject c_i = 0 (O-3). A hashed e with c1 = 0 needs e in {0, n1}."""
        o = dcs.sign(dcs.REAL, 3, 5, 7, 11, b"", b"")
        sig = (7).to_bytes(32, "big") + (11).to_bytes(66, "big") + bytes(32)
        self.assertEqual(dcs.verify(dcs.REAL, o["P1"], o["P2"], b"", b"", sig), "ChallengeMismatch")


if __name__ == "__main__":
    unittest.main()
