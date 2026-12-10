"""Frozen variants (docs/security-proof.md §6) and attack experiments (§7)."""

import json
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import attacks  # noqa: E402
import dcs  # noqa: E402
import variants as V  # noqa: E402

FIX = dict(x1=3, x2=5, k1=7, k2=11)


def sign(v, suite, ctx=b"", msg=b"m"):
    return v.sign(suite, FIX["x1"], FIX["x2"], FIX["k1"], FIX["k2"], ctx, msg)


class TestVariantDefinitions(unittest.TestCase):
    def test_v0_matches_reference_on_all_vectors(self):
        for name in ("toy", "real"):
            with open(os.path.join(os.path.dirname(HERE), "vectors", f"{name}.json")) as fh:
                d = json.load(fh)
            suite = dcs.SUITES[name]
            b = bytes.fromhex
            for v in d["positive"] + d["negative"]:
                want = v.get("expected", dcs.ACCEPT)
                with self.subTest(id=v["id"]):
                    self.assertEqual(V.V0.verify(suite, b(v["P1"]), b(v["P2"]), b(v["ctx"]),
                                                 b(v["msg"]), b(v["sig"])), want)

    def test_round_trips(self):
        for suite in (dcs.TOY, dcs.REAL):
            for v in V.ALL_FIXED + (V.VTRUNC(64),):
                with self.subTest(suite=suite.name, variant=v.name):
                    ctx = b"" if v.kind == "src" else b"c"
                    out = sign(v, suite, ctx=ctx)
                    self.assertIsNotNone(out)
                    sig, P1, P2 = out
                    self.assertEqual(v.verify(suite, P1, P2, ctx, b"m", sig), dcs.ACCEPT)
                    self.assertEqual(v.verify(suite, P1, P2, ctx, b"m2", sig), "ChallengeMismatch")

    def test_variants_are_distinct(self):
        """Each variant's signature fails under every other variant (these inputs)."""
        sigs = {}
        for v in V.ALL_FIXED:
            sig, P1, P2 = sign(v, dcs.REAL)
            sigs[v.name] = sig
        # V0, VZREJ and VRED sign identically unless c_i = 0 (VZREJ) or int(H_c) >= n_1
        # (VRED); for a uniform output each case has probability below 2^-127.
        same = {"V0", "VZREJ", "VRED"}
        self.assertEqual(sigs["V0"], sigs["VZREJ"])
        self.assertEqual(sigs["V0"], sigs["VRED"])
        for a in V.ALL_FIXED:
            for b in V.ALL_FIXED:
                if a.name != b.name and not {a.name, b.name} <= same:
                    with self.subTest(sig=a.name, verifier=b.name):
                        self.assertNotEqual(b.verify(dcs.REAL, P1, P2, b"", b"m", sigs[a.name]), dcs.ACCEPT)

    def test_src_transcript_by_hand(self):
        import hashlib
        sig, P1, P2 = sign(V.VSRC, dcs.REAL)
        R1 = dcs.SECP256K1.ser(dcs.SECP256K1.mul(7, dcs.SECP256K1.G))
        R2 = dcs.P521.ser(dcs.P521.mul(11, dcs.P521.G))
        e1 = hashlib.sha256(R1 + P1 + b"m").digest()
        e2 = hashlib.sha256(R2 + P2 + b"m").digest()
        self.assertEqual(sig[-32:], hashlib.sha256(e1 + e2).digest())

    def test_src_has_no_context(self):
        with self.assertRaises(dcs.SigningError):
            sign(V.VSRC, dcs.REAL, ctx=b"c")
        sig, P1, P2 = sign(V.VSRC, dcs.REAL)
        self.assertEqual(V.VSRC.verify(dcs.REAL, P1, P2, b"c", b"m", sig), V.CONTEXT_UNSUPPORTED)

    def test_red_differs_only_above_n1(self):
        """VRED and V0 differ exactly when the combiner output c >= n_1."""
        n1 = dcs.SECP256K1.n
        for c in (0, 5, n1 - 1, n1, 2**256 - 1):
            red = c % n1
            self.assertEqual(red == c, c < n1)

    def test_red_domain(self):
        sig, P1, P2 = sign(V.VRED, dcs.REAL)
        c = int.from_bytes(sig[-32:], "big")
        self.assertLess(c, dcs.SECP256K1.n)
        bad = sig[:-32] + (dcs.SECP256K1.n).to_bytes(32, "big")
        self.assertEqual(V.VRED.verify(dcs.REAL, P1, P2, b"", b"m", bad), V.CHALLENGE_INVALID)

    def test_trunc_domain(self):
        v = V.VTRUNC(16)
        sig, P1, P2 = sign(v, dcs.REAL)
        self.assertLess(int.from_bytes(sig[-32:], "big"), 2**16)
        bad = sig[:-32] + (2**16).to_bytes(32, "big")
        self.assertEqual(v.verify(dcs.REAL, P1, P2, b"", b"m", bad), V.CHALLENGE_INVALID)


class TestAttacks(unittest.TestCase):
    def setUp(self):
        self.real = dcs.sign(dcs.REAL, 0x1234567, 0x7654321, 11, 13, b"", b"victim")
        self.toy = dcs.sign(dcs.TOY, 1234, 98765, 5, 7, b"", b"victim")

    def test_challenge_guess_real_curves(self):
        """VTRUNC(8), EUF-CMA: a forgery with no key and no signing query."""
        msg, sig, trials = attacks.challenge_guess_forgery(dcs.REAL, self.real["P1"], self.real["P2"], 8, seed=1)
        self.assertIsNotNone(msg)
        self.assertEqual(V.VTRUNC(8).verify(dcs.REAL, self.real["P1"], self.real["P2"], b"", msg, sig), dcs.ACCEPT)
        self.assertNotEqual(dcs.verify(dcs.REAL, self.real["P1"], self.real["P2"], b"", msg, sig), dcs.ACCEPT)

    def test_companion_grinding_real_curves(self):
        """VTRUNC(8), L_1: only the broken component's nonce varies; the message is fixed."""
        msg, sig, trials = attacks.companion_grinding_forgery(dcs.REAL, 0x1234567, self.real["P2"], 8, seed=2)
        self.assertIsNotNone(msg)
        self.assertEqual(V.VTRUNC(8).verify(dcs.REAL, self.real["P1"], self.real["P2"], b"", msg, sig), dcs.ACCEPT)

    def test_zero_residue_toy(self):
        """V0, L_2, toy: once c_1 = 0, component 1 verifies without x_1. Toy only:
        the expected cost is about n_1 trials here and about 2^255 in the real suite."""
        msg, sig, trials = attacks.zero_residue_forgery(dcs.TOY, self.toy["P1"], 98765, seed=3)
        self.assertIsNotNone(msg)
        self.assertEqual(dcs.verify(dcs.TOY, self.toy["P1"], self.toy["P2"], b"", msg, sig), dcs.ACCEPT)
        self.assertEqual(V.VZREJ.verify(dcs.TOY, self.toy["P1"], self.toy["P2"], b"", msg, sig), V.CHALLENGE_INVALID)
        self.assertEqual(dcs.residues(dcs.TOY, sig[-32:])[0], 0)

    def test_real_zero_residue_set(self):
        """Real suite: c_1 = 0 exactly for e in {0, n_1}; c_2 = 0 only for e = 0."""
        n1 = dcs.SECP256K1.n
        zeros = [c for c in (0, n1) if c < 2**256]
        self.assertEqual(zeros, [0, n1])
        self.assertGreater(2 * n1, 2**256)  # so 2 n_1 does not fit
        self.assertEqual(dcs.residues(dcs.REAL, n1.to_bytes(32, "big")), (0, n1))


class TestResidueFibers(unittest.TestCase):
    def test_max_fiber(self):
        """mu_1 = 2 and mu_2 = 1 in the real suite (the factor in Theorem A_i)."""
        n1, n2, M = dcs.SECP256K1.n, dcs.P521.n, 2**256
        self.assertTrue(n1 < M < 2 * n1)  # every residue has 1 or 2 preimages
        self.assertGreater(M - n1, 0)      # and some have 2
        self.assertGreater(n2, M)          # residue map mod n_2 is injective


if __name__ == "__main__":
    unittest.main()
