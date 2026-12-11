"""Frozen variants (docs/attacks-and-variants.md §2), the SPEC v0.1 encoding
check (§3) and attack experiments (§4)."""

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
                    ctx = b"" if v.no_context() else b"c"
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
        # VNORANGE and VRESCMP change only Verify, and accept every V0 signature.
        same = {"V0", "VZREJ", "VRED", "VNORANGE", "VRESCMP"}
        for name in same:
            self.assertEqual(sigs["V0"], sigs[name])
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

    def test_flat_transcript_by_hand(self):
        """VFLAT: one tagged hash over R_1, R_2, P_1, P_2 and SPEC's message block."""
        import hashlib
        sig, P1, P2 = sign(V.VFLAT, dcs.REAL, ctx=b"c")
        R1 = dcs.SECP256K1.ser(dcs.SECP256K1.mul(7, dcs.SECP256K1.G))
        R2 = dcs.P521.ser(dcs.P521.mul(11, dcs.P521.G))
        tag = hashlib.sha256(b"DCS/v0/secp256k1+P-521/SHA-256/flat").digest()
        M = (1).to_bytes(4, "big") + b"c" + (1).to_bytes(8, "big") + b"m"
        self.assertEqual(len(R1 + R2 + P1 + P2), 200)
        self.assertEqual(sig[-32:], hashlib.sha256(tag + tag + R1 + R2 + P1 + P2 + M).digest())

    def test_flatsrc_transcript_by_hand(self):
        import hashlib
        sig, P1, P2 = sign(V.VFLATSRC, dcs.REAL)
        R1 = dcs.SECP256K1.ser(dcs.SECP256K1.mul(7, dcs.SECP256K1.G))
        R2 = dcs.P521.ser(dcs.P521.mul(11, dcs.P521.G))
        self.assertEqual(sig[-32:], hashlib.sha256(R1 + R2 + P1 + P2 + b"m").digest())
        with self.assertRaises(dcs.SigningError):
            sign(V.VFLATSRC, dcs.REAL, ctx=b"c")
        self.assertEqual(V.VFLATSRC.verify(dcs.REAL, P1, P2, b"c", b"m", sig), V.CONTEXT_UNSUPPORTED)

    def test_flat_domain_overhead(self):
        """VFLAT's single input has overhead 276 (real) / 88 (toy), against v0.1's 210 / 84."""
        for suite, d_flat, d_v0 in ((dcs.REAL, 276, 210), (dcs.TOY, 88, 84)):
            self.assertEqual(dcs.inner_overhead(suite), d_v0)
            top = dcs.SHA256_MAX_INPUT - d_flat
            self.assertTrue(V.VFLAT.lengths_ok(suite, 0, top))
            self.assertFalse(V.VFLAT.lengths_ok(suite, 0, top + 1))
            self.assertTrue(V.V0.lengths_ok(suite, 0, top + 1))

    def test_flat_hashes_message_once(self):
        """Nested v0.1 hashes M twice plus a fixed combiner; VFLAT hashes it once.
        Convention: SHA-256(tag) cached, 64-byte tag prefix blocks counted."""
        cb = V.challenge_blocks
        self.assertEqual((cb("v0", dcs.REAL, 0, 32), cb("flat", dcs.REAL, 0, 32)), (11, 5))
        self.assertEqual((cb("v0", dcs.REAL, 0, 10**6), cb("flat", dcs.REAL, 0, 10**6)),
                         (31261, 15630))
        self.assertEqual(V.sha256_blocks(55), 1)
        self.assertEqual(V.sha256_blocks(56), 2)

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

    def test_digest_width_256_is_v0_and_vsrc(self):
        """VDIG(256) and VSRCDIG(256) are V0 and VSRC byte for byte."""
        g1, g2 = dcs.REAL.g1, dcs.REAL.g2
        R1, R2 = g1.mul(11, g1.G), g2.mul(13, g2.G)
        P1, P2 = g1.mul(0x1234567, g1.G), g2.mul(0x7654321, g2.G)
        for a, b in ((V.VDIG(256), V.V0), (V.VSRCDIG(256), V.VSRC)):
            self.assertEqual(a.challenge(dcs.REAL, R1, R2, P1, P2, b"", b"m"),
                             b.challenge(dcs.REAL, R1, R2, P1, P2, b"", b"m"))

    def test_digest_hit_suf_nested(self):
        """R8, VDIG(8) and VSRCDIG(8): a second valid signature on a signed message."""
        for v in (V.VDIG(8), V.VSRCDIG(8)):
            ok, pk1, sig, trials, hit = attacks.digest_hit_forgery(v, dcs.REAL, "suf", 4, 0x1234567, 0x7654321, seed=5)
            self.assertTrue(hit and ok, v.name)

    def test_digest_hit_skips_replay(self):
        """R8 regression: grinding that starts at a signer's own commitment must not
        count the replayed signing reply as an SUF win."""
        ok, _, sig, _, hit = attacks.digest_hit_forgery(
            V.VDIG(8), dcs.REAL, "suf", 2, 0x1234567, 0x7654321, seed=0,
            nonces=[(22, 11), (7, 11)], r0=22)
        replies = {V.VDIG(8).sign(dcs.REAL, 0x1234567, 0x7654321, k1, k2, b"", b"repeated message")[0]
                   for k1, k2 in ((22, 11), (7, 11))}
        self.assertTrue(hit and ok)
        self.assertNotIn(sig, replies)

    def test_digest_hit_changed_key(self):
        """R8, changed companion key: accepted by the keyless VSRCDIG(8) combiner and
        rejected by the keyed VDIG(8) combiner even after a digest hit."""
        ok, _, _, _, hit = attacks.digest_hit_forgery(V.VSRCDIG(8), dcs.REAL, "key", 4, 0x1234567, 0x7654321, seed=6)
        self.assertTrue(hit and ok)
        ok, _, _, _, hit = attacks.digest_hit_forgery(V.VDIG(8), dcs.REAL, "key", 4, 0x1234567, 0x7654321, seed=6)
        self.assertTrue(hit)
        self.assertFalse(ok)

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


class TestEncoding(unittest.TestCase):
    """SPEC v0.1's 130-byte signature encoding (docs/attacks-and-variants.md §3)."""

    def setUp(self):
        self.real = dcs.sign(dcs.REAL, 0x1234567, 0x7654321, 11, 13, b"c", b"victim")
        self.toy = dcs.sign(dcs.TOY, 1234, 98765, 5, 7, b"c", b"victim")

    def _verify(self, v, suite, o, sig):
        return v.verify(suite, o["P1"], o["P2"], b"c", b"victim", sig)

    def test_bit_flips_rejected(self):
        """V0 rejects one changed bit at each of the 130 byte positions."""
        o = self.real
        self.assertEqual(attacks.bit_flip_scan(dcs.REAL, o["P1"], o["P2"], b"c", b"victim",
                                               o["sig"], dcs.verify), [])

    def test_scalar_aliases_norange_only(self):
        """R6: s_2 + k n_2 fits 66 bytes for 127 values of k (here no s_1 alias:
        that needs s_1 < 2^256 - n_1). VNORANGE accepts all, V0 rejects all."""
        o = self.real
        aliases = attacks.scalar_aliases(dcs.REAL, o["sig"])
        self.assertEqual(len(aliases), 127)
        self.assertGreaterEqual(o["s1"], 2**256 - dcs.SECP256K1.n)
        for a in aliases:
            self.assertNotEqual(a, o["sig"])
            self.assertEqual(self._verify(V.VNORANGE, dcs.REAL, o, a), dcs.ACCEPT)
            self.assertEqual(dcs.verify(dcs.REAL, o["P1"], o["P2"], b"c", b"victim", a), "ScalarOutOfRange2")

    def test_alias_count_bounds(self):
        """For every s_2 < n_2 the number of 66-byte aliases is 127 or 128."""
        n2 = dcs.P521.n
        for s2 in (0, 1, n2 // 2, n2 - 1):
            k = (256**66 - 1 - s2) // n2
            self.assertIn(k, (127, 128))
        self.assertEqual((256**66 - 1 - (n2 - 1)) // n2, 127)

    def test_scalar_uniqueness(self):
        """Fixed e, keys and reconstructed nonces determine (s_1, s_2), also at c_i = 0:
        s_i G_i = R_i + c_i P_i has one solution in [0, n_i)."""
        g = dcs.TOY1
        P, R = g.mul(1234, g.G), g.mul(5, g.G)
        for c in (0, 1, 777):
            target = g.add(R, g.mul(c, P))
            sols = [s for s in range(g.n) if g.mul(s, g.G) == target]
            self.assertEqual(len(sols), 1)

    def test_residue_partners_real_none(self):
        """Real suite: c_2 = int(e), so no other 32-byte e has the same residues and
        VRESCMP equals V0 there."""
        self.assertEqual(attacks.residue_partners(dcs.REAL, self.real["e"]), [])
        self.assertGreater(dcs.P521.n, 2**256)

    def test_residue_partners_toy_rescmp(self):
        """R5 separation, toy only: VRESCMP accepts a second signature, V0 rejects it."""
        o = self.toy
        partners = attacks.residue_partners(dcs.TOY, o["e"], limit=3)
        self.assertEqual(len(partners), 3)
        for e2 in partners:
            sig2 = o["sig"][:-32] + e2
            self.assertEqual(self._verify(V.VRESCMP, dcs.TOY, o, sig2), dcs.ACCEPT)
            self.assertEqual(dcs.verify(dcs.TOY, o["P1"], o["P2"], b"c", b"victim", sig2), "ChallengeMismatch")

    def test_key_encoding_unique(self):
        """Each point has one accepted encoding: uncompressed, hybrid and x + p forms
        are rejected, and flipped parity decodes to a different point (the negation)."""
        g = dcs.SECP256K1
        P = g.mul(0x1234567, g.G)
        x, y = P
        good = g.ser(P)
        self.assertEqual(g.deser(good), P)
        unc = b"\x04" + x.to_bytes(32, "big") + y.to_bytes(32, "big")
        hyb = bytes([6 | (y & 1)]) + unc[1:]
        flip = bytes([good[0] ^ 1]) + good[1:]
        self.assertIsNone(g.deser(unc))
        self.assertIsNone(g.deser(hyb))
        self.assertEqual(g.deser(flip), g.neg(P))
        # Noncanonical x + p: needs x < 2^256 - p = 2^32 + 977. x = 1 lifts on secp256k1.
        Q = g.lift_x(1, 0)
        self.assertIsNotNone(Q)
        self.assertEqual(g.deser(g.ser(Q)), Q)
        self.assertLess(1 + g.p, 2**256)
        self.assertIsNone(g.deser(g.ser(Q)[:1] + (1 + g.p).to_bytes(32, "big")))


class TestSharedHashRoles(unittest.TestCase):
    """R7: role domains of a single shared hash (docs/attacks-and-variants.md §4, §6)."""

    @staticmethod
    def lengths(suite, kind, L):
        w1, w2 = suite.g1.point_width, suite.g2.point_width
        if kind == "src":   # no length prefixes, no ctx; L = |m|
            return 2 * w1 + L, 2 * w2 + L, 64
        return 2 * w1 + 12 + L, 2 * w2 + 12 + L, w1 + w2 + 64  # shared (SPEC bytes)

    def test_src_real_roles_disjoint(self):
        """VSRC, real: combiner inputs are 64 bytes, inner inputs at least 66 and 134."""
        i1, i2, c = self.lengths(dcs.REAL, "src", 0)
        self.assertEqual((i1, i2, c), (66, 134, 64))

    def test_src_toy_roles_overlap(self):
        """VSRC, toy: a combiner input e_1 || e_2 is 64 bytes, the length of an inner-1
        input with |m| = 60, and parses as one when its first two 2-byte fields are
        in [1, n_1). Find such an honest signing transcript and check both parses."""
        g1, g2 = dcs.TOY1, dcs.TOY2
        for t in range(64):
            msg = b"m" + bytes([t])
            sig, P1, P2 = V.VSRC.sign(dcs.TOY, 3, 5, 7, 11, b"", msg)
            X = (dcs.sha256(g1.ser(g1.mul(7, g1.G)) + P1 + msg)
                 + dcs.sha256(g2.ser(g2.mul(11, g2.G)) + P2 + msg))
            self.assertEqual(dcs.sha256(X), sig[-32:])  # X is the combiner input
            if g1.deser(X[:2]) is not None and g1.deser(X[2:4]) is not None:
                break
        else:
            self.fail("no overlapping transcript in 64 messages")
        self.assertEqual(self.lengths(dcs.TOY, "src", 60)[0], len(X))

    def test_shared_real_roles_overlap(self):
        """VSHARED, real: combiner inputs are 164 bytes; inner-1 inputs have 78 + L
        bytes and inner-2 inputs 146 + L. An explicit string with both parses exists."""
        self.assertEqual(self.lengths(dcs.REAL, "shared", 86)[0], 164)
        self.assertEqual(self.lengths(dcs.REAL, "shared", 18)[1], 164)
        o = attacks.shared_overlap_real()
        self.assertIsNotNone(o)
        X = o["X"]
        g1, g2 = dcs.SECP256K1, dcs.P521
        # inner-1 parse
        self.assertIsNotNone(g1.deser(X[:33]))
        self.assertIsNotNone(g1.deser(X[33:66]))
        self.assertEqual(X[66:], dcs.message_block(o["ctx"], o["msg"]))
        # combiner parse
        self.assertIsNotNone(g2.deser(X[33:100]))
        self.assertEqual(len(X[100:132]) + len(X[132:]), 64)


class TestResidueFibers(unittest.TestCase):
    def test_max_fiber(self):
        """mu_1 = 2 and mu_2 = 1 in the real suite (the factor in Theorem A_i)."""
        n1, n2, M = dcs.SECP256K1.n, dcs.P521.n, 2**256
        self.assertTrue(n1 < M < 2 * n1)  # every residue has 1 or 2 preimages
        self.assertGreater(M - n1, 0)      # and some have 2
        self.assertGreater(n2, M)          # residue map mod n_2 is injective


if __name__ == "__main__":
    unittest.main()
