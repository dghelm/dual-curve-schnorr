"""Curve parameters against SEC 2, SEC1 point codec, BIP340 vectors, OpenSSL cross-check."""

import csv
import math
import os
import re
import shutil
import subprocess
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import dcs  # noqa: E402

# Machine-extracted with `pdftotext -layout` from https://www.secg.org/sec2-v2.pdf
# (SEC 2 v2.0 §2.4.1 and §2.6.1), whitespace removed. Kept separate from the
# constants in dcs.py so a transcription error in either shows up here.
SEC2 = {
    "secp256k1": dict(
        p="FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
        a="0000000000000000000000000000000000000000000000000000000000000000",
        b="0000000000000000000000000000000000000000000000000000000000000007",
        Gc="0279BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798",
        Gu="0479BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"
           "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8",
        n="FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141",
    ),
    "P-521": dict(
        p="01FF" + "FFFFFFFF" * 16,
        a="01FF" + "FFFFFFFF" * 15 + "FFFFFFFC",
        b="0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF1"
          "09E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00",
        Gc="0200C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D"
           "3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66",
        Gu="0400C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D"
           "3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66"
           "011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E66"
           "2C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650",
        n="01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA"
          "51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409",
    ),
}

CURVES = {"secp256k1": dcs.SECP256K1, "P-521": dcs.P521}


def is_probable_prime(n, rounds=64):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    # Fixed, deterministic bases: the first `rounds` primes.
    bases, q = [], 2
    while len(bases) < rounds:
        if all(q % b for b in bases):
            bases.append(q)
        q += 1
    for a in bases:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mul_unreduced(curve, k, P):
    """Double-and-add without reducing k mod n (dcs.mul reduces, which would make n*G trivial)."""
    R, A = None, P
    while k:
        if k & 1:
            R = curve.add(R, A)
        A = curve.add(A, A)
        k >>= 1
    return R


class TestSec2Parameters(unittest.TestCase):
    def test_constants_match_sec2(self):
        for name, pub in SEC2.items():
            c = CURVES[name]
            with self.subTest(curve=name):
                self.assertEqual(c.p, int(pub["p"], 16))
                self.assertEqual(c.a, int(pub["a"], 16))
                self.assertEqual(c.b, int(pub["b"], 16))
                self.assertEqual(c.n, int(pub["n"], 16))
                self.assertEqual(c.ser(c.G).hex().upper(), pub["Gc"])
                gx, gy = c.G
                w = c.coord_width
                self.assertEqual("04" + (gx.to_bytes(w, "big") + gy.to_bytes(w, "big")).hex().upper(), pub["Gu"])

    def test_bit_lengths(self):
        self.assertEqual(dcs.SECP256K1.p.bit_length(), 256)
        self.assertEqual(dcs.SECP256K1.n.bit_length(), 256)
        self.assertEqual(dcs.P521.p.bit_length(), 521)
        self.assertEqual(dcs.P521.n.bit_length(), 521)
        # SPEC §5: n1 < 2^256 < n2, and n2 fits the 66-byte scalar field.
        self.assertLess(dcs.SECP256K1.n, 2**256)
        self.assertLess(2**256, dcs.P521.n)
        self.assertLess(dcs.P521.n, 2**(8 * 66))

    def test_spec_orders_match(self):
        with open(os.path.join(ROOT, "SPEC.md")) as fh:
            spec = fh.read()
        n1 = int(re.search(r"n_1 = (0x[0-9A-Fa-f]+)", spec).group(1), 16)
        n2 = int(re.search(r"n_2 = (0x[0-9A-Fa-f]+)", spec).group(1), 16)
        self.assertEqual(n1, dcs.SECP256K1.n)
        self.assertEqual(n2, dcs.P521.n)

    def test_generator_order_and_cofactor(self):
        for name, c in CURVES.items():
            with self.subTest(curve=name):
                self.assertTrue(c.on_curve(c.G))
                self.assertTrue(is_probable_prime(c.p))
                self.assertTrue(is_probable_prime(c.n))
                self.assertIsNone(mul_unreduced(c, c.n, c.G))
                self.assertEqual(mul_unreduced(c, c.n - 1, c.G), c.neg(c.G))
                self.assertEqual(mul_unreduced(c, c.n + 1, c.G), c.G)
                # Hasse: |#E - (p+1)| <= 2 sqrt(p). n | #E, n prime, and the
                # Hasse interval is narrower than n, so n inside it gives #E = n,
                # i.e. cofactor 1 and every non-identity point has order n.
                bound = 2 * math.isqrt(c.p) + 2
                self.assertLessEqual(abs(c.p + 1 - c.n), bound)
                self.assertLess(2 * bound, c.n)

    def test_toy_orders_prime(self):
        for g in (dcs.TOY1, dcs.TOY2):
            self.assertTrue(is_probable_prime(g.n))
        self.assertEqual((dcs.TOY1.n, dcs.TOY1.G), (65521, 3))
        self.assertEqual((dcs.TOY2.n, dcs.TOY2.G), (4294967291, 5))
        self.assertLess(dcs.TOY2.n, 2**32)


class TestSec1Codec(unittest.TestCase):
    def test_roundtrip_and_parity(self):
        for name, c in CURVES.items():
            for k in (1, 2, 3, 7, 0xDEADBEEF, c.n - 1, c.n - 2, (c.n - 1) // 2):
                with self.subTest(curve=name, k=k):
                    P = c.mul(k, c.G)
                    b = c.ser(P)
                    self.assertEqual(len(b), c.point_width)
                    self.assertEqual(b[0], 2 | (P[1] & 1))
                    self.assertEqual(c.deser(b), P)
                    nb = c.ser(c.neg(P))
                    self.assertEqual(nb[1:], b[1:])
                    self.assertNotEqual(nb[0], b[0])

    def test_identity_not_serializable(self):
        for c in CURVES.values():
            with self.assertRaises(ValueError):
                c.ser(None)

    def test_rejections(self):
        for name, c in CURVES.items():
            w = c.coord_width
            good = c.ser(c.G)
            bad = {
                "empty": b"",
                "sec1-infinity": b"\x00",
                "short": good[:-1],
                "long": good + b"\x00",
                "prefix-04": b"\x04" + good[1:],
                "prefix-00": b"\x00" + good[1:],
                "prefix-05": b"\x05" + good[1:],
                "x=p": b"\x02" + c.p.to_bytes(w, "big"),
                "x=max": b"\x02" + b"\xff" * w,
                "uncompressed": b"\x04" + c.G[0].to_bytes(w, "big") + c.G[1].to_bytes(w, "big"),
            }
            x = 0
            while c.lift_x(x, 0) is not None:
                x += 1
            bad["not-on-curve"] = b"\x02" + x.to_bytes(w, "big")
            x = 0
            while c.lift_x(x, 0) is None:
                x += 1
            bad["x+p"] = b"\x02" + (x + c.p).to_bytes(w, "big")
            for label, enc in bad.items():
                with self.subTest(curve=name, case=label):
                    self.assertIsNone(c.deser(enc))


class TestBip340Vectors(unittest.TestCase):
    """secp256k1 arithmetic and the tagged-hash construction against BIP340's published vectors."""

    @staticmethod
    def bip340_verify(pk, msg, sig):
        c = dcs.SECP256K1
        P = c.lift_x(int.from_bytes(pk, "big"), 0) if len(pk) == 32 else None
        if P is None or len(sig) != 64:
            return False
        r = int.from_bytes(sig[:32], "big")
        s = int.from_bytes(sig[32:], "big")
        if r >= c.p or s >= c.n:
            return False
        e = int.from_bytes(dcs.tagged_hash(b"BIP0340/challenge", sig[:32] + pk + msg), "big") % c.n
        R = c.add(c.mul(s, c.G), c.neg(c.mul(e, P)))
        return R is not None and R[1] % 2 == 0 and R[0] == r

    @staticmethod
    def bip340_sign(sk, msg, aux):
        c = dcs.SECP256K1
        d0 = int.from_bytes(sk, "big")
        P = c.mul(d0, c.G)
        d = d0 if P[1] % 2 == 0 else c.n - d0
        pk = P[0].to_bytes(32, "big")
        t = (d ^ int.from_bytes(dcs.tagged_hash(b"BIP0340/aux", aux), "big")).to_bytes(32, "big")
        k0 = int.from_bytes(dcs.tagged_hash(b"BIP0340/nonce", t + pk + msg), "big") % c.n
        R = c.mul(k0, c.G)
        k = k0 if R[1] % 2 == 0 else c.n - k0
        rb = R[0].to_bytes(32, "big")
        e = int.from_bytes(dcs.tagged_hash(b"BIP0340/challenge", rb + pk + msg), "big") % c.n
        return pk, rb + ((k + e * d) % c.n).to_bytes(32, "big")

    def test_vectors(self):
        path = os.path.join(ROOT, "reference", "data", "bip340-test-vectors.csv")
        with open(path, newline="") as fh:
            rows = list(csv.DictReader(fh))
        self.assertGreaterEqual(len(rows), 15)
        for row in rows:
            with self.subTest(index=row["index"]):
                pk = bytes.fromhex(row["public key"])
                msg = bytes.fromhex(row["message"])
                sig = bytes.fromhex(row["signature"])
                want = row["verification result"] == "TRUE"
                self.assertEqual(self.bip340_verify(pk, msg, sig), want)
                if row["secret key"]:
                    gpk, gsig = self.bip340_sign(bytes.fromhex(row["secret key"]), msg,
                                                 bytes.fromhex(row["aux_rand"]))
                    self.assertEqual(gpk, pk)
                    self.assertEqual(gsig, sig)


OIDS = {"secp256k1": bytes.fromhex("06052b8104000a"), "P-521": bytes.fromhex("06052b81040023")}


def der(tag, body):
    n = len(body)
    if n < 128:
        ln = bytes([n])
    else:
        lb = n.to_bytes((n.bit_length() + 7) // 8, "big")
        ln = bytes([0x80 | len(lb)]) + lb
    return bytes([tag]) + ln + body


def openssl_compressed_pubkey(name, d):
    c = CURVES[name]
    key = der(0x30, der(0x02, b"\x01") + der(0x04, d.to_bytes(c.scalar_width, "big")) + der(0xA0, OIDS[name]))
    out = subprocess.run(
        ["openssl", "ec", "-inform", "DER", "-outform", "DER", "-pubout", "-conv_form", "compressed"],
        input=key, capture_output=True, check=True,
    ).stdout
    return out[-c.point_width:]


@unittest.skipUnless(shutil.which("openssl"), "openssl CLI not available")
class TestOpenSslCrossCheck(unittest.TestCase):
    """Scalar multiplication and SEC1 compression against an independent implementation."""

    def test_public_keys(self):
        import gen_vectors
        scalars = {1, 2, 3, 0xDEADBEEF}
        for name, c in CURVES.items():
            ks = set(scalars) | {c.n - 1, c.n - 2}
            suite_fx = gen_vectors.FIXTURES["real"]
            key = "1" if name == "secp256k1" else "2"
            for f in suite_fx:
                ks.add(f["x" + key])
                ks.add(f["k" + key])
            for k in sorted(ks):
                with self.subTest(curve=name, k=k):
                    self.assertEqual(openssl_compressed_pubkey(name, k), c.ser(c.mul(k, c.G)))


if __name__ == "__main__":
    unittest.main()
