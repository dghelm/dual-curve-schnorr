"""Independent Python reference for SPEC v0.1 (shared-challenge dual-curve Schnorr).

TEST-ONLY. Variable-time affine curve arithmetic, explicit nonces, no input
hardening beyond what SPEC v0.1 specifies. Not a signing library. It does not
import, call or read the Lean code.

Conventions follow SPEC v0.1:
  §2 groups, scalars and key decoding, §3 serialization, §4 transcript and
  input-length domain, §5 challenge interpretation, §6 signing, §7
  verification steps 1-6.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass

SPEC_VERSION = "v0.1"

# Rejection reasons, in the order verify() tests them.
REASONS = (
    "BadLength",
    "ScalarOutOfRange1",
    "ScalarOutOfRange2",
    "BadPublicKey1",
    "BadPublicKey2",
    "BadInputLength",
    "NonceIdentity1",
    "NonceIdentity2",
    "ChallengeMismatch",
)
ACCEPT = "Accept"

CHALLENGE_BYTES = 32


class SigningError(ValueError):
    """Raised when signing preconditions (SPEC §6) do not hold."""


# --------------------------------------------------------------------------
# Hashes (SPEC §4.1). SHA-256 itself comes from hashlib; the tests check it
# against FIPS 180-4 example values (https://csrc.nist.gov/pubs/fips/180-4/upd1/final).

def sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def tagged_hash(tag: bytes, data: bytes) -> bytes:
    t = sha256(tag)
    return sha256(t + t + data)


# --------------------------------------------------------------------------
# Groups. Points are opaque to the scheme; each group provides identity tests,
# arithmetic, ser() (undefined on the identity) and deser() (None on failure).

class ToyGroup:
    """(Z/nZ, +) with generator g. Discrete logs are trivial: NO SECURITY."""

    def __init__(self, name: str, n: int, g: int, scalar_width: int, point_width: int):
        self.name = name
        self.n = n
        self.G = g % n
        self.scalar_width = scalar_width
        self.point_width = point_width
        assert n < 256 ** scalar_width and n <= 256 ** point_width

    def is_identity(self, P) -> bool:
        return P == 0

    def add(self, P, Q):
        return (P + Q) % self.n

    def neg(self, P):
        return (-P) % self.n

    def mul(self, k: int, P):
        return (k * P) % self.n

    def ser(self, P) -> bytes:
        if self.is_identity(P):
            raise ValueError("ser is undefined on the identity")
        return P.to_bytes(self.point_width, "big")

    def deser(self, b: bytes):
        if len(b) != self.point_width:
            return None
        v = int.from_bytes(b, "big")
        if v >= self.n or v == 0:
            return None
        return v


class ShortWeierstrassCurve:
    """y^2 = x^3 + a x + b over F_p, prime order n, cofactor 1.

    Points are (x, y) tuples; None is the point at infinity. Serialization is
    SEC1 compressed with a fixed-width x coordinate. Both supported fields have
    p = 3 (mod 4), so square roots are a single exponentiation.
    """

    def __init__(self, name, p, a, b, gx, gy, n, coord_width, scalar_width):
        self.name = name
        self.p, self.a, self.b = p, a % p, b % p
        self.G = (gx, gy)
        self.n = n
        self.coord_width = coord_width
        self.scalar_width = scalar_width
        self.point_width = 1 + coord_width
        assert p % 4 == 3

    def is_identity(self, P) -> bool:
        return P is None

    def on_curve(self, P) -> bool:
        if P is None:
            return False
        x, y = P
        if not (0 <= x < self.p and 0 <= y < self.p):
            return False
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k: int, P):
        k %= self.n
        R = None
        A = P
        while k:
            if k & 1:
                R = self.add(R, A)
            A = self.add(A, A)
            k >>= 1
        return R

    def ser(self, P) -> bytes:
        if P is None:
            raise ValueError("ser is undefined on the identity")
        x, y = P
        return bytes([2 | (y & 1)]) + x.to_bytes(self.coord_width, "big")

    def lift_x(self, x: int, odd: int):
        if not 0 <= x < self.p:
            return None
        rhs = (x * x * x + self.a * x + self.b) % self.p
        y = pow(rhs, (self.p + 1) // 4, self.p)
        if y * y % self.p != rhs:
            return None
        if (y & 1) != odd:
            y = self.p - y
        return (x, y)

    def deser(self, b: bytes):
        if len(b) != self.point_width or b[0] not in (2, 3):
            return None
        x = int.from_bytes(b[1:], "big")
        if x >= self.p:  # non-canonical x is rejected, never reduced
            return None
        return self.lift_x(x, b[0] & 1)


# Parameters: SEC 2 v2.0 §2.4.1 (secp256k1) and §2.6.1 (secp521r1), captured
# (https://www.secg.org/sec2-v2.pdf). Written here in derived form; tests compare them
# with a separate transcription of the published hex.
SECP256K1 = ShortWeierstrassCurve(
    "secp256k1",
    p=2**256 - 2**32 - 977,
    a=0,
    b=7,
    gx=0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    gy=0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    coord_width=32,
    scalar_width=32,
)

P521 = ShortWeierstrassCurve(
    "P-521",
    p=2**521 - 1,
    a=-3,
    b=int(
        "0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef1"
        "09e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00",
        16,
    ),
    gx=int(
        "00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d"
        "3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66",
        16,
    ),
    gy=int(
        "011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e"
        "662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650",
        16,
    ),
    n=int(
        "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        "fffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
        16,
    ),
    coord_width=66,
    scalar_width=66,
)

TOY1 = ToyGroup("TOY-65521", n=65521, g=3, scalar_width=2, point_width=2)
TOY2 = ToyGroup("TOY-4294967291", n=4294967291, g=5, scalar_width=4, point_width=4)


@dataclass(frozen=True)
class Suite:
    name: str
    sid: bytes
    g1: object
    g2: object

    @property
    def tag1(self) -> bytes:
        return self.sid + b"/inner1"

    @property
    def tag2(self) -> bytes:
        return self.sid + b"/inner2"

    @property
    def tagc(self) -> bytes:
        return self.sid + b"/combine"

    @property
    def sig_len(self) -> int:
        return self.g1.scalar_width + self.g2.scalar_width + CHALLENGE_BYTES


REAL = Suite("real", b"DCS/v0/secp256k1+P-521/SHA-256", SECP256K1, P521)
TOY = Suite("toy", b"DCS/v0/TOY-65521+4294967291/SHA-256", TOY1, TOY2)
SUITES = {"real": REAL, "toy": TOY}


# --------------------------------------------------------------------------
# Transcript (SPEC §4.2, §4.3) and challenge interpretation (§5).

MAX_CTX_LEN = 2**32 - 1
MAX_MSG_LEN = 2**64 - 1
# SHA-256 accepts fewer than 2^64 bits = 2^61 bytes. SPEC v0.1 §4.2 bounds
# the largest inner tagged-hash input,
# 64-byte tag prefix + two points + 12 bytes of length prefixes + ctx + msg.
SHA256_MAX_INPUT = 2**61 - 1


def inner_overhead(suite: "Suite") -> int:
    return 64 + 2 * max(suite.g1.point_width, suite.g2.point_width) + 12


def input_lengths_ok(ctx_len: int, msg_len: int, suite: "Suite | None" = None) -> bool:
    if not (0 <= ctx_len <= MAX_CTX_LEN and 0 <= msg_len <= MAX_MSG_LEN):
        return False
    if suite is not None and ctx_len + msg_len + inner_overhead(suite) > SHA256_MAX_INPUT:
        return False
    return True


def message_block(ctx: bytes, msg: bytes) -> bytes:
    if not input_lengths_ok(len(ctx), len(msg)):
        raise ValueError("ctx or msg too long")
    return len(ctx).to_bytes(4, "big") + ctx + len(msg).to_bytes(8, "big") + msg


def inner_digests(suite: Suite, R1, R2, P1, P2, ctx: bytes, msg: bytes):
    """Return (h1, h2): the two inner tagged hashes of SPEC §4.3."""
    M = message_block(ctx, msg)
    h1 = tagged_hash(suite.tag1, suite.g1.ser(R1) + suite.g1.ser(P1) + M)
    h2 = tagged_hash(suite.tag2, suite.g2.ser(R2) + suite.g2.ser(P2) + M)
    return h1, h2


def transcript(suite: Suite, R1, R2, P1, P2, ctx: bytes, msg: bytes):
    """Return (h1, h2, e) as raw 32-byte strings."""
    h1, h2 = inner_digests(suite, R1, R2, P1, P2, ctx, msg)
    e = tagged_hash(suite.tagc, suite.g1.ser(P1) + suite.g2.ser(P2) + h1 + h2)
    return h1, h2, e


def residues(suite: Suite, e: bytes):
    assert len(e) == CHALLENGE_BYTES
    c = int.from_bytes(e, "big")
    return c % suite.g1.n, c % suite.g2.n


# --------------------------------------------------------------------------
# Keys, signing (§6) and verification (§7).

def public_key(group, x: int) -> bytes:
    if not 1 <= x < group.n:
        raise SigningError("secret key out of [1, n)")
    return group.ser(group.mul(x, group.G))


def sign(suite: Suite, x1: int, x2: int, k1: int, k2: int, ctx: bytes, msg: bytes) -> dict:
    """Sign with explicit fixture nonces. Returns the signature and intermediates."""
    g1, g2 = suite.g1, suite.g2
    for v, g, label in ((x1, g1, "x1"), (k1, g1, "k1"), (x2, g2, "x2"), (k2, g2, "k2")):
        if not 1 <= v < g.n:
            raise SigningError(f"{label} out of [1, n)")
    if not input_lengths_ok(len(ctx), len(msg), suite):
        raise SigningError("ctx or msg too long")
    P1, P2 = g1.mul(x1, g1.G), g2.mul(x2, g2.G)
    R1, R2 = g1.mul(k1, g1.G), g2.mul(k2, g2.G)
    h1, h2, e = transcript(suite, R1, R2, P1, P2, ctx, msg)
    c1, c2 = residues(suite, e)
    s1 = (k1 + c1 * x1) % g1.n
    s2 = (k2 + c2 * x2) % g2.n
    sig = s1.to_bytes(g1.scalar_width, "big") + s2.to_bytes(g2.scalar_width, "big") + e
    assert len(sig) == suite.sig_len
    return {
        "P1": g1.ser(P1), "P2": g2.ser(P2), "R1": g1.ser(R1), "R2": g2.ser(R2),
        "M": message_block(ctx, msg), "h1": h1, "h2": h2, "e": e,
        "c1": c1, "c2": c2, "s1": s1, "s2": s2, "sig": sig,
    }


def split_sig(suite: Suite, sig: bytes):
    w1, w2 = suite.g1.scalar_width, suite.g2.scalar_width
    return (int.from_bytes(sig[:w1], "big"),
            int.from_bytes(sig[w1:w1 + w2], "big"),
            sig[w1 + w2:])


def reconstruct(suite: Suite, P1, P2, s1: int, s2: int, e: bytes):
    """R'_i = s_i G_i - c_i P_i over decoded values (SPEC §7 step 5)."""
    g1, g2 = suite.g1, suite.g2
    c1, c2 = residues(suite, e)
    R1 = g1.add(g1.mul(s1, g1.G), g1.neg(g1.mul(c1, P1)))
    R2 = g2.add(g2.mul(s2, g2.G), g2.neg(g2.mul(c2, P2)))
    return R1, R2


def verify(suite: Suite, P1b: bytes, P2b: bytes, ctx: bytes, msg: bytes, sig: bytes,
           *, ctx_len: int | None = None, msg_len: int | None = None) -> str:
    """Return ACCEPT or the first failing reason in REASONS order.

    ctx_len/msg_len override the measured lengths, only so tests can exercise
    BadInputLength without allocating 4 GiB.
    """
    g1, g2 = suite.g1, suite.g2
    # 1. envelope length
    if len(sig) != suite.sig_len:
        return "BadLength"
    # 2. fixed offsets, canonical scalar ranges
    s1, s2, e = split_sig(suite, sig)
    if s1 >= g1.n:
        return "ScalarOutOfRange1"
    if s2 >= g2.n:
        return "ScalarOutOfRange2"
    # 3. public keys, 1 then 2 (SPEC §2)
    P1 = g1.deser(P1b)
    if P1 is None:
        return "BadPublicKey1"
    P2 = g2.deser(P2b)
    if P2 is None:
        return "BadPublicKey2"
    # 4. input-length domain (SPEC §4.2)
    cl = len(ctx) if ctx_len is None else ctx_len
    ml = len(msg) if msg_len is None else msg_len
    if not input_lengths_ok(cl, ml, suite):
        return "BadInputLength"
    # 5. reconstructed nonces, 1 then 2
    R1, R2 = reconstruct(suite, P1, P2, s1, s2, e)
    if g1.is_identity(R1):
        return "NonceIdentity1"
    if g2.is_identity(R2):
        return "NonceIdentity2"
    # 6. byte comparison of the raw challenge, never residues
    _, _, e2 = transcript(suite, R1, R2, P1, P2, ctx, msg)
    if e2 != e:
        return "ChallengeMismatch"
    return ACCEPT
