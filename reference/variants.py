"""Frozen construction variants for milestone 7.6 (TEST-ONLY).

Each variant changes exactly what its definition in docs/attacks-and-variants.md
§2 says, and nothing else. Everything not named reuses SPEC v0.1 via dcs.py:
groups, encodings, scalar widths, the key decoding rules and verify order
(steps 1-6). A variant may add one step, "ChallengeInvalid", after step 2.

  V0        SPEC v0.1 itself.
  VSRC      the source post's shared-hash construction: one untagged SHA-256 h,
            e_1 = h(ser R_1 || ser P_1 || m), e_2 = h(ser R_2 || ser P_2 || m),
            e = h(e_1 || e_2). No tags, ctx, suite ID, length prefixes or keys in
            the combiner. ctx must be empty.
  VNOKEY    SPEC v0.1, but the combiner is H_c(h_1 || h_2): keys only in inner hashes.
  VRED      SPEC v0.1, but the transmitted challenge is e = int(H_c(...)) mod n_1
            (32 bytes) and c_1 = c_2 = int(e): one common challenge domain [0, n_1).
  VTRUNC(b) SPEC v0.1, but the challenge is the top b bits of H_c(...), sent as a
            32-byte integer < 2^b; c_i = c mod n_i.
  VZREJ     SPEC v0.1, plus rejection of c_1 = 0 or c_2 = 0 (ChallengeInvalid).

Added 2026-12-11 (frozen before the experiments that use them):
  VSHARED   SPEC v0.1 byte strings, but all three roles use one untagged SHA-256:
            H_1 = H_2 = H_c = h. Isolates the post's single shared hash.
  VNORANGE  SPEC v0.1, but Verify step 2 has no canonical range check: s_i is any
            fixed-width integer and the reconstruction uses s_i mod n_i.
  VRESCMP   SPEC v0.1, but Verify step 6 compares residues (c_1, c_2) of the
            recomputed challenge with those of the transmitted e, not bytes.

Added later on 2026-12-11, after Delving post 5 (frozen before the experiments):
  VFLAT     SPEC v0.1 without inner digests: e = H_{SID||"/flat"}(ser_1 R_1 ||
            ser_2 R_2 || ser_1 P_1 || ser_2 P_2 || M). Domain overhead 276 / 88.
  VFLATSRC  post 5 read literally: e = SHA-256(ser_1 R_1 || ser_2 R_2 ||
            ser_1 P_1 || ser_2 P_2 || m); no tag, ctx must be empty.

Added still later on 2026-12-11, for section 10 (frozen before the experiments):
  VDIG(b)    SPEC v0.1, but each inner digest is cut to its first b/8 bytes before
             the combiner: e = H_c(ser P_1 || ser P_2 || h_1[:b/8] || h_2[:b/8]).
  VSRCDIG(b) VSRC with e = h(e_1[:b/8] || e_2[:b/8]).
  Test-only scaling devices: b = 256 gives V0 and VSRC.
"""

from __future__ import annotations

from dataclasses import dataclass, field

import dcs

CHALLENGE_INVALID = "ChallengeInvalid"
CONTEXT_UNSUPPORTED = "ContextUnsupported"


@dataclass(frozen=True)
class Variant:
    name: str
    kind: str
    bits: int = 256
    notes: tuple = field(default_factory=tuple)

    # -- challenge derivation --------------------------------------------
    def inner_digest(self, suite, role: int, R, P, ctx: bytes, msg: bytes) -> bytes:
        """The role-`role` inner digest as it enters the combiner (nested kinds only)."""
        g = suite.g1 if role == 1 else suite.g2
        if self.kind in ("src", "srcdig"):
            h = dcs.sha256(g.ser(R) + g.ser(P) + msg)
        elif self.kind in ("v0", "dig"):
            tag = suite.tag1 if role == 1 else suite.tag2
            h = dcs.tagged_hash(tag, g.ser(R) + g.ser(P) + dcs.message_block(ctx, msg))
        else:
            raise ValueError(f"{self.name} has no inner digest")
        return h[: self.bits // 8] if self.kind in ("dig", "srcdig") else h

    def combine(self, suite, P1, P2, h1: bytes, h2: bytes) -> bytes:
        if self.kind in ("src", "srcdig"):
            return dcs.sha256(h1 + h2)
        return dcs.tagged_hash(suite.tagc, suite.g1.ser(P1) + suite.g2.ser(P2) + h1 + h2)

    def challenge(self, suite, R1, R2, P1, P2, ctx: bytes, msg: bytes) -> bytes:
        g1, g2 = suite.g1, suite.g2
        if self.kind in ("dig", "srcdig"):
            return self.combine(suite, P1, P2, self.inner_digest(suite, 1, R1, P1, ctx, msg),
                                self.inner_digest(suite, 2, R2, P2, ctx, msg))
        if self.kind == "src":
            e1 = dcs.sha256(g1.ser(R1) + g1.ser(P1) + msg)
            e2 = dcs.sha256(g2.ser(R2) + g2.ser(P2) + msg)
            return dcs.sha256(e1 + e2)
        if self.kind == "shared":
            M = dcs.message_block(ctx, msg)
            h1 = dcs.sha256(g1.ser(R1) + g1.ser(P1) + M)
            h2 = dcs.sha256(g2.ser(R2) + g2.ser(P2) + M)
            return dcs.sha256(g1.ser(P1) + g2.ser(P2) + h1 + h2)
        if self.kind == "flat":
            M = dcs.message_block(ctx, msg)
            return dcs.tagged_hash(suite.sid + b"/flat",
                                   g1.ser(R1) + g2.ser(R2) + g1.ser(P1) + g2.ser(P2) + M)
        if self.kind == "flatsrc":
            return dcs.sha256(g1.ser(R1) + g2.ser(R2) + g1.ser(P1) + g2.ser(P2) + msg)
        if self.kind == "nokey":  # inner digests only; V0's keyed combiner is never evaluated
            h1, h2 = dcs.inner_digests(suite, R1, R2, P1, P2, ctx, msg)
            return dcs.tagged_hash(suite.tagc, h1 + h2)
        _, _, e = dcs.transcript(suite, R1, R2, P1, P2, ctx, msg)
        if self.kind == "red":
            return (int.from_bytes(e, "big") % g1.n).to_bytes(32, "big")
        if self.kind == "trunc":
            return (int.from_bytes(e, "big") >> (256 - self.bits)).to_bytes(32, "big")
        return e  # v0, zrej, norange, rescmp

    def no_context(self) -> bool:
        return self.kind in ("src", "flatsrc", "srcdig")

    def lengths_ok(self, suite, ctx_len: int, msg_len: int) -> bool:
        """v0.1's domain; the flat variants use their own single-input overhead."""
        if self.kind not in ("flat", "flatsrc"):
            return dcs.input_lengths_ok(ctx_len, msg_len, suite)
        overhead = 64 + 2 * (suite.g1.point_width + suite.g2.point_width) + 12
        return (dcs.input_lengths_ok(ctx_len, msg_len)
                and ctx_len + msg_len + overhead <= dcs.SHA256_MAX_INPUT)

    def residues(self, suite, e: bytes):
        return dcs.residues(suite, e)  # red: e < n_1 < n_2, so c_1 = c_2 = int(e)

    def challenge_valid(self, suite, e: bytes) -> bool:
        c = int.from_bytes(e, "big")
        if self.kind == "red":
            return c < suite.g1.n
        if self.kind == "trunc":
            return c < 2 ** self.bits
        if self.kind == "zrej":
            c1, c2 = dcs.residues(suite, e)
            return c1 != 0 and c2 != 0
        return True

    # -- sign / verify -----------------------------------------------------
    def sign(self, suite, x1, x2, k1, k2, ctx: bytes, msg: bytes):
        """Return the signature, or None if signing must refuse (incl. VZREJ c_i = 0)."""
        g1, g2 = suite.g1, suite.g2
        if self.no_context() and ctx:
            raise dcs.SigningError(f"{self.name} has no context")
        for v, g in ((x1, g1), (k1, g1), (x2, g2), (k2, g2)):
            if not 1 <= v < g.n:
                raise dcs.SigningError("scalar out of [1, n)")
        if not self.lengths_ok(suite, len(ctx), len(msg)):
            raise dcs.SigningError("input length")
        P1, P2 = g1.mul(x1, g1.G), g2.mul(x2, g2.G)
        R1, R2 = g1.mul(k1, g1.G), g2.mul(k2, g2.G)
        e = self.challenge(suite, R1, R2, P1, P2, ctx, msg)
        if not self.challenge_valid(suite, e):
            return None
        c1, c2 = self.residues(suite, e)
        s1, s2 = (k1 + c1 * x1) % g1.n, (k2 + c2 * x2) % g2.n
        return (s1.to_bytes(g1.scalar_width, "big") + s2.to_bytes(g2.scalar_width, "big") + e,
                g1.ser(P1), g2.ser(P2))

    def verify(self, suite, P1b, P2b, ctx: bytes, msg: bytes, sig: bytes) -> str:
        g1, g2 = suite.g1, suite.g2
        if len(sig) != suite.sig_len:
            return "BadLength"
        s1, s2, e = dcs.split_sig(suite, sig)
        if self.kind == "norange":
            s1, s2 = s1 % g1.n, s2 % g2.n
        if s1 >= g1.n:
            return "ScalarOutOfRange1"
        if s2 >= g2.n:
            return "ScalarOutOfRange2"
        if not self.challenge_valid(suite, e):
            return CHALLENGE_INVALID
        P1 = g1.deser(P1b)
        if P1 is None:
            return "BadPublicKey1"
        P2 = g2.deser(P2b)
        if P2 is None:
            return "BadPublicKey2"
        if self.no_context() and ctx:
            return CONTEXT_UNSUPPORTED
        if not self.lengths_ok(suite, len(ctx), len(msg)):
            return "BadInputLength"
        c1, c2 = self.residues(suite, e)
        R1 = g1.add(g1.mul(s1, g1.G), g1.neg(g1.mul(c1, P1)))
        R2 = g2.add(g2.mul(s2, g2.G), g2.neg(g2.mul(c2, P2)))
        if g1.is_identity(R1):
            return "NonceIdentity1"
        if g2.is_identity(R2):
            return "NonceIdentity2"
        e2 = self.challenge(suite, R1, R2, P1, P2, ctx, msg)
        if self.kind == "rescmp":
            if self.residues(suite, e2) != (c1, c2):
                return "ChallengeMismatch"
        elif e2 != e:
            return "ChallengeMismatch"
        return dcs.ACCEPT


def sha256_blocks(n: int) -> int:
    """SHA-256 compression calls for an n-byte input (FIPS 180-4 padding)."""
    return (n + 9 + 63) // 64


def challenge_blocks(kind: str, suite, ctx_len: int, msg_len: int) -> int:
    """Compression calls to compute one challenge, given cached tag digests
    SHA-256(tag): each tagged hash's 64-byte tag prefix block is counted, but the
    one-block SHA-256(tag) computation itself is not (dcs.tagged_hash recomputes
    it per call; a cached midstate after the prefix would save one more per hash)."""
    w1, w2 = suite.g1.point_width, suite.g2.point_width
    L = 12 + ctx_len + msg_len  # SPEC message block M
    if kind == "v0":
        return (sha256_blocks(64 + 2 * w1 + L) + sha256_blocks(64 + 2 * w2 + L)
                + sha256_blocks(64 + w1 + w2 + 64))
    if kind == "flat":
        return sha256_blocks(64 + 2 * (w1 + w2) + L)
    raise ValueError(kind)


V0 = Variant("V0", "v0")
VSRC = Variant("VSRC", "src")
VNOKEY = Variant("VNOKEY", "nokey")
VRED = Variant("VRED", "red")
VZREJ = Variant("VZREJ", "zrej")
VSHARED = Variant("VSHARED", "shared")
VNORANGE = Variant("VNORANGE", "norange")
VRESCMP = Variant("VRESCMP", "rescmp")
VFLAT = Variant("VFLAT", "flat")
VFLATSRC = Variant("VFLATSRC", "flatsrc")


def VTRUNC(bits: int) -> Variant:
    assert 1 <= bits <= 256
    return Variant(f"VTRUNC{bits}", "trunc", bits=bits)


def VDIG(bits: int) -> Variant:
    assert bits % 8 == 0 and 8 <= bits <= 256
    return Variant(f"VDIG{bits}", "dig", bits=bits)


def VSRCDIG(bits: int) -> Variant:
    assert bits % 8 == 0 and 8 <= bits <= 256
    return Variant(f"VSRCDIG{bits}", "srcdig", bits=bits)


ALL_FIXED = (V0, VSRC, VNOKEY, VRED, VZREJ, VSHARED, VNORANGE, VRESCMP, VFLAT, VFLATSRC)
