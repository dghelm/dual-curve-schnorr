"""Milestone 7.6 attack experiments (TEST-ONLY). See docs/attacks-and-variants.md §4.

Each function names its variant, game and adversary capabilities, and returns
the number of hash-trial iterations it used, so scaling can be measured.
Seeds are explicit; there is no ambient randomness.

  challenge_guess_forgery     VTRUNC(b), EUF-CMA, no key, no signing queries.
                              Real curves. About 2^b trials (geometric
                              approximation; docs/attacks-and-variants.md R1).
  companion_grinding_forgery  VTRUNC(b), game L_1 (secp256k1 key x_1 leaked),
                              grinding through k_1 only: the broken component's
                              contribution, message fixed. About 2^b trials
                              (geometric approximation; docs/attacks-and-variants.md R2).
  zero_residue_forgery        V0 (SPEC v0.1), game L_2 (P-521 key x_2 leaked),
                              forges component 1 without x_1 once c_1 = 0.
                              Expected trials M / |{e : c_1 = 0}|: about n_1
                              in the toy suite and 2^255 in the real suite.

  scalar_aliases              VNORANGE, SUF-CMA, one signing query, real curves.
                              Every signature has about 127 accepted aliases
                              s_2 + k n_2; zero cost (R6).
  residue_partners            VRESCMP, SUF-CMA: other 32-byte challenges with the
                              same residues. None in the real suite (R5).
  bit_flip_scan               V0: one flipped bit per byte position (130 of the
                              1,040 single-bit changes) is rejected (§3).
  digest_hit_forgery          VDIG(b) / VSRCDIG(b), section 10 (R8): qs signatures
                              on one message; grind the companion commitment until
                              its inner digest hits any signer's. SUF in L/K/B
                              (both); changed companion key in K/B (VSRCDIG only).
                              About 2^b / qs trials.
  shared_overlap_real         VSHARED, real suite: a 164-byte string that is both
                              a well-formed inner-1 input and a well-formed
                              combiner input (R7, a structural fact, not a forgery).

Run `python3 -I reference/attacks.py --scaling` for the scaling table quoted
in docs/attacks-and-variants.md §4, and `--digest` for the §10 (R8) table
(about 4 minutes with 32 seeds).
"""

from __future__ import annotations

import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dcs  # noqa: E402
import variants  # noqa: E402


def _ctr(i: int) -> bytes:
    return b"forgery-" + i.to_bytes(8, "big")


def challenge_guess_forgery(suite, P1b, P2b, bits, seed, max_trials=1 << 24):
    """Fix (s_1, s_2, c), set R_i = s_i G_i - c_i P_i, grind the message until the
    truncated combiner output equals c. Uses no secret key and no signing query."""
    v = variants.VTRUNC(bits)
    g1, g2 = suite.g1, suite.g2
    rng = random.Random(seed)
    P1, P2 = g1.deser(P1b), g2.deser(P2b)
    c = rng.randrange(2 ** bits)
    e = c.to_bytes(32, "big")
    c1, c2 = v.residues(suite, e)
    while True:
        s1, s2 = rng.randrange(g1.n), rng.randrange(g2.n)
        R1 = g1.add(g1.mul(s1, g1.G), g1.neg(g1.mul(c1, P1)))
        R2 = g2.add(g2.mul(s2, g2.G), g2.neg(g2.mul(c2, P2)))
        if not (g1.is_identity(R1) or g2.is_identity(R2)):
            break
    sig = s1.to_bytes(g1.scalar_width, "big") + s2.to_bytes(g2.scalar_width, "big") + e
    for t in range(1, max_trials + 1):
        msg = _ctr(t)
        if v.challenge(suite, R1, R2, P1, P2, b"", msg) == e:
            return msg, sig, t
    return None, None, max_trials


def companion_grinding_forgery(suite, x1, P2b, bits, seed, msg=b"fixed message", max_trials=1 << 20):
    """Game L_1: x_1 is known (secp256k1 broken). The message is fixed and only the
    broken component's nonce k_1 varies. Each trial is a fresh combiner input
    unless two nonces give the same h_1 (an H_1 collision) or the enumeration
    of k_1 cycles, which needs n_1 - 1 trials."""
    v = variants.VTRUNC(bits)
    g1, g2 = suite.g1, suite.g2
    rng = random.Random(seed)
    P1, P2 = g1.mul(x1, g1.G), g2.deser(P2b)
    c = rng.randrange(2 ** bits)
    e = c.to_bytes(32, "big")
    c1, c2 = v.residues(suite, e)
    while True:
        s2 = rng.randrange(g2.n)
        R2 = g2.add(g2.mul(s2, g2.G), g2.neg(g2.mul(c2, P2)))
        if not g2.is_identity(R2):
            break
    k1 = rng.randrange(1, g1.n)
    R1 = g1.mul(k1, g1.G)
    for t in range(1, max_trials + 1):
        if v.challenge(suite, R1, R2, P1, P2, b"", msg) == e:
            s1 = (k1 + c1 * x1) % g1.n
            sig = s1.to_bytes(g1.scalar_width, "big") + s2.to_bytes(g2.scalar_width, "big") + e
            return msg, sig, t
        k1 = k1 + 1 if k1 + 1 < g1.n else 1
        R1 = g1.add(R1, g1.G) if k1 != 1 else g1.G
    return None, None, max_trials


def zero_residue_forgery(suite, P1b, x2, seed, max_trials=1 << 22):
    """Game L_2 against SPEC v0.1: grind messages until c_1 = 0. Then s_1 = k_1
    satisfies component 1 with no knowledge of x_1."""
    g1, g2 = suite.g1, suite.g2
    rng = random.Random(seed)
    P1, P2 = g1.deser(P1b), g2.mul(x2, g2.G)
    k1, k2 = rng.randrange(1, g1.n), rng.randrange(1, g2.n)
    R1, R2 = g1.mul(k1, g1.G), g2.mul(k2, g2.G)
    for t in range(1, max_trials + 1):
        msg = _ctr(t)
        _, _, e = dcs.transcript(suite, R1, R2, P1, P2, b"", msg)
        c1, c2 = dcs.residues(suite, e)
        if c1 == 0:
            sig = (k1.to_bytes(g1.scalar_width, "big")
                   + ((k2 + c2 * x2) % g2.n).to_bytes(g2.scalar_width, "big") + e)
            return msg, sig, t
    return None, None, max_trials


def digest_hit_forgery(variant, suite, game, qs, x1, x2, seed, msg=b"repeated message",
                       max_trials=1 << 22, nonces=None, r0=None):
    """Section 10 (R8). Surviving group 2 (P-521); companion group 1 (secp256k1).

    The signer signs the same message `qs` times with fresh nonces. The adversary
    knows a companion secret, then grinds companion commitments R_1' = r G_1
    (consecutive r, one point addition per trial) until its companion inner digest
    equals the companion digest of ANY of the qs signatures. On a hit for
    signature k it reuses that signature's s_2 and e and sets s_1' = r + c_1 x.

      game "suf": x = the honest x_1 (leaked or chosen companion). The result is a
                  second, different signature on a signed message (SUF only).
      game "key": x = a fresh companion secret x_1' with P_1' = x_1' G_1. The
                  result is a signature under a changed companion key (EUF in
                  games K/B). The keyed combiner of V0/VDIG binds P_1, so it fails
                  there; it succeeds against the keyless VSRC/VSRCDIG combiner.

    Returns (forged, pk1_bytes, sig, trials, hit) where hit says whether a digest
    hit occurred (a hit can still be rejected, e.g. "key" against a keyed combiner).
    In "suf" mode the signer's own commitments are skipped (they would only replay a
    signing reply), and success requires a signature different from every reply.
    In "key" mode success requires P_1' != P_1.
    Expected trials per hit: about 2^b / qs at digest width b."""
    g1, g2 = suite.g1, suite.g2
    rng = random.Random(seed)
    P1, P2 = g1.mul(x1, g1.G), g2.mul(x2, g2.G)
    sigs, signer_R1 = [], []
    for k1, k2 in nonces or [(rng.randrange(1, g1.n), rng.randrange(1, g2.n)) for _ in range(qs)]:
        sig, _, _ = variant.sign(suite, x1, x2, k1, k2, b"", msg)
        R1 = g1.mul(k1, g1.G)
        sigs.append((sig, variant.inner_digest(suite, 1, R1, P1, b"", msg)))
        signer_R1.append(R1)
    target = {d: k for k, (_, d) in enumerate(sigs)}
    issued = {sig for sig, _ in sigs}
    own = {g1.ser(R) for R in signer_R1}
    x = x1 if game == "suf" else rng.randrange(1, g1.n)
    Pc = g1.mul(x, g1.G)
    r = r0 if r0 is not None else rng.randrange(1, g1.n)
    R = g1.mul(r, g1.G)
    for t in range(1, max_trials + 1):
        d = variant.inner_digest(suite, 1, R, Pc, b"", msg)
        if d in target and not (game == "suf" and g1.ser(R) in own):
            sig, _ = sigs[target[d]]
            _, s2, e = dcs.split_sig(suite, sig)
            c1, _ = variant.residues(suite, e)
            s1 = (r + c1 * x) % g1.n
            forged = s1.to_bytes(g1.scalar_width, "big") + s2.to_bytes(g2.scalar_width, "big") + e
            ok = variant.verify(suite, g1.ser(Pc), g2.ser(P2), b"", msg, forged) == dcs.ACCEPT
            fresh = forged not in issued if game == "suf" else Pc != P1
            return ok and fresh, g1.ser(Pc), forged, t, True
        r = r + 1 if r + 1 < g1.n else 1
        R = g1.add(R, g1.G) if r != 1 else g1.G
    return False, g1.ser(Pc), None, max_trials, False


def scalar_aliases(suite, sig):
    """VNORANGE: other fixed-width encodings s_i + k n_i of the same response scalars."""
    g1, g2 = suite.g1, suite.g2
    s1, s2, e = dcs.split_sig(suite, sig)
    out = []
    for i, (s, g) in enumerate(((s1, g1), (s2, g2)), 1):
        k = 1
        while s + k * g.n < 256 ** g.scalar_width:
            t = s + k * g.n
            if i == 1:
                out.append(t.to_bytes(g1.scalar_width, "big") + s2.to_bytes(g2.scalar_width, "big") + e)
            else:
                out.append(s1.to_bytes(g1.scalar_width, "big") + t.to_bytes(g2.scalar_width, "big") + e)
            k += 1
    return out


def residue_partners(suite, e: bytes, limit=8):
    """32-byte strings e' != e with the same (c_1, c_2) as e. The joint residue map
    is periodic with period lcm(n_1, n_2) = n_1 n_2 (distinct primes)."""
    period = suite.g1.n * suite.g2.n
    c = int.from_bytes(e, "big")
    out = []
    start = c % period
    for v in range(start, 2 ** 256, period):
        if v != c:
            out.append(v.to_bytes(32, "big"))
            if len(out) >= limit:
                break
    return out


def bit_flip_scan(suite, P1b, P2b, ctx, msg, sig, verifier):
    """Flip one bit in each byte position (bit b % 8 of byte b). Return the
    positions whose flipped signature is accepted (expected: none)."""
    accepted = []
    for pos in range(len(sig)):
        bad = bytearray(sig)
        bad[pos] ^= 1 << (pos % 8)
        if verifier(suite, P1b, P2b, ctx, msg, bytes(bad)) == dcs.ACCEPT:
            accepted.append(pos)
    return accepted


def shared_overlap_real(max_k=1 << 12, max_tweak=1 << 12):
    """Return a 164-byte string X with two parses (real suite, VSHARED):
      inner 1:  ser_1 R_1 (33) || ser_1 Q (33) || len ctx (4) || ctx || len m (8) || m,
                with |ctx| = 40 and |m| = 46;
      combiner: ser_1 R_1 (33) || ser_2 P_2 (67) || h_1 (32) || h_2 (32).
    The combiner's ser_2 P_2 is ser_1 Q || 00000028 || ctx[0:30]. It is a point
    encoding only if Q's x-coordinate starts with 0x00 or 0x01 (so x < p_2) and
    the 66-byte x lifts on P-521; ctx[0:30] is ground for the second condition.
    """
    g1, g2 = dcs.SECP256K1, dcs.P521
    R1 = g1.ser(g1.mul(7, g1.G))
    for k in range(1, max_k):
        Qb = g1.ser(g1.mul(k, g1.G))
        if Qb[1] > 1:
            continue
        for t in range(max_tweak):
            ctx = t.to_bytes(30, "big") + bytes(10)
            p2 = Qb + (40).to_bytes(4, "big") + ctx[:30]
            if g2.deser(p2) is None:
                continue
            m = bytes(46)
            X = R1 + Qb + (40).to_bytes(4, "big") + ctx + (46).to_bytes(8, "big") + m
            assert len(X) == 164 and X[33:100] == p2
            return {"X": X, "R1": R1, "Q": Qb, "ctx": ctx, "msg": m, "P2": p2, "k": k, "tweak": t}
    return None


def scaling_table(seeds=32):
    """Mean trials per success for the real-suite truncation attacks."""
    o = dcs.sign(dcs.REAL, 0x1234567, 0x7654321, 11, 13, b"", b"victim")
    rows = []
    for bits in (4, 8, 12, 16):
        ts = [challenge_guess_forgery(dcs.REAL, o["P1"], o["P2"], bits, seed=s)[2] for s in range(seeds)]
        rows.append(("challenge_guess", bits, sum(ts) / len(ts), 2 ** bits))
    for bits in (4, 8, 10):
        ts = [companion_grinding_forgery(dcs.REAL, 0x1234567, o["P2"], bits, seed=s)[2] for s in range(seeds)]
        rows.append(("companion_grinding", bits, sum(ts) / len(ts), 2 ** bits))
    t = dcs.sign(dcs.TOY, 1234, 98765, 5, 7, b"", b"victim")
    ts = [zero_residue_forgery(dcs.TOY, t["P1"], 98765, seed=s)[2] for s in range(seeds)]
    rows.append(("zero_residue (toy)", 0, sum(ts) / len(ts), dcs.TOY1.n))
    return rows


def digest_table(seeds=32, bits=16):
    """Section 10 (R8): mean trials per hit and acceptance, real curves, b-bit digests."""
    rows = []
    for name, v, game in (("SUF", variants.VDIG(bits), "suf"), ("SUF", variants.VSRCDIG(bits), "suf"),
                          ("changed key", variants.VSRCDIG(bits), "key"),
                          ("changed key", variants.VDIG(bits), "key")):
        for qs in ((1, 4, 16) if v.kind == "srcdig" or game == "suf" else (16,)):
            rs = [digest_hit_forgery(v, dcs.REAL, game, qs, 0x1234567, 0x7654321, seed=s)
                  for s in range(seeds)]
            rows.append((name, v.name, qs, sum(r[3] for r in rs) / seeds, 2 ** bits / qs,
                         sum(r[4] for r in rs), sum(r[0] for r in rs)))
    return rows


if __name__ == "__main__":
    if "--scaling" in sys.argv:
        n = int(sys.argv[sys.argv.index("--seeds") + 1]) if "--seeds" in sys.argv else 32
        print(f"attack, bits, mean trials over {n} seeds, expected")
        for name, bits, mean, exp in scaling_table(n):
            print(f"{name}, {bits}, {mean:.0f}, {exp}")
    if "--digest" in sys.argv:
        n = int(sys.argv[sys.argv.index("--seeds") + 1]) if "--seeds" in sys.argv else 32
        print(f"game, variant, qs, mean trials over {n} seeds, 2^b/qs, hits, accepted")
        for game, name, qs, mean, exp, hits, ok in digest_table(n):
            print(f"{game}, {name}, {qs}, {mean:.0f}, {exp:.0f}, {hits}, {ok}")
