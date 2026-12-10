"""Milestone 7.6 attack experiments (TEST-ONLY). See docs/security-proof.md §7.

Each function names its variant, game and adversary capabilities, and returns
the number of hash-trial iterations it used, so scaling can be measured.
Seeds are explicit; there is no ambient randomness.

  challenge_guess_forgery     VTRUNC(b), EUF-CMA, no key, no signing queries.
                              Real curves. About 2^b trials (geometric
                              approximation; docs/security-proof.md R1).
  companion_grinding_forgery  VTRUNC(b), game L_1 (secp256k1 key x_1 leaked),
                              grinding through k_1 only: the broken component's
                              contribution, message fixed. About 2^b trials
                              (geometric approximation; docs/security-proof.md R2).
  zero_residue_forgery        V0 (SPEC v0.1), game L_2 (P-521 key x_2 leaked),
                              forges component 1 without x_1 once c_1 = 0.
                              Expected trials M / |{e : c_1 = 0}|: about n_1
                              in the toy suite and 2^255 in the real suite.

Run `python3 -I reference/attacks.py --scaling` for the scaling table quoted
in docs/security-proof.md.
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


if __name__ == "__main__":
    if "--scaling" in sys.argv:
        n = int(sys.argv[sys.argv.index("--seeds") + 1]) if "--seeds" in sys.argv else 32
        print(f"attack, bits, mean trials over {n} seeds, expected")
        for name, bits, mean, exp in scaling_table(n):
            print(f"{name}, {bits}, {mean:.0f}, {exp}")
