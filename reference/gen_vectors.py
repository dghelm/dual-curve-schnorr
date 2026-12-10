"""Generate vectors/{toy,real,hash}.json from the reference implementation.

Usage: python3 -I reference/gen_vectors.py [--check] [--out DIR]

Deterministic: fixed small fixture keys and nonces, no randomness. With
--check, regenerate in memory and fail if the files on disk differ.
Every negative vector's expected reason is asserted against an independent
expectation written below, then recomputed by dcs.verify; the two must agree.
"""

from __future__ import annotations

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import dcs  # noqa: E402

GENERATOR = "reference/gen_vectors.py"
STATUS = "final for SPEC v0.1"

# Fixed fixtures. Small integers, chosen by hand. Not wallet material.
FIXTURES = {
    "toy": [
        dict(id="toy-basic", x1=1234, x2=987654321, k1=4321, k2=123456789, ctx=b"", msg=b""),
        dict(id="toy-ctx-msg", x1=2, x2=3, k1=5, k2=7, ctx=b"dcs-test", msg=b"hello"),
        dict(id="toy-max-scalars", x1=65520, x2=4294967290, k1=65520, k2=4294967290,
             ctx=b"boundary", msg=b"n-1 keys and nonces"),
        dict(id="toy-min-scalars", x1=1, x2=1, k1=1, k2=1, ctx=b"boundary", msg=b"unit keys and nonces"),
        dict(id="toy-long-msg", x1=40000, x2=3000000000, k1=111, k2=222,
             ctx=bytes(range(70)), msg=bytes((i * 7) & 0xFF for i in range(300))),
    ],
    "real": [
        dict(id="real-basic", x1=1, x2=1, k1=2, k2=2, ctx=b"", msg=b""),
        dict(id="real-ctx-msg", x1=3, x2=5, k1=7, k2=11, ctx=b"dcs-test", msg=b"hello"),
        dict(id="real-max-scalars", x1=dcs.SECP256K1.n - 1, x2=dcs.P521.n - 1,
             k1=dcs.SECP256K1.n - 1, k2=dcs.P521.n - 1, ctx=b"boundary", msg=b"n-1 keys and nonces"),
        dict(id="real-mixed", x1=0x1234567890ABCDEF, x2=0xFEDCBA0987654321, k1=0xC0FFEE, k2=0xBADC0DE,
             ctx=b"boundary", msg=b"small fixture keys"),
        dict(id="real-long-msg", x1=12345, x2=67890, k1=13579, k2=24680,
             ctx=bytes(range(70)), msg=bytes((i * 7) & 0xFF for i in range(300))),
    ],
}


def hx(b: bytes) -> str:
    return b.hex()


def ibytes(v: int, w: int) -> bytes:
    return v.to_bytes(w, "big")


def make_positive(suite, f):
    out = dcs.sign(suite, f["x1"], f["x2"], f["k1"], f["k2"], f["ctx"], f["msg"])
    assert dcs.verify(suite, out["P1"], out["P2"], f["ctx"], f["msg"], out["sig"]) == dcs.ACCEPT
    return {
        "id": f["id"],
        "x1": str(f["x1"]), "x2": str(f["x2"]), "k1": str(f["k1"]), "k2": str(f["k2"]),
        "ctx": hx(f["ctx"]), "msg": hx(f["msg"]),
        "P1": hx(out["P1"]), "P2": hx(out["P2"]), "R1": hx(out["R1"]), "R2": hx(out["R2"]),
        "M": hx(out["M"]),
        "h1": hx(out["h1"]), "h2": hx(out["h2"]), "e": hx(out["e"]),
        "c1": str(out["c1"]), "c2": str(out["c2"]),
        "s1": str(out["s1"]), "s2": str(out["s2"]),
        "sig": hx(out["sig"]),
    }, out


class NegBuilder:
    def __init__(self, suite):
        self.suite = suite
        self.items = []

    def add(self, id_, derived_from, mutation, P1, P2, ctx, msg, sig, expected, **annotations):
        got = dcs.verify(self.suite, P1, P2, ctx, msg, sig)
        if got != expected:
            raise AssertionError(f"{id_}: expected {expected}, reference verify gave {got}")
        item = {
            "id": id_, "derived_from": derived_from, "mutation": mutation,
            "P1": hx(P1), "P2": hx(P2), "ctx": hx(ctx), "msg": hx(msg), "sig": hx(sig),
            "expected": expected,
        }
        if annotations:
            item["annotations"] = {k: (hx(v) if isinstance(v, bytes) else str(v))
                                   for k, v in annotations.items()}
        self.items.append(item)


def find_invalid_x(curve, start=0):
    """Smallest x >= start with no point on the curve."""
    x = start
    while curve.lift_x(x, 0) is not None:
        x += 1
    return x


def find_valid_x(curve, start=0):
    x = start
    while curve.lift_x(x, 0) is None:
        x += 1
    return x


def sig_with(suite, s1=None, s2=None, e=None, base=None):
    b1, b2, be = dcs.split_sig(suite, base)
    s1 = b1 if s1 is None else s1
    s2 = b2 if s2 is None else s2
    e = be if e is None else e
    return ibytes(s1, suite.g1.scalar_width) + ibytes(s2, suite.g2.scalar_width) + e


def common_negatives(nb, suite, fx, outs, other_suite_sig, other_suite_keys):
    g1, g2 = suite.g1, suite.g2
    n1, n2 = g1.n, g2.n
    f0, o0 = fx[0], outs[0]
    f1, o1 = fx[1], outs[1]
    base = o1  # the fixture with non-empty ctx and msg
    fb = f1
    P1, P2, ctx, msg, sig = base["P1"], base["P2"], fb["ctx"], fb["msg"], base["sig"]
    bid = fb["id"]
    w1, w2 = g1.scalar_width, g2.scalar_width

    # Step 1: envelope length.
    nb.add(f"{suite.name}-truncated-1", bid, "signature truncated by one byte",
           P1, P2, ctx, msg, sig[:-1], "BadLength")
    nb.add(f"{suite.name}-extended-1", bid, "signature extended by one zero byte",
           P1, P2, ctx, msg, sig + b"\x00", "BadLength")
    nb.add(f"{suite.name}-empty-sig", bid, "empty signature", P1, P2, ctx, msg, b"", "BadLength")
    nb.add(f"{suite.name}-other-suite-sig", "other suite", "a valid signature of the other suite, with that suite's keys, verified under this suite",
           other_suite_keys[0], other_suite_keys[1], other_suite_sig[1], other_suite_sig[2],
           other_suite_sig[0], "BadLength")

    # Step 2: scalar ranges, using the actual group orders.
    nb.add(f"{suite.name}-s1-eq-n1", bid, "s1 replaced by n1", P1, P2, ctx, msg,
           sig_with(suite, s1=n1, base=sig), "ScalarOutOfRange1", s1=n1)
    nb.add(f"{suite.name}-s1-max", bid, "s1 replaced by 2^(8*w1)-1", P1, P2, ctx, msg,
           sig_with(suite, s1=256**w1 - 1, base=sig), "ScalarOutOfRange1")
    if base["s1"] + n1 < 256**w1:
        nb.add(f"{suite.name}-s1-plus-n1", bid, "s1 replaced by the non-canonical alias s1+n1",
               P1, P2, ctx, msg, sig_with(suite, s1=base["s1"] + n1, base=sig), "ScalarOutOfRange1")
    nb.add(f"{suite.name}-s2-eq-n2", bid, "s2 replaced by n2", P1, P2, ctx, msg,
           sig_with(suite, s2=n2, base=sig), "ScalarOutOfRange2", s2=n2)
    nb.add(f"{suite.name}-s2-max", bid, "s2 replaced by 2^(8*w2)-1", P1, P2, ctx, msg,
           sig_with(suite, s2=256**w2 - 1, base=sig), "ScalarOutOfRange2")
    if base["s2"] + n2 < 256**w2:
        nb.add(f"{suite.name}-s2-plus-n2", bid, "s2 replaced by the non-canonical alias s2+n2",
               P1, P2, ctx, msg, sig_with(suite, s2=base["s2"] + n2, base=sig), "ScalarOutOfRange2")
    nb.add(f"{suite.name}-both-scalars-out", bid, "s1=n1 and s2=n2: precedence goes to component 1",
           P1, P2, ctx, msg, sig_with(suite, s1=n1, s2=n2, base=sig), "ScalarOutOfRange1")
    # n_i - 1 is a valid scalar encoding but not an accepting signature here.
    nb.add(f"{suite.name}-s1-eq-n1-minus-1", bid, "s1 replaced by n1-1: in range, so the verifier reaches the challenge check",
           P1, P2, ctx, msg, sig_with(suite, s1=n1 - 1, base=sig), "ChallengeMismatch")
    nb.add(f"{suite.name}-s2-eq-n2-minus-1", bid, "s2 replaced by n2-1: in range, so the verifier reaches the challenge check",
           P1, P2, ctx, msg, sig_with(suite, s2=n2 - 1, base=sig), "ChallengeMismatch")
    nb.add(f"{suite.name}-s1-zero", bid, "s1 replaced by 0 (in range)", P1, P2, ctx, msg,
           sig_with(suite, s1=0, base=sig), "ChallengeMismatch")
    nb.add(f"{suite.name}-bad-scalar-and-key", bid, "s1=n1 and P1 invalid: scalar range is checked before keys",
           b"\x00" * len(P1), P2, ctx, msg, sig_with(suite, s1=n1, base=sig), "ScalarOutOfRange1")

    # Step 3: public keys.
    nb.add(f"{suite.name}-keys-swapped", bid, "P1 and P2 swapped (widths differ, P1 fails first)",
           P2, P1, ctx, msg, sig, "BadPublicKey1")
    nb.add(f"{suite.name}-P1-zero-bytes", bid, "P1 replaced by all-zero bytes of the right width",
           b"\x00" * len(P1), P2, ctx, msg, sig, "BadPublicKey1")
    nb.add(f"{suite.name}-P2-zero-bytes", bid, "P2 replaced by all-zero bytes of the right width",
           P1, b"\x00" * len(P2), ctx, msg, sig, "BadPublicKey2")
    nb.add(f"{suite.name}-P1-truncated", bid, "P1 truncated by one byte", P1[:-1], P2, ctx, msg, sig, "BadPublicKey1")
    nb.add(f"{suite.name}-P2-extended", bid, "P2 extended by one byte", P1, P2 + b"\x00", ctx, msg, sig, "BadPublicKey2")
    nb.add(f"{suite.name}-both-keys-bad", bid, "both keys invalid: component 1 reported",
           b"\x00" * len(P1), b"\x00" * len(P2), ctx, msg, sig, "BadPublicKey1")

    # Step 4: reconstructed nonce is the identity. s_i = c_i x_i makes R'_i = O.
    c1, c2 = dcs.residues(suite, base["e"])
    nb.add(f"{suite.name}-nonce-identity-1", bid, "s1 replaced by c1*x1 mod n1, so R'1 = s1 G1 - c1 P1 is the identity",
           P1, P2, ctx, msg, sig_with(suite, s1=(c1 * fb["x1"]) % n1, base=sig), "NonceIdentity1")
    nb.add(f"{suite.name}-nonce-identity-2", bid, "s2 replaced by c2*x2 mod n2, so R'2 is the identity",
           P1, P2, ctx, msg, sig_with(suite, s2=(c2 * fb["x2"]) % n2, base=sig), "NonceIdentity2")
    nb.add(f"{suite.name}-nonce-identity-both", bid, "both reconstructed nonces are the identity: component 1 reported",
           P1, P2, ctx, msg, sig_with(suite, s1=(c1 * fb["x1"]) % n1, s2=(c2 * fb["x2"]) % n2, base=sig),
           "NonceIdentity1")
    nb.add(f"{suite.name}-zero-challenge-zero-s", bid, "e = 0 (c1 = c2 = 0) and s1 = s2 = 0, so R'1 = 0*G1 is the identity",
           P1, P2, ctx, msg, sig_with(suite, s1=0, s2=0, e=bytes(32), base=sig), "NonceIdentity1")

    # Step 5: challenge mismatch through binding.
    nb.add(f"{suite.name}-wrong-msg", bid, "one byte appended to the message", P1, P2, ctx, msg + b"!", sig, "ChallengeMismatch")
    nb.add(f"{suite.name}-wrong-ctx", bid, "context changed", P1, P2, ctx + b"!", msg, sig, "ChallengeMismatch")
    nb.add(f"{suite.name}-empty-ctx", bid, "context replaced by the empty string", P1, P2, b"", msg, sig, "ChallengeMismatch")
    nb.add(f"{suite.name}-ctx-msg-boundary", bid, "last byte of ctx moved to the front of msg (same concatenation, different length prefixes)",
           P1, P2, ctx[:-1], ctx[-1:] + msg, sig, "ChallengeMismatch")
    nb.add(f"{suite.name}-wrong-P1", bid, "P1 replaced by another valid key (from fixture 0)",
           o0["P1"], P2, ctx, msg, sig, "ChallengeMismatch")
    nb.add(f"{suite.name}-wrong-P2", bid, "P2 replaced by another valid key (from fixture 0)",
           P1, o0["P2"], ctx, msg, sig, "ChallengeMismatch")
    neg_P1 = g1.ser(g1.neg(g1.deser(P1)))
    nb.add(f"{suite.name}-negated-P1", bid, "P1 replaced by -P1 (for real curves: flipped SEC1 parity byte)",
           neg_P1, P2, ctx, msg, sig, "ChallengeMismatch")
    s1b, s2b, eb = dcs.split_sig(suite, o0["sig"])
    nb.add(f"{suite.name}-substituted-s1", bid, "s1 taken from fixture 0's valid signature",
           P1, P2, ctx, msg, sig_with(suite, s1=s1b, base=sig), "ChallengeMismatch")
    nb.add(f"{suite.name}-substituted-s2", bid, "s2 taken from fixture 0's valid signature",
           P1, P2, ctx, msg, sig_with(suite, s2=s2b, base=sig), "ChallengeMismatch")
    nb.add(f"{suite.name}-substituted-e", bid, "e taken from fixture 0's valid signature",
           P1, P2, ctx, msg, sig_with(suite, e=eb, base=sig), "ChallengeMismatch")
    flipped = bytes([base["e"][0] ^ 0x80]) + base["e"][1:]
    nb.add(f"{suite.name}-e-bit-flip", bid, "top bit of e flipped", P1, P2, ctx, msg,
           sig_with(suite, e=flipped, base=sig), "ChallengeMismatch")
    nb.add(f"{suite.name}-zero-challenge", bid, "e = 0 (c1 = c2 = 0) with s_i = k_i, so R'_i = R_i but e is not the hash",
           P1, P2, ctx, msg, sig_with(suite, s1=fb["k1"], s2=fb["k2"], e=bytes(32), base=sig), "ChallengeMismatch")
    # Re-signing with the other fixture's signature on this message.
    other = outs[0]
    nb.add(f"{suite.name}-sig-for-other-key", f0["id"], "fixture 0's valid signature presented with fixture 1's keys, ctx and msg",
           P1, P2, ctx, msg, other["sig"], "ChallengeMismatch")
    return base, fb


def coincident_c1_negatives(nb, suite, base, fb):
    """Distinct 256-bit challenges with the same residue c1 (SPEC §5, §8)."""
    g1, g2 = suite.g1, suite.g2
    n1, n2 = g1.n, g2.n
    P1, P2, ctx, msg = base["P1"], base["P2"], fb["ctx"], fb["msg"]
    bid = fb["id"]
    x1, x2, k1, k2 = fb["x1"], fb["x2"], fb["k1"], fb["k2"]
    Pt1, Pt2 = g1.deser(P1), g2.deser(P2)

    def forged_pair(c):
        """s_i = k_i + c_i x_i for an externally chosen c, so R'_i = R_i."""
        e = ibytes(c, 32)
        c1, c2 = c % n1, c % n2
        s1 = (k1 + c1 * x1) % n1
        s2 = (k2 + c2 * x2) % n2
        sig = ibytes(s1, g1.scalar_width) + ibytes(s2, g2.scalar_width) + e
        R1, R2 = dcs.reconstruct(suite, Pt1, Pt2, s1, s2, e)
        return sig, c1, c2, R1, R2

    for ca, label in ((0, "0"), (5, "5")):
        cb = ca + n1
        assert cb < 2**256
        sa, a1, a2, Ra1, Ra2 = forged_pair(ca)
        sb, b1, b2, Rb1, Rb2 = forged_pair(cb)
        assert a1 == b1 and ibytes(ca, 32) != ibytes(cb, 32)
        assert Ra1 == Rb1 and g1.ser(Ra1) == base["R1"]
        if suite.name == "real":
            assert b2 == cb and a2 == ca and b2 != a2  # c2 = c in the real suite
        for c, s, c1v, c2v, R2 in ((ca, sa, a1, a2, Ra2), (cb, sb, b1, b2, Rb2)):
            nb.add(f"{suite.name}-coincident-c1-{label}-{'a' if c == ca else 'b'}", bid,
                   f"challenge c = {'' if c == ca else 'n1 + '}{label}; challenges c={label} and c=n1+{label} share c1; "
                   f"s_i = k_i + c_i x_i, so R'1 equals the honest R1 for both; neither e is the transcript hash",
                   P1, P2, ctx, msg, s, "ChallengeMismatch",
                   c=c, c1=c1v, c2=c2v, R1_reconstructed=g1.ser(Rb1), R2_reconstructed=g2.ser(R2))

    # The honest hashed challenge and a distinct partner with the same c1.
    c = int.from_bytes(base["e"], "big")
    partners = []
    if c >= n1:
        partners.append(("minus-n1", c - n1))
    if c + n1 < 2**256:
        partners.append(("plus-n1", c + n1))
    nn = n1 * n2
    if suite.name == "toy":
        partners.append(("minus-n1n2" if c >= nn else "plus-n1n2", c - nn if c >= nn else c + nn))
    for label, cp in partners:
        e2 = ibytes(cp, 32)
        c1p, c2p = cp % n1, cp % n2
        assert c1p == base["c1"] and e2 != base["e"]
        s1, s2, _ = dcs.split_sig(suite, base["sig"])
        sig = ibytes(s1, g1.scalar_width) + ibytes(s2, g2.scalar_width) + e2
        R1, R2 = dcs.reconstruct(suite, Pt1, Pt2, s1, s2, e2)
        assert g1.ser(R1) == base["R1"]
        both = c2p == base["c2"]
        _, _, e_re = dcs.transcript(suite, R1, R2, Pt1, Pt2, ctx, msg)
        if both:
            assert g2.ser(R2) == base["R2"] and e_re == base["e"]
        else:
            assert g2.ser(R2) != base["R2"] and e_re != e2
        nb.add(f"{suite.name}-hashed-e-partner-{label}", bid,
               f"honest s1, s2 with e replaced by the distinct challenge int(e) {label.replace('-', ' ')}: "
               + (f"same c1 and same c2, so both reconstructed commitments equal the honest R1 and R2; "
                  f"the recomputed hash is the honest e, which differs from the presented bytes"
                  if both else
                  f"same c1 but a different c2, so R1' equals the honest R1 while R2' changes; "
                  f"the recomputed hash differs from the presented bytes"),
               P1, P2, ctx, msg, sig, "ChallengeMismatch",
               c=cp, c1=c1p, c2=c2p, R1_reconstructed=g1.ser(R1), R2_reconstructed=g2.ser(R2))
    return len(partners)


def real_key_negatives(nb, suite, base, fb):
    g1, g2 = suite.g1, suite.g2
    P1, P2, ctx, msg, sig = base["P1"], base["P2"], fb["ctx"], fb["msg"], base["sig"]
    bid = fb["id"]
    for i, g, P in ((1, g1, P1), (2, g2, P2)):
        w = g.coord_width
        bad_x = find_invalid_x(g)
        valid_small = find_valid_x(g)
        cases = [
            ("x-not-on-curve", f"P{i} x replaced by {bad_x}, the smallest x with no curve point",
             b"\x02" + ibytes(bad_x, w)),
            ("x-eq-p", f"P{i} x replaced by p", b"\x02" + ibytes(g.p, w)),
            ("x-noncanonical", f"P{i} x replaced by {valid_small} + p, which reduces mod p to a valid x",
             b"\x02" + ibytes(valid_small + g.p, w)),
            ("prefix-04", f"P{i} prefix byte 0x04 (uncompressed tag) on a compressed-length key",
             b"\x04" + P[1:]),
            ("prefix-00", f"P{i} prefix byte 0x00", b"\x00" + P[1:]),
            ("sec1-infinity", f"P{i} replaced by the one-byte SEC1 encoding of the point at infinity", b"\x00"),
            ("uncompressed", f"P{i} given in SEC1 uncompressed form", None),
        ]
        for tag, desc, enc in cases:
            if enc is None:
                pt = g.deser(P)
                enc = b"\x04" + ibytes(pt[0], w) + ibytes(pt[1], w)
            assert valid_small + g.p < 256**w
            keys = (enc, P2) if i == 1 else (P1, enc)
            nb.add(f"real-P{i}-{tag}", bid, desc, keys[0], keys[1], ctx, msg, sig, f"BadPublicKey{i}")


def toy_key_negatives(nb, suite, base, fb):
    g1, g2 = suite.g1, suite.g2
    P1, P2, ctx, msg, sig = base["P1"], base["P2"], fb["ctx"], fb["msg"], base["sig"]
    bid = fb["id"]
    nb.add("toy-P1-eq-n1", bid, "P1 encoded as n1 (out of range)", ibytes(g1.n, 2), P2, ctx, msg, sig, "BadPublicKey1")
    nb.add("toy-P2-eq-n2", bid, "P2 encoded as n2 (out of range)", P1, ibytes(g2.n, 4), ctx, msg, sig, "BadPublicKey2")
    nb.add("toy-P2-max", bid, "P2 encoded as 2^32-1", P1, b"\xff" * 4, ctx, msg, sig, "BadPublicKey2")


def build_suite(name, other_sig_and_keys):
    suite = dcs.SUITES[name]
    fx = FIXTURES[name]
    pos, outs = [], []
    for f in fx:
        p, o = make_positive(suite, f)
        pos.append(p)
        outs.append(o)
    nb = NegBuilder(suite)
    osig, okeys = other_sig_and_keys
    base, fb = common_negatives(nb, suite, fx, outs, osig, okeys)
    (real_key_negatives if name == "real" else toy_key_negatives)(nb, suite, base, fb)
    n_partners = coincident_c1_negatives(nb, suite, base, fb)
    notes = []
    if n_partners == 0:
        notes.append(
            "No hashed-e partner with coincident c1 exists for the honest challenge here: one would need "
            "int(e) >= n1 or int(e) + n1 < 2^256, probability 2(2^256 - n1)/2^256 ~ 2^-126.7 for a uniform hash output (SPEC v0.1 section 5). "
            "The coincident-c1 cases therefore use externally chosen pairs (0, n1) and (5, n1 + 5).")
    ids = [x["id"] for x in pos + nb.items]
    assert len(ids) == len(set(ids)), "duplicate vector id"
    g1, g2 = suite.g1, suite.g2
    return {
        "suite": name,
        "spec_version": dcs.SPEC_VERSION,
        "status": STATUS,
        "generator": GENERATOR,
        "verify_order": list(dcs.REASONS),
        "params": {
            "sid": suite.sid.decode(), "n1": str(g1.n), "n2": str(g2.n),
            "G1": hx(g1.ser(g1.G)), "G2": hx(g2.ser(g2.G)),
            "scalar_width1": g1.scalar_width, "scalar_width2": g2.scalar_width,
            "point_width1": g1.point_width, "point_width2": g2.point_width,
            "sig_len": suite.sig_len,
            "tag1": suite.tag1.decode(), "tag2": suite.tag2.decode(), "tagc": suite.tagc.decode(),
        },
        "notes": notes,
        "positive": pos,
        "negative": nb.items,
    }


def build_hash_vectors():
    kats = [
        ("nist-abc", b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf"),
        ("nist-448bit", b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
         "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf"),
        ("nist-add-1", bytes([0xBD]), "68325720aabd7c82f30f554b313d0570c95accbb7dc4b5aae11204c08ffe732b",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #1"),
        ("nist-add-2", bytes.fromhex("c98c8e55"), "7abc22c0ae5af26ce93dbb94433a0e0b2e119d014f8e7f65bd56c61ccccd9504",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #2"),
        ("nist-add-3", bytes(55), "02779466cdec163811d078815c633f21901413081449002f24aa3e80f0b88ef7",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #3"),
        ("nist-add-4", bytes(56), "d4817aa5497628e7c77e6b606107042bbba3130888c5f47a375e6179be789fbb",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #4"),
        ("nist-add-5", bytes(57), "65a16cb7861335d5ace3c60718b5052e44660726da4cd13bb745381b235a1785",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #5"),
        ("nist-add-6", bytes(64), "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #6"),
        ("nist-add-7", bytes(1000), "541b3e9daa09b20bf85fa273e5cbd3e80185aa4ec298e765db87742b70138a53",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #7"),
        ("nist-add-8", b"A" * 1000, "c2e686823489ced2017f6059b8b239318b6364f6dcd835d0a519105a1eadd6e4",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #8"),
        ("nist-add-9", b"U" * 1005, "f4d62ddec0f3dd90ea1380fa16a5ff8dc4c54b21740650f24afc4120903552b0",
         "https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf #9"),
        ("empty", b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
         "widely published empty-input digest; checked against hashlib only"),
    ]
    sha = []
    for id_, msg, digest, src in kats:
        assert dcs.sha256(msg).hex() == digest, id_
        sha.append({"id": id_, "msg": hx(msg), "digest": digest, "source": src})
    tagged = []
    for s in (dcs.TOY, dcs.REAL):
        for tag in (s.tag1, s.tag2, s.tagc):
            for data in (b"", b"abc"):
                tagged.append({"tag": tag.decode(), "sha256_tag": hx(dcs.sha256(tag)),
                               "data": hx(data), "tagged_hash": hx(dcs.tagged_hash(tag, data))})
    return {
        "spec_version": dcs.SPEC_VERSION,
        "generator": GENERATOR,
        "note": "SHA-256 known answers (published) and SPEC §4.1 tagged-hash values (computed by the reference with hashlib). "
                "The million-'a' FIPS example is checked in reference/test_hash.py but omitted here for size.",
        "sha256": sha,
        "tagged": tagged,
    }


def build_all():
    toy_f, real_f = FIXTURES["toy"][1], FIXTURES["real"][1]
    toy_o = dcs.sign(dcs.TOY, toy_f["x1"], toy_f["x2"], toy_f["k1"], toy_f["k2"], toy_f["ctx"], toy_f["msg"])
    real_o = dcs.sign(dcs.REAL, real_f["x1"], real_f["x2"], real_f["k1"], real_f["k2"], real_f["ctx"], real_f["msg"])
    toy = build_suite("toy", ((real_o["sig"], real_f["ctx"], real_f["msg"]), (real_o["P1"], real_o["P2"])))
    real = build_suite("real", ((toy_o["sig"], toy_f["ctx"], toy_f["msg"]), (toy_o["P1"], toy_o["P2"])))
    return {"toy.json": toy, "real.json": real, "hash.json": build_hash_vectors()}


def dump(obj) -> str:
    return json.dumps(obj, indent=1, sort_keys=False) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default=os.path.join(os.path.dirname(HERE), "vectors"))
    ap.add_argument("--check", action="store_true", help="fail if files on disk differ from regeneration")
    args = ap.parse_args(argv)
    files = build_all()
    bad = []
    for fname, obj in files.items():
        path = os.path.join(args.out, fname)
        text = dump(obj)
        if args.check:
            try:
                with open(path) as fh:
                    if fh.read() != text:
                        bad.append(fname)
            except FileNotFoundError:
                bad.append(fname)
        else:
            with open(path, "w") as fh:
                fh.write(text)
            n = len(obj.get("positive", [])) + len(obj.get("negative", []))
            print(f"wrote {path}" + (f" ({len(obj['positive'])} positive, {len(obj['negative'])} negative)" if n else ""))
    if bad:
        print("stale vector files: " + ", ".join(bad), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
