"""vectors/*.json: freshness, schema, coverage of SPEC §8, and re-verification."""

import json
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import dcs  # noqa: E402
import gen_vectors  # noqa: E402

POS_KEYS = {"id", "x1", "x2", "k1", "k2", "ctx", "msg", "P1", "P2", "R1", "R2", "M",
            "h1", "h2", "e", "c1", "c2", "s1", "s2", "sig"}
NEG_KEYS = {"id", "derived_from", "mutation", "P1", "P2", "ctx", "msg", "sig", "expected"}


def load(name):
    with open(os.path.join(ROOT, "vectors", name)) as fh:
        return json.load(fh)


class TestVectors(unittest.TestCase):
    def test_files_are_fresh(self):
        self.assertEqual(gen_vectors.main(["--check"]), 0)

    def test_positive(self):
        for name in ("toy", "real"):
            d = load(f"{name}.json")
            suite = dcs.SUITES[name]
            self.assertEqual(d["suite"], name)
            self.assertEqual(d["spec_version"], "v0.1")
            self.assertEqual(d["status"], "final for SPEC v0.1")
            self.assertEqual(int(d["params"]["n1"]), suite.g1.n)
            self.assertEqual(int(d["params"]["n2"]), suite.g2.n)
            for v in d["positive"]:
                with self.subTest(id=v["id"]):
                    self.assertEqual(set(v), POS_KEYS)
                    b = bytes.fromhex
                    self.assertEqual(dcs.verify(suite, b(v["P1"]), b(v["P2"]), b(v["ctx"]), b(v["msg"]),
                                                b(v["sig"])), dcs.ACCEPT)
                    o = dcs.sign(suite, int(v["x1"]), int(v["x2"]), int(v["k1"]), int(v["k2"]),
                                 b(v["ctx"]), b(v["msg"]))
                    for k in ("P1", "P2", "R1", "R2", "M", "h1", "h2", "e", "sig"):
                        self.assertEqual(o[k].hex(), v[k], k)
                    for k in ("c1", "c2", "s1", "s2"):
                        self.assertEqual(str(o[k]), v[k], k)
                    self.assertEqual(len(b(v["sig"])), suite.sig_len)

    def test_negative(self):
        for name in ("toy", "real"):
            d = load(f"{name}.json")
            suite = dcs.SUITES[name]
            for v in d["negative"]:
                with self.subTest(id=v["id"]):
                    self.assertTrue(NEG_KEYS <= set(v) <= NEG_KEYS | {"annotations"})
                    self.assertIn(v["expected"], dcs.REASONS)
                    b = bytes.fromhex
                    self.assertEqual(dcs.verify(suite, b(v["P1"]), b(v["P2"]), b(v["ctx"]), b(v["msg"]),
                                                b(v["sig"])), v["expected"])

    def test_spec8_coverage(self):
        """Every SPEC §8 category appears in both suites."""
        representable = set(dcs.REASONS) - {"BadInputLength"}  # needs >= 4 GiB of ctx
        for name in ("toy", "real"):
            d = load(f"{name}.json")
            ids = {v["id"] for v in d["negative"]}
            reasons = {v["expected"] for v in d["negative"]}
            with self.subTest(suite=name):
                self.assertEqual(reasons, representable)
                for need in ("truncated-1", "extended-1", "s1-eq-n1", "s1-eq-n1-minus-1", "s2-eq-n2",
                             "s2-eq-n2-minus-1", "substituted-s1", "substituted-e", "wrong-msg",
                             "wrong-ctx", "keys-swapped", "wrong-P1", "other-suite-sig",
                             "coincident-c1-0-a", "coincident-c1-0-b"):
                    self.assertIn(f"{name}-{need}", ids)
                n1 = int(d["params"]["n1"])
                for v in d["negative"]:
                    if v["id"].startswith(f"{name}-coincident-c1-0-"):
                        self.assertEqual(int(v["annotations"]["c1"]), 0)
                self.assertTrue(any(x["id"] == f"{name}-s1-eq-n1" and
                                    int(x["sig"][:2 * suite_w1(name)], 16) == n1 for x in d["negative"]))
        toy = {v["id"] for v in load("toy.json")["negative"]}
        self.assertIn("toy-hashed-e-partner-minus-n1n2", toy)

    def test_hashed_partner_claims(self):
        """Check the intermediate facts the toy hashed-partner descriptions state."""
        d = load("toy.json")
        pos = {v["id"]: v for v in d["positive"]}
        suite = dcs.TOY
        b = bytes.fromhex
        seen = 0
        for v in d["negative"]:
            if not v["id"].startswith("toy-hashed-e-partner-"):
                continue
            seen += 1
            base = pos[v["derived_from"]]
            P1, P2 = suite.g1.deser(b(v["P1"])), suite.g2.deser(b(v["P2"]))
            s1, s2, e = dcs.split_sig(suite, b(v["sig"]))
            R1, R2 = dcs.reconstruct(suite, P1, P2, s1, s2, e)
            _, _, e_re = dcs.transcript(suite, R1, R2, P1, P2, b(v["ctx"]), b(v["msg"]))
            self.assertEqual(suite.g1.ser(R1).hex(), base["R1"])
            if v["id"].endswith("n1n2"):
                self.assertEqual(suite.g2.ser(R2).hex(), base["R2"])
                self.assertEqual(e_re.hex(), base["e"])
            else:
                self.assertNotEqual(suite.g2.ser(R2).hex(), base["R2"])
                self.assertNotEqual(e_re, e)
        self.assertEqual(seen, 3)

    def test_hash_vectors(self):
        d = load("hash.json")
        for v in d["sha256"]:
            self.assertEqual(dcs.sha256(bytes.fromhex(v["msg"])).hex(), v["digest"])
        for v in d["tagged"]:
            self.assertEqual(dcs.tagged_hash(v["tag"].encode(), bytes.fromhex(v["data"])).hex(), v["tagged_hash"])


def suite_w1(name):
    return dcs.SUITES[name].g1.scalar_width


if __name__ == "__main__":
    unittest.main()
