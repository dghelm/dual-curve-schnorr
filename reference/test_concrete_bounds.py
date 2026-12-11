"""Tests for reference/concrete_bounds.py (docs/concrete-bounds.md)."""

import os
import unittest
from decimal import Decimal
from fractions import Fraction

import concrete_bounds as cb
import dcs

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
M = 2**256


class TestTerms(unittest.TestCase):
    def test_orders_match_reference(self):
        self.assertEqual(cb.N1, dcs.SECP256K1.n)
        self.assertEqual(cb.N2, dcs.P521.n)
        self.assertEqual((cb.N1.bit_length(), cb.N2.bit_length()), (256, 521))

    def test_delta_matches_results_formula(self):
        # Written independently from RESULTS.md's delta_i.
        for i in (1, 2):
            n = cb.ORDER[i]
            for qa_i, qa_c, qs in [(0, 0, 0), (5, 7, 3), (2**40, 2**41, 2**30)]:
                q_i, q_c = qa_i + qs + 1, qa_c + qs + 1
                want = (qs * (Fraction(1, n) + Fraction(q_i, n - 1) + Fraction(q_c, M))
                        + Fraction(q_i * (q_i - 1), 2 * M)
                        + Fraction(q_i * q_c, M) + Fraction(1, M))
                self.assertEqual(cb.delta(i, qa_i, qa_c, qs), want)

    def test_strong_adds_companion_term_only(self):
        for i in (1, 2):
            d = cb.delta_strong(i, 9, 11, 13, 4) - cb.delta(i, 9, 11, 4)
            q_j = 13 + 4 + 1
            self.assertEqual(d, Fraction(q_j * (q_j - 1), 2 * M))

    def test_fork_penalties(self):
        self.assertEqual(cb.MU, {1: 2, 2: 1})
        r1 = cb.rows(1, 2**40, 2**30)
        r2 = cb.rows(2, 2**40, 2**30)
        self.assertEqual(r1[0].penalty, Fraction(2, M))
        self.assertEqual(r2[0].penalty, Fraction(1, M))


class TestInversion(unittest.TestCase):
    def test_inverse_is_tight(self):
        for adv, err, q, pen in [
            (Fraction(1, 2**126), Fraction(1, 2**127), 2**64, Fraction(2, M)),
            (Fraction(1, 2**400), Fraction(1, 2**170), 2**40, Fraction(1, M)),
            (Fraction(1, 3), Fraction(0), 1, Fraction(0)),
        ]:
            eps = cb.eps_upper(adv, err, q, pen)
            if eps >= 1:
                continue
            # Recompute the proved lower bound at eps in Decimal.
            a = eps - cb.to_dec(err)
            lower = a * (a / q - cb.to_dec(pen))
            rel = abs(lower - cb.to_dec(adv)) / cb.to_dec(adv)
            self.assertLess(rel, Decimal("1e-50"))

    def test_dl_lower_zero_below_delta(self):
        self.assertEqual(cb.dl_lower(Fraction(1, 10), Fraction(1, 5), 4, Fraction(0)), 0)

    def test_zero_advantage(self):
        # Adv = 0: eps bound is delta + q*penalty (the a = q*p root).
        err, q, pen = Fraction(1, 2**100), 2**10, Fraction(2, M)
        got = cb.eps_upper(Fraction(0), err, q, pen)
        self.assertEqual(got, cb.to_dec(err + q * pen))

    def test_truncated_plateau(self):
        # For a <= q*penalty the proved lower bound is 0, not negative.
        q, pen = 4, Fraction(1, 8)
        for eps in (Fraction(1, 10), Fraction(1, 2), Fraction(3, 5)):
            self.assertEqual(cb.dl_lower(eps, Fraction(1, 10), q, pen), 0)
        self.assertGreater(cb.dl_lower(Fraction(1), Fraction(1, 10), q, pen), 0)

    def test_eps_upper_clipped_at_one(self):
        self.assertEqual(cb.eps_upper(Fraction(1), Fraction(0), 2**64, Fraction(0)), 1)

    def test_zero_budget_rejected(self):
        with self.assertRaises(ValueError):
            cb.dl_lower(Fraction(1), Fraction(0), 0, Fraction(0))
        with self.assertRaises(ValueError):
            cb.eps_upper(Fraction(0), Fraction(0), 0, Fraction(0))

    def test_generic_capped(self):
        self.assertEqual(cb.generic_adv(2**200, cb.N1), 1)


class TestComparators(unittest.TestCase):
    def test_comparator_constants(self):
        qh, qs = 2**40, 2**30
        r1 = {r.label: r for r in cb.rows(1, qh, qs)}
        bip = r1["BIP340-style, hash mod n (byte level)"]
        self.assertEqual(bip.penalty, Fraction(2, M))
        self.assertEqual(bip.err, Fraction(qs * (qh + qs), cb.N1 // 2) + Fraction(2, M))
        text = r1["textbook Schnorr on secp256k1, H -> Z_n"]
        self.assertEqual(text.penalty, Fraction(1, cb.N1))
        self.assertEqual(text.err, Fraction(qs * (qh + qs) + 1, cb.N1))
        r2 = {r.label: r for r in cb.rows(2, qh, qs)}
        short = r2["P-521 Schnorr, 256-bit challenge"]
        self.assertEqual(short.penalty, Fraction(1, M))
        self.assertEqual(short.err, Fraction(qs * (qh + qs), cb.N2) + Fraction(1, M))

    def test_secp256k1_fiber_at_most_two(self):
        # 2^256 < 2 n_1, so each residue mod n_1 has at most two 256-bit preimages.
        self.assertLess(M, 2 * cb.N1)
        self.assertGreater(M, cb.N1)


class TestFlat(unittest.TestCase):
    def test_delta_flat_matches_lean_error(self):
        # Lean Flat/Reduction/Error.lean: hashBudget qa qs = qa + qs + 1 and
        # error n qa qs = qs * (1/n + hashBudget/(n-1)) + 1/2^256.
        for i in (1, 2):
            n = cb.ORDER[i]
            for qa, qs in [(0, 0), (0, 9), (7, 2), (2**64, 2**40)]:
                hb = qa + qs + 1
                self.assertEqual(cb.delta_flat(i, qa, qs),
                                 qs * (Fraction(1, n) + Fraction(hb, n - 1)) + Fraction(1, M))

    def test_delta_flat_formula(self):
        for i in (1, 2):
            n = cb.ORDER[i]
            for qa, qs in [(0, 0), (5, 3), (2**64, 2**40)]:
                q_f = qa + qs + 1
                want = qs * Fraction(1, n) + Fraction(qs * q_f, n - 1) + Fraction(1, M)
                self.assertEqual(cb.delta_flat(i, qa, qs), want)

    def test_flat_has_no_birthday_terms(self):
        # VFLAT's delta is below every nested term of order q^2/2^256.
        qh, qs = 2**64, 2**40
        for i in (1, 2):
            t = cb.delta_terms(i, qh, qh, qs)
            self.assertLess(cb.delta_flat(i, qh, qs), t["inner_collision"])

    def test_flat_p521_matches_single_p521_256bit(self):
        for lh, ls in cb.BUDGETS:
            qh, qs = 2**lh, 2**ls
            adv = cb.generic_adv(2 * qh, cb.N2)
            r = {x.label: x for x in cb.rows(2, qh, qs)}
            flat, single = r["VFLAT EUF and SUF [Lean]"], r["P-521 Schnorr, 256-bit challenge"]
            ef = cb.eps_upper(adv, flat.err, flat.q, flat.penalty)
            es = cb.eps_upper(adv, single.err, single.q, single.penalty)
            self.assertLess(abs(float(cb.log2(ef) - cb.log2(es))), 0.01)


class TestVSRC(unittest.TestCase):
    def test_delta_vsrc_matches_lean_error(self):
        # Lean Source/Reduction/Error.lean: hashBudget qa qs = qa+3qs+3 and
        # error n qa qs = qs(1/n + qh/(n-1) + qh/2^256) + qh(qa+3qs+2)/(2*2^256) + 1/2^256.
        for i in (1, 2):
            n = cb.ORDER[i]
            for qa, qs in [(0, 0), (0, 7), (5, 3), (2**64, 2**40)]:
                qh = qa + 3 * qs + 3
                want = (qs * (Fraction(1, n) + Fraction(qh, n - 1) + Fraction(qh, M))
                        + Fraction(qh * (qa + 3 * qs + 2), 2 * M) + Fraction(1, M))
                self.assertEqual(cb.vsrc_hash_budget(qa, qs), qh)
                self.assertEqual(cb.delta_vsrc(i, qa, qs), want)

    def test_vsrc_row_in_every_table(self):
        for i in (1, 2):
            for lh, ls in cb.BUDGETS:
                labels = [r.label for r in cb.rows(i, 2**lh, 2**ls)]
                self.assertIn("VSRC EUF and SUF [Lean]", labels)

    def test_vsrc_above_flat(self):
        # VSRC keeps a birthday term over its one shared oracle; VFLAT has none.
        for i in (1, 2):
            for lh, ls in cb.BUDGETS:
                qh, qs = 2**lh, 2**ls
                self.assertLess(cb.delta_flat(i, qh, qs), cb.delta_vsrc(i, qh, qs))

    def test_vsrc_p521_value_at_2_64(self):
        # P-521 survives, qH = 2^64, qS = 2^30: the birthday term ~2^-129 dominates.
        r = {x.label: x for x in cb.rows(2, 2**64, 2**30)}["VSRC EUF and SUF [Lean]"]
        self.assertAlmostEqual(float(cb.log2(r.err)), -129.0, delta=0.05)


class TestNumbers(unittest.TestCase):
    def test_security_proof_section10_values(self):
        # security-proof.md section 10: q_F = 2^64, t_S = 2^65, Q_S = 2^30.
        adv1 = cb.generic_adv(2**65, cb.N1)
        fork = (cb.to_dec(Fraction(2**64) * adv1)).sqrt()
        self.assertAlmostEqual(float(cb.log2(fork)), -31.0, places=2)
        d2 = cb.delta_terms(2, 2**64, 2**64, 2**30)
        hashes = d2["inner_collision"] + d2["late_preimage"]
        self.assertAlmostEqual(float(cb.log2(hashes)), -127.415, places=2)

    def test_secp_leading_term_equals_schnorr(self):
        for lh, ls in cb.BUDGETS:
            qh, qs = 2**lh, 2**ls
            adv = cb.generic_adv(2 * qh, cb.N1)
            eps = [cb.eps_upper(adv, r.err, r.q, r.penalty) for r in cb.rows(1, qh, qs)]
            for e in eps[1:]:
                self.assertLess(abs(float(cb.log2(e) - cb.log2(eps[0]))), 1e-6)

    def test_p521_dominated_by_hash_terms_at_2_64(self):
        qh, qs = 2**64, 2**40
        adv = cb.generic_adv(2 * qh, cb.N2)
        r = cb.rows(2, qh, qs)[0]
        eps = cb.eps_upper(adv, r.err, r.q, r.penalty)
        t = cb.delta_terms(2, qh, qh, qs)
        self.assertLess(abs(float(cb.log2(eps) - cb.log2(t["inner_collision"]
                                                        + t["late_preimage"]))), 0.01)

    def test_doc_tables_current(self):
        with open(os.path.join(ROOT, "docs", "concrete-bounds.md")) as fh:
            doc = fh.read()
        for block in cb.all_tables().split("\n\n"):
            self.assertIn(block, doc)


if __name__ == "__main__":
    unittest.main()
