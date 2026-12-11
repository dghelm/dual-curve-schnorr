"""Concrete instantiation of the proved bounds (TEST-ONLY arithmetic).

See docs/concrete-bounds.md. This file evaluates symbolic bounds at stated
query budgets. It proves nothing and makes no bit-security claim:

* The dual-curve simulation errors delta_i and deltaStrong_i, and the fork
  shape a*(a/q - mu_i/M), are the kernel-checked Lean statements (RESULTS.md,
  Stage 7.2-7.5) transcribed term by term.
* Inverting that lower bound into an upper bound on the forger's success is
  elementary algebra done here (not mechanized).
* The discrete-log advantage plugged in is a HYPOTHESIS (the generic-group
  bound t^2/n), not a property of the real curves.
* The single-curve Schnorr comparison rows are a textbook-style instantiation
  (Pointcheval-Stern / Bellare-Neven shape), written from memory, [argued].

All arithmetic is exact (Fraction) except the square root and log2, which use
Decimal at 200 significant digits.

Run `python3 -I reference/concrete_bounds.py` to print the tables quoted in
docs/concrete-bounds.md.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dcs  # noqa: E402

getcontext().prec = 200

M = 2**256  # combiner output and inner digests: 32 bytes each
N1 = dcs.SECP256K1.n  # checked against SEC 2 in test_curves.py
N2 = dcs.P521.n
ORDER = {1: N1, 2: N2}
MU = {1: 2, 2: 1}  # residue fiber bound (Lemma F): secp256k1 2, P-521 1
NAME = {1: "secp256k1", 2: "P-521"}

LN2 = Decimal(2).ln()


def to_dec(x: Fraction | int) -> Decimal:
    x = Fraction(x)
    return Decimal(x.numerator) / Decimal(x.denominator)


def log2(x: Fraction | Decimal | int) -> Decimal:
    d = x if isinstance(x, Decimal) else to_dec(x)
    if d <= 0:
        raise ValueError("log2 of a non-positive value")
    return d.ln() / LN2


# --- Dual-curve terms (Lean: errorᵢ, Strong.Errors) -------------------------

def delta_terms(i: int, qa_i: int, qa_c: int, qs: int) -> dict[str, Fraction]:
    """The EUF simulation error delta_i, split into its named terms.

    delta_i = Q_S(1/n_i + q_i/(n_i-1) + q_c/M) + q_i(q_i-1)/(2M) + q_i q_c/M + 1/M,
    with q_i = qa_i + qs + 1 and q_c = qa_c + qs + 1 (RESULTS.md, A_1/A_2).
    """
    n = ORDER[i]
    q_i = qa_i + qs + 1
    q_c = qa_c + qs + 1
    return {
        "sign_abort": Fraction(qs, n),                    # R_i = O abort
        "sign_commit": Fraction(qs * q_i, n - 1),         # H_i point already defined
        "sign_combiner": Fraction(qs * q_c, M),           # combiner input already defined
        "inner_collision": Fraction(q_i * (q_i - 1), 2 * M),
        "late_preimage": Fraction(q_i * q_c, M),
        "unqueried": Fraction(1, M),
    }


def companion_term(qa_j: int, qs: int) -> Fraction:
    """SUF companion collision q_j(q_j-1)/(2M), q_j = qa_j + qs + 1."""
    q_j = qa_j + qs + 1
    return Fraction(q_j * (q_j - 1), 2 * M)


def delta(i: int, qa_i: int, qa_c: int, qs: int) -> Fraction:
    return sum(delta_terms(i, qa_i, qa_c, qs).values(), Fraction(0))


def delta_strong(i: int, qa_i: int, qa_c: int, qa_j: int, qs: int) -> Fraction:
    return delta(i, qa_i, qa_c, qs) + companion_term(qa_j, qs)


def delta_flat(i: int, qa_f: int, qs: int) -> Fraction:
    """VFLAT simulation error, [Lean]: `Flat.Reduction.error n qa qs`
    (security/DualCurveSecurity/Flat/Reduction/Error.lean, PRs #35, #36), first
    argued in attacks-and-variants §9.

    delta_flat_i = Q_S(1/n_i + q_f/(n_i-1)) + 1/M, q_f = qa_f + qs + 1: the
    identity abort, the programmed flat input already defined (it contains the
    uniform nonzero R_i), and an unqueried challenge. No inner-collision,
    late-preimage, combiner-programming or SUF companion term.
    """
    n = ORDER[i]
    q_f = qa_f + qs + 1
    return Fraction(qs, n) + Fraction(qs * q_f, n - 1) + Fraction(1, M)


def vsrc_hash_budget(qa: int, qs: int) -> int:
    """Lean `hashBudget qa qs = qa + 3*qs + 3` (Source/Reduction/Error.lean):
    every definition of the one shared oracle, including signing programs and
    the final verification."""
    return qa + 3 * qs + 3


def delta_vsrc(i: int, qa: int, qs: int) -> Fraction:
    """VSRC simulation error, [Lean] (`error n qa qs`, Source/Reduction/Error.lean).

    delta_i = qs(1/n_i + q_h/(n_i-1) + q_h/M) + q_h(q_h-1)/2M + 1/M with
    q_h = qa + 3qs + 3 and qa bounding ALL adversary hash queries to the one
    shared oracle. The same delta serves L, K and B (C) and their SUF versions:
    the single collision-or-late term covers the companion collision.
    """
    n = ORDER[i]
    qh = vsrc_hash_budget(qa, qs)
    return (qs * (Fraction(1, n) + Fraction(qh, n - 1) + Fraction(qh, M))
            + Fraction(qh * (qh - 1), 2 * M) + Fraction(1, M))


# --- Fork shape and its inversion -------------------------------------------

def dl_lower(eps: Fraction, err: Fraction, q: int, penalty: Fraction) -> Fraction:
    """Proved shape: DL success >= a*(a/q - penalty)_+, a = (eps - err)_+.

    The Lean statements require a positive combiner budget q; with q = 0 they
    give eps <= delta instead, which this function does not model."""
    if q <= 0:
        raise ValueError("the fork bound needs q > 0")
    a = max(Fraction(0), Fraction(eps) - err)
    return a * max(Fraction(0), a / q - penalty)


def eps_upper(adv: Fraction, err: Fraction, q: int, penalty: Fraction) -> Decimal:
    """Largest eps consistent with dl_lower(eps) <= adv (algebra, not mechanized).

    a^2 - a*q*penalty - q*adv <= 0  gives  a <= (q*p + sqrt((q*p)^2 + 4 q adv)) / 2.
    The result is capped at 1.
    """
    if q <= 0:
        raise ValueError("the fork bound needs q > 0")
    qp = to_dec(Fraction(q) * penalty)
    a = (qp + (qp * qp + 4 * to_dec(Fraction(q) * adv)).sqrt()) / 2
    return min(Decimal(1), to_dec(err) + a)


def generic_adv(t: int, n: int) -> Fraction:
    """HYPOTHESIS: generic-group DL advantage t^2/n for t group operations."""
    return min(Fraction(1), Fraction(t * t, n))


# --- Single-curve Schnorr comparison (textbook shape, [argued]) -------------

def schnorr_delta(commit_space: int, qh: int, qs: int, unqueried: Fraction) -> Fraction:
    """Simplified comparator, [argued]. Signing simulation programs H at a fresh
    (R, P, m), with R's hashed encoding uniform over `commit_space` values: each
    of qs signatures collides with one of at most qh + qs defined points with
    probability (qh + qs)/commit_space. Plus `unqueried`, the chance that a
    challenge never queried verifies (1/n for H -> Z_n; 2/2^256 for a 256-bit
    hash reduced mod n, since each residue has at most two preimages)."""
    return Fraction(qs * (qh + qs), commit_space) + unqueried


# --- Tables -----------------------------------------------------------------

BUDGETS = [(40, 30), (40, 40), (64, 30), (64, 40)]  # (log2 qH, log2 qS)


@dataclass(frozen=True)
class Row:
    label: str
    err: Fraction
    q: int
    penalty: Fraction
    n: int


def rows(i: int, qh: int, qs: int) -> list[Row]:
    """Rows for surviving curve i at one budget. Every adversarial hash budget
    (inner i, inner j, combiner) is set to qh; the fork index is qaC = qh."""
    n = ORDER[i]
    out = [
        Row(f"dual EUF (A{i}, B{i}, C{i})", delta(i, qh, qh, qs), qh,
            Fraction(MU[i], M), n),
        Row(f"dual SUF (all three)", delta_strong(i, qh, qh, qh, qs), qh,
            Fraction(MU[i], M), n),
        Row("VFLAT EUF and SUF [Lean]", delta_flat(i, qh, qs), qh,
            Fraction(MU[i], M), n),
        Row("VSRC EUF and SUF [Lean]", delta_vsrc(i, qh, qs), qh,
            Fraction(MU[i], M), n),
    ]
    if i == 1:
        # x-only, even-Y R: the hashed commitment ranges over about n/2 values.
        out.append(Row("BIP340-style, hash mod n (byte level)",
                       schnorr_delta(n // 2, qh, qs, Fraction(2, M)), qh,
                       Fraction(2, M), n))
    else:
        out.append(Row("P-521 Schnorr, 256-bit challenge",
                       schnorr_delta(n, qh, qs, Fraction(1, M)), qh,
                       Fraction(1, M), n))
    out.append(Row(f"textbook Schnorr on {NAME[i]}, H -> Z_n",
                   schnorr_delta(n, qh, qs, Fraction(1, n)), qh, Fraction(1, n), n))
    return out


def fmt(x: Fraction | Decimal) -> str:
    if x == 0:
        return "0"
    return f"2^{float(log2(x)):.1f}"


def table(i: int) -> str:
    lines = [
        f"| qH, qS | Row ({NAME[i]} survives) | sqrt(q*Adv) | q*penalty | "
        "delta | eps bound | -log2 eps |",
        "|---|---|---|---|---|---|---|",
    ]
    for lh, ls in BUDGETS:
        qh, qs = 2**lh, 2**ls
        adv = generic_adv(2 * qh, ORDER[i])
        for r in rows(i, qh, qs):
            fork = (to_dec(Fraction(r.q) * adv)).sqrt()
            eps = eps_upper(adv, r.err, r.q, r.penalty)
            lines.append(
                f"| 2^{lh}, 2^{ls} | {r.label} | {fmt(fork)} | "
                f"{fmt(Fraction(r.q) * r.penalty)} | {fmt(r.err)} | {fmt(eps)} | "
                f"{float(-log2(eps)):.1f} |"
            )
    return "\n".join(lines)


def term_table(lh: int, ls: int) -> str:
    qh, qs = 2**lh, 2**ls
    lines = [
        f"| Term (qH = 2^{lh}, qS = 2^{ls}) | secp256k1 survives | P-521 survives |",
        "|---|---|---|",
    ]
    t1, t2 = delta_terms(1, qh, qh, qs), delta_terms(2, qh, qh, qs)
    for k in t1:
        lines.append(f"| {k} | {fmt(t1[k])} | {fmt(t2[k])} |")
    c = companion_term(qh, qs)
    lines.append(f"| companion (SUF only) | {fmt(c)} | {fmt(c)} |")
    lines.append(f"| fork penalty q*mu/M | {fmt(Fraction(qh * 2, M))} | "
                 f"{fmt(Fraction(qh, M))} |")
    return "\n".join(lines)


def needed_table(eps: Fraction = Fraction(1, 2)) -> str:
    """For a forger with success eps, the DL success the proved bound extracts
    (at solver time about 2*qH), against the generic hypothesis at that time."""
    lines = [
        f"| qH, qS | Surviving | dual EUF: DL success >= | dual SUF: >= | "
        "textbook Schnorr: >= | generic DL at t = 2qH |",
        "|---|---|---|---|---|---|",
    ]
    for lh, ls in BUDGETS:
        qh, qs = 2**lh, 2**ls
        for i in (1, 2):
            rs = rows(i, qh, qs)
            vals = [dl_lower(eps, r.err, r.q, r.penalty) for r in rs]
            lines.append(
                f"| 2^{lh}, 2^{ls} | {NAME[i]} | {fmt(vals[0])} | {fmt(vals[1])} | "
                f"{fmt(vals[-1])} | {fmt(generic_adv(2 * qh, ORDER[i]))} |"
            )
    return "\n".join(lines)


def all_tables() -> str:
    return "\n\n".join([
        "<!-- table:secp256k1 -->\n" + table(1),
        "<!-- table:p521 -->\n" + table(2),
        "<!-- table:terms-64-40 -->\n" + term_table(64, 40),
        "<!-- table:terms-40-30 -->\n" + term_table(40, 30),
        "<!-- table:needed -->\n" + needed_table(),
    ])


if __name__ == "__main__":
    print(all_tables())
