# Concrete bounds: is it just as safe as one Schnorr signature?

**Status (2026-12-11, SPEC v0.1; VSRC rows added after PR #31, VFLAT rows [Lean] after PR #36).** This page evaluates the proved bounds at example query budgets and compares them with an ordinary single-curve Schnorr signature. It is written for readers who want the numbers, including the [post's author](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493).

**Read this first.** The charter and AGENTS.md forbid claiming bit security from abstract-group proofs, and this page claims none. Every number below comes from plugging **hypothetical** inputs into a **symbolic** bound:
- the adversary's query counts are chosen by us;
- the discrete-log (DL) hardness is assumed to equal the generic-group bound `t²/n`, a hypothesis about the real curves that nobody can prove;
- the solver's running time is stipulated as twice the adversary's.

Change the inputs and the numbers change. The **comparison** between rows is the point, more than any single exponent. The labels are those of [security-proof.md](security-proof.md#labels).

## Summary

- **In the secp256k1-surviving direction the leading term of the bound is the same as for BIP340-style Schnorr.** At every budget below, the dominant term is the forking lemma's `√(q·Adv)`, and it is identical, to the precision shown, for the dual-curve signature and for a single secp256k1 Schnorr signature. Every new dual-curve term is at least 2⁹⁶ times smaller. **[dual rows: proved bound; single-curve rows: argued; all at hypothetical inputs]** Equal leading terms in two upper bounds compare the *reductions*; they do not prove the two schemes equally secure.
- **In the P-521-surviving direction the dual-curve bound is weaker than single P-521 Schnorr, but only at the 2⁻¹²⁷ scale.** With 2⁶⁴ hash queries, the dual-curve bound is about `2^-127`, compared with about `2^-163.5` for P-521 Schnorr. The difference comes from birthday-type terms `(queries)²/2²⁵⁶` charged to the 256-bit **inner digests**. It does not come from the 32-byte challenge as such: P-521 Schnorr with a 256-bit challenge has the same `2^-163.5`. Whether those birthday terms reflect a real attack is partly settled. R8 ([attacks-and-variants §10](attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)) costs about `2^256/q_S` in SUF and in VSRC's K/B, which matches them when `q_S ≈ q` **[argued]**. For v0.1 EUF the variant study found only the generic `t/2²⁵⁶` attack (R1), so that case stays **[open]** (O-2).
- **The forking loss is the usual one.** A forger that succeeds with probability 1/2 using 2⁶⁴ hash queries yields a DL solver whose proved success is approximately `2^-66` (slightly below `ε²/q = 2^-66`; the tables round). The textbook Schnorr reduction gives the same value **[argued]**. Both reductions are loose in the same way: the square-root loss of the forking lemma.
- **A flat challenge removes the birthday terms [Lean].** [Post 5](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5) asks why the post nests `e = h(e_1, e_2)` instead of hashing everything once. VFLAT, frozen in [attacks-and-variants §2](attacks-and-variants.md#2-frozen-variants), does exactly that. Its kernel-checked simulation error has no inner-collision, late-preimage or SUF companion term ([§9 there](attacks-and-variants.md#9-the-flat-challenge-vflat-post-5)). With P-521 surviving, its bound at `qH = 2⁶⁴` is the forking term `2^-163.5`, the same as single P-521 Schnorr with a 256-bit challenge, against about `2^-127` for nested SPEC v0.1. In the secp256k1 direction nothing visible changes. VFLAT's bound is kernel-checked in all six games, both directions (PRs #35, #36), so its rows are **[Lean]**. The source author expects the two forms to be equivalent ([post 6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6), an expert claim). The proved bounds differ. Part of the difference reflects a real but impractical attack, at about `2^256/q_S` hash evaluations: it wins SUF in L/K/B, and in VSRC also a changed companion key in K/B. For v0.1 EUF no attack exploits the difference ([attacks-and-variants §10](attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)).
- **The literal post-1 construction (VSRC) has a kernel-checked bound of the same size.** VSRC's `δᵢ = qS(1/nᵢ + q_h/(nᵢ−1) + q_h/M) + q_h(q_h−1)/2M + 1/M`, with `q_h = qA + 3qS + 3` over its one shared oracle, is checked in Lean for all six games (PRs #29, #31). With P-521 surviving at `qH = 2⁶⁴` it gives about `2^-129`, against about `2^-127` for SPEC v0.1. The two are not directly comparable: the VSRC rows give the adversary `qH` queries **in total**, and SPEC v0.1's rows give `qH` to **each** of three oracles (§2). Its SUF versions use the same `δᵢ`. **[Lean]** for the bound; the inputs are hypothetical.
- **SUF costs one extra birthday term**, `q_j(q_j−1)/2²⁵⁷`, about `2^-129` at 2⁶⁴ queries. **[proved]**
- **The secp256k1 residue penalty is not a dual-curve cost.** The fork term uses `2/2²⁵⁶` rather than `1/2²⁵⁶` because the 256-bit challenge is reduced mod `n₁`, so two challenges can share a residue. BIP340 also reduces a 256-bit hash mod `n`, so a byte-level forking analysis of BIP340 would pay the same `2/2²⁵⁶` **[argued]**.
- **What the numbers do not cover:** O-7 for the broken-curve theorems (C), real curves (as opposed to abstract groups), SHA-256 (as opposed to a random oracle), implementation properties and quantum attackers. See §6.

## 1. What is instantiated, and how sure each piece is

| Piece | Source | Label |
|---|---|---|
| Simulation errors `δᵢ` (EUF) and `δStrong_i = δᵢ + q_j(q_j−1)/2M` (SUF) | Lean `error₁`, `error₂`, `Strong/Errors.lean`; [RESULTS](../RESULTS.md#milestone-7-progress) | **[proved]**, transcribed term by term and tested against the RESULTS formula |
| Fork shape: DL success `≥ a·(a/q − μᵢ/M)₊`, with `a = (ε − δ)₊`, `q = Qᶜ_A`, `μ₁ = 2`, `μ₂ = 1` | A, B, C and SUF theorems (`_queries` forms) | **[proved]** in abstract groups and the classical ROM. C and SUF-B are relative to the companion-DL oracle (O-7) |
| Inversion to an upper bound `ε ≤ δ + (qμ/M + √((qμ/M)² + 4q·Adv))/2` | algebra in `reference/concrete_bounds.py` | elementary, not mechanized. A test checks that it is the exact inverse |
| `Adv^{DL_i}(t) = t²/nᵢ`, with solver time `t = 2·qH` | generic-group lower bound (Shoup), used as a hypothesis | **hypothesis**, not a fact about the real curves. Solver running time is not mechanized; only draw counts are |
| VSRC rows: `δᵢ = qS(1/nᵢ + q_h/(nᵢ−1) + q_h/M) + q_h(q_h−1)/2M + 1/M`, `q_h = qA + 3qS + 3`; same fork term `μᵢ/M`. One `δᵢ` for L, K, B (C) and all their SUF versions | Lean `Source/Reduction/Error.lean` (`error`, `hashBudget`) and the `_queries` theorems in `Source/Reduction`, `Source/Strong`, `Source/Broken`; [RESULTS](../RESULTS.md) | **[Lean]**: kernel-checked, the **[proved]** label of security-proof.md; transcribed and tested term by term. C and SUF-B are relative to the companion-DL oracle (O-7) |
| VFLAT rows: `δ_flat,i = Q_S(1/nᵢ + q_f/(nᵢ−1)) + 1/M`, same fork term as SPEC v0.1 | Lean `Flat/Reduction/Error.lean` (`error`, `hashBudget`, `q_f = qa + qs + 1`) and the `Flat.Reduction`, `Flat.Strong` and `Flat.Broken` `_queries` theorems; [attacks-and-variants §9](attacks-and-variants.md#9-the-flat-challenge-vflat-post-5) | **[Lean]**: kernel-checked (security-proof's **[proved]** label); transcribed and tested term by term. C and SUF-B are relative to the companion-DL oracle (O-7) |
| Single-curve Schnorr rows | textbook forking reduction (Pointcheval–Stern, Bellare–Neven shape) | **[argued]**, written from memory with representative constants |

**The A/B/C/SUF rows share one formula.** For a fixed surviving curve, A, B and C have the same `δᵢ` and the same fork term. They differ only in the DL assumption at the end: ordinary `DLᵢ` for A and B, `DLᵢ` relative to the companion-DL oracle for C. The SUF versions add the companion term. So one row per curve covers A, B and C, and one row covers their SUF versions. Under O-7, C is read with the same `Adv` hypothesis.

## 2. Budgets and conventions

- `qH ∈ {2⁴⁰, 2⁶⁴}` hash queries **for each** hash oracle: secp256k1 inner, P-521 inner and the combiner. So `Q¹_A = Q²_A = Qᶜ_A = qH`. The fork index is `q = Qᶜ_A = qH`.
- `qS ∈ {2³⁰, 2⁴⁰}` signing queries.
- **VSRC has one shared oracle.** Its rows use `qA = qH` as the adversary's **total** hash queries (Lean's `qa` counts every adversary hash request) and fork index `q = qA`. That is a third of the hash budget the SPEC v0.1 rows allow. Giving VSRC `3qH` instead would multiply its birthday term by about `((3qH + 3qS)/(qH + 3qS))²` and its fork index by 3. That factor is about 9 (3.2 bits) when `qS ≪ qH`, and 2.25 (1.2 bits) at `qS = qH`.
- `M = 2²⁵⁶`, `n₁ ≈ 2²⁵⁶` (secp256k1), `n₂ ≈ 2⁵²¹` (P-521), using the exact orders.
- Adversary time `T_A = qH`, and solver time `t = 2·T_A`: two runs of the adversary. Table work is assumed to fit in that budget, as in [security-proof §10](security-proof.md#10-plain-reading-of-the-bounds).
- "−log₂ ε" is the exponent of the resulting bound on the forger's success at that budget. It is an **illustration**, not a security level. To use the `t/ε` convention instead, add `log₂ qH`.
- Single-curve Schnorr is a **simplified comparator [argued]**: `δ_std = qS(qH + qS)/|C| + u`, with fork penalty `p`. Here `|C|` is the number of possible hashed commitments and `u` the chance that a never-queried challenge verifies.
  - Textbook `H → ℤ_n`: `|C| = n`, `u = p = 1/n`.
  - Byte-level BIP340: `R` is x-only with even Y, so `|C| ≈ n/2`. The challenge is a 256-bit hash reduced mod `n`, so each residue has at most two preimages and `u = p = 2/2²⁵⁶`.
  - P-521 with a 256-bit challenge (thought experiment, no reduction): `|C| = n₂`, `u = p = 1/2²⁵⁶`.
  - The dual-curve `unqueried` term is `1/2²⁵⁶` because SPEC v0.1 compares the challenge **bytes**, not residues.
  - The `+1` conventions in query counts change nothing at this scale.

## 3. The bounds side by side

Columns: the forking term `√(q·Adv)`, the fork penalty `q·μ/M` (or `q/h`), the simulation error `δ`, the resulting bound on ε, and its exponent.

### 3.1 secp256k1 survives (P-521 leaked, attacker-chosen or broken)

<!-- table:secp256k1 -->
| qH, qS | Row (secp256k1 survives) | sqrt(q*Adv) | q*penalty | delta | eps bound | -log2 eps |
|---|---|---|---|---|---|---|
| 2^40, 2^30 | dual EUF (A1, B1, C1) | 2^-67.0 | 2^-215.0 | 2^-175.4 | 2^-67.0 | 67.0 |
| 2^40, 2^30 | dual SUF (all three) | 2^-67.0 | 2^-215.0 | 2^-175.0 | 2^-67.0 | 67.0 |
| 2^40, 2^30 | VFLAT EUF and SUF [Lean] | 2^-67.0 | 2^-215.0 | 2^-186.0 | 2^-67.0 | 67.0 |
| 2^40, 2^30 | VSRC EUF and SUF [Lean] | 2^-67.0 | 2^-215.0 | 2^-177.0 | 2^-67.0 | 67.0 |
| 2^40, 2^30 | BIP340-style, hash mod n (byte level) | 2^-67.0 | 2^-215.0 | 2^-185.0 | 2^-67.0 | 67.0 |
| 2^40, 2^30 | textbook Schnorr on secp256k1, H -> Z_n | 2^-67.0 | 2^-216.0 | 2^-186.0 | 2^-67.0 | 67.0 |
| 2^40, 2^40 | dual EUF (A1, B1, C1) | 2^-67.0 | 2^-215.0 | 2^-172.7 | 2^-67.0 | 67.0 |
| 2^40, 2^40 | dual SUF (all three) | 2^-67.0 | 2^-215.0 | 2^-172.4 | 2^-67.0 | 67.0 |
| 2^40, 2^40 | VFLAT EUF and SUF [Lean] | 2^-67.0 | 2^-215.0 | 2^-175.0 | 2^-67.0 | 67.0 |
| 2^40, 2^40 | VSRC EUF and SUF [Lean] | 2^-67.0 | 2^-215.0 | 2^-172.0 | 2^-67.0 | 67.0 |
| 2^40, 2^40 | BIP340-style, hash mod n (byte level) | 2^-67.0 | 2^-215.0 | 2^-174.0 | 2^-67.0 | 67.0 |
| 2^40, 2^40 | textbook Schnorr on secp256k1, H -> Z_n | 2^-67.0 | 2^-216.0 | 2^-175.0 | 2^-67.0 | 67.0 |
| 2^64, 2^30 | dual EUF (A1, B1, C1) | 2^-31.0 | 2^-191.0 | 2^-127.4 | 2^-31.0 | 31.0 |
| 2^64, 2^30 | dual SUF (all three) | 2^-31.0 | 2^-191.0 | 2^-127.0 | 2^-31.0 | 31.0 |
| 2^64, 2^30 | VFLAT EUF and SUF [Lean] | 2^-31.0 | 2^-191.0 | 2^-162.0 | 2^-31.0 | 31.0 |
| 2^64, 2^30 | VSRC EUF and SUF [Lean] | 2^-31.0 | 2^-191.0 | 2^-129.0 | 2^-31.0 | 31.0 |
| 2^64, 2^30 | BIP340-style, hash mod n (byte level) | 2^-31.0 | 2^-191.0 | 2^-161.0 | 2^-31.0 | 31.0 |
| 2^64, 2^30 | textbook Schnorr on secp256k1, H -> Z_n | 2^-31.0 | 2^-192.0 | 2^-162.0 | 2^-31.0 | 31.0 |
| 2^64, 2^40 | dual EUF (A1, B1, C1) | 2^-31.0 | 2^-191.0 | 2^-127.4 | 2^-31.0 | 31.0 |
| 2^64, 2^40 | dual SUF (all three) | 2^-31.0 | 2^-191.0 | 2^-127.0 | 2^-31.0 | 31.0 |
| 2^64, 2^40 | VFLAT EUF and SUF [Lean] | 2^-31.0 | 2^-191.0 | 2^-152.0 | 2^-31.0 | 31.0 |
| 2^64, 2^40 | VSRC EUF and SUF [Lean] | 2^-31.0 | 2^-191.0 | 2^-129.0 | 2^-31.0 | 31.0 |
| 2^64, 2^40 | BIP340-style, hash mod n (byte level) | 2^-31.0 | 2^-191.0 | 2^-151.0 | 2^-31.0 | 31.0 |
| 2^64, 2^40 | textbook Schnorr on secp256k1, H -> Z_n | 2^-31.0 | 2^-192.0 | 2^-152.0 | 2^-31.0 | 31.0 |

**Reading.** All six rows agree in the (rounded) ε column at every budget. The forking term `√(q·Adv)` dominates, and it is the same expression for BIP340 and for the dual-curve signature. The dual-curve `δ₁` is larger than BIP340's (`2^-127` against `2^-161` to `2^-151` at `qH = 2⁶⁴`), but both lie far below the forking term. The `2^-31` at `qH = 2⁶⁴` is the familiar looseness of forking-lemma proofs for Schnorr, not an attack: the best known attack on either signature is still a discrete log in secp256k1.

### 3.2 P-521 survives (secp256k1 leaked, attacker-chosen or broken)

<!-- table:p521 -->
| qH, qS | Row (P-521 survives) | sqrt(q*Adv) | q*penalty | delta | eps bound | -log2 eps |
|---|---|---|---|---|---|---|
| 2^40, 2^30 | dual EUF (A2, B2, C2) | 2^-199.5 | 2^-216.0 | 2^-175.4 | 2^-175.4 | 175.4 |
| 2^40, 2^30 | dual SUF (all three) | 2^-199.5 | 2^-216.0 | 2^-175.0 | 2^-175.0 | 175.0 |
| 2^40, 2^30 | VFLAT EUF and SUF [Lean] | 2^-199.5 | 2^-216.0 | 2^-256.0 | 2^-199.5 | 199.5 |
| 2^40, 2^30 | VSRC EUF and SUF [Lean] | 2^-199.5 | 2^-216.0 | 2^-177.0 | 2^-177.0 | 177.0 |
| 2^40, 2^30 | P-521 Schnorr, 256-bit challenge | 2^-199.5 | 2^-216.0 | 2^-256.0 | 2^-199.5 | 199.5 |
| 2^40, 2^30 | textbook Schnorr on P-521, H -> Z_n | 2^-199.5 | 2^-481.0 | 2^-451.0 | 2^-199.5 | 199.5 |
| 2^40, 2^40 | dual EUF (A2, B2, C2) | 2^-199.5 | 2^-216.0 | 2^-173.0 | 2^-173.0 | 173.0 |
| 2^40, 2^40 | dual SUF (all three) | 2^-199.5 | 2^-216.0 | 2^-172.7 | 2^-172.7 | 172.7 |
| 2^40, 2^40 | VFLAT EUF and SUF [Lean] | 2^-199.5 | 2^-216.0 | 2^-256.0 | 2^-199.5 | 199.5 |
| 2^40, 2^40 | VSRC EUF and SUF [Lean] | 2^-199.5 | 2^-216.0 | 2^-172.4 | 2^-172.4 | 172.4 |
| 2^40, 2^40 | P-521 Schnorr, 256-bit challenge | 2^-199.5 | 2^-216.0 | 2^-256.0 | 2^-199.5 | 199.5 |
| 2^40, 2^40 | textbook Schnorr on P-521, H -> Z_n | 2^-199.5 | 2^-481.0 | 2^-440.0 | 2^-199.5 | 199.5 |
| 2^64, 2^30 | dual EUF (A2, B2, C2) | 2^-163.5 | 2^-192.0 | 2^-127.4 | 2^-127.4 | 127.4 |
| 2^64, 2^30 | dual SUF (all three) | 2^-163.5 | 2^-192.0 | 2^-127.0 | 2^-127.0 | 127.0 |
| 2^64, 2^30 | VFLAT EUF and SUF [Lean] | 2^-163.5 | 2^-192.0 | 2^-256.0 | 2^-163.5 | 163.5 |
| 2^64, 2^30 | VSRC EUF and SUF [Lean] | 2^-163.5 | 2^-192.0 | 2^-129.0 | 2^-129.0 | 129.0 |
| 2^64, 2^30 | P-521 Schnorr, 256-bit challenge | 2^-163.5 | 2^-192.0 | 2^-256.0 | 2^-163.5 | 163.5 |
| 2^64, 2^30 | textbook Schnorr on P-521, H -> Z_n | 2^-163.5 | 2^-457.0 | 2^-427.0 | 2^-163.5 | 163.5 |
| 2^64, 2^40 | dual EUF (A2, B2, C2) | 2^-163.5 | 2^-192.0 | 2^-127.4 | 2^-127.4 | 127.4 |
| 2^64, 2^40 | dual SUF (all three) | 2^-163.5 | 2^-192.0 | 2^-127.0 | 2^-127.0 | 127.0 |
| 2^64, 2^40 | VFLAT EUF and SUF [Lean] | 2^-163.5 | 2^-192.0 | 2^-256.0 | 2^-163.5 | 163.5 |
| 2^64, 2^40 | VSRC EUF and SUF [Lean] | 2^-163.5 | 2^-192.0 | 2^-129.0 | 2^-129.0 | 129.0 |
| 2^64, 2^40 | P-521 Schnorr, 256-bit challenge | 2^-163.5 | 2^-192.0 | 2^-256.0 | 2^-163.5 | 163.5 |
| 2^64, 2^40 | textbook Schnorr on P-521, H -> Z_n | 2^-163.5 | 2^-457.0 | 2^-417.0 | 2^-163.5 | 163.5 |

**Reading.**
- **VSRC** is limited by its shared-oracle birthday term `q_h(q_h−1)/2²⁵⁷`, about `2^-129` at `qH = 2⁶⁴` with `qH` total queries (§2). It has no separate companion term, so the same row covers SUF. At `qS = qH = 2⁴⁰` the `3qS` signing definitions make its `δ` slightly larger than SPEC v0.1's. **[Lean]**
- **VFLAT** has the same bound as P-521 Schnorr with a 256-bit challenge at every budget. Its δ is `Q_S(1/n₂ + q_f/(n₂−1)) + 1/2²⁵⁶`, with no term of order `q²/2²⁵⁶`. **[Lean]** VFLATSRC (post 5 read literally) has the same rows, by a lossless transfer (PR #39). **[Lean]**
- Single P-521 Schnorr is limited only by its forking term (`2^-163.5` at `qH = 2⁶⁴`).
- **The 32-byte challenge alone costs nothing visible.** The "P-521 Schnorr, 256-bit challenge" row, a thought experiment, adds a fork penalty `q/2²⁵⁶ = 2^-192` and an unqueried-challenge term `2^-256`. Both are below the forking term.
- The dual-curve bound is dominated by `δ₂`, specifically by the inner-collision term `q₂(q₂−1)/2M` and the late-preimage term `q₂q_c/M`, about `2^-127.4` together at `qH = 2⁶⁴` and about `2^-175` at `qH = 2⁴⁰`. These come from the 256-bit inner digest `h₂`: the proof must rule out two different P-521 commitments with the same inner digest. **[proved bound]**. R8 ([attacks-and-variants §10](attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)) reaches `t·q_S/2²⁵⁶` (the `q²/2²⁵⁶` scale when `q_S ≈ q`) in SUF and VSRC's K/B **[argued]**; for v0.1 EUF and small `q_S` it stays **[open]**.

### 3.3 Term by term

<!-- table:terms-64-40 -->
| Term (qH = 2^64, qS = 2^40) | secp256k1 survives | P-521 survives |
|---|---|---|
| sign_abort | 2^-216.0 | 2^-481.0 |
| sign_commit | 2^-152.0 | 2^-417.0 |
| sign_combiner | 2^-152.0 | 2^-152.0 |
| inner_collision | 2^-129.0 | 2^-129.0 |
| late_preimage | 2^-128.0 | 2^-128.0 |
| unqueried | 2^-256.0 | 2^-256.0 |
| companion (SUF only) | 2^-129.0 | 2^-129.0 |
| fork penalty q*mu/M | 2^-191.0 | 2^-192.0 |

<!-- table:terms-40-30 -->
| Term (qH = 2^40, qS = 2^30) | secp256k1 survives | P-521 survives |
|---|---|---|
| sign_abort | 2^-226.0 | 2^-491.0 |
| sign_commit | 2^-186.0 | 2^-451.0 |
| sign_combiner | 2^-186.0 | 2^-186.0 |
| inner_collision | 2^-177.0 | 2^-177.0 |
| late_preimage | 2^-176.0 | 2^-176.0 |
| unqueried | 2^-256.0 | 2^-256.0 |
| companion (SUF only) | 2^-177.0 | 2^-177.0 |
| fork penalty q*mu/M | 2^-215.0 | 2^-216.0 |

| Term | What it is | Single Schnorr analogue | New? |
|---|---|---|---|
| `sign_abort` `Q_S/nᵢ` | simulator aborts on `Rᵢ = O` | usually folded into the simulation error | same kind |
| `sign_commit` `Q_S qᵢ/(nᵢ−1)` | programmed `Hᵢ` point already defined | `Q_S·qH/n`, the standard term | **same** |
| `sign_combiner` `Q_S q_c/M` | programmed combiner input already defined | none; the combiner is new | new, `Q_S·q/2²⁵⁶` |
| `inner_collision` `qᵢ(qᵢ−1)/2M` | two inner inputs, one 256-bit digest | none | **new, birthday** |
| `late_preimage` `qᵢq_c/M` | combiner queried with a digest before its preimage | none | **new, birthday** |
| `unqueried` `1/M` | forging a challenge never queried | `1/n` (textbook), `2/2²⁵⁶` (byte-level BIP340) | same kind; byte comparison gives `1/2²⁵⁶` |
| `companion` `q_j(q_j−1)/2M` | SUF only: companion inner collision | none; single Schnorr SUF has no companion | **new, birthday** |
| fork penalty `q·μᵢ/M` | the replayed challenge has a different residue | `q/h` | secp256k1: same as byte-level BIP340. P-521: `2^-192` instead of about `2^-457` |

Every new term is `O(q²/2²⁵⁶)`, where `q` is the largest of `qᵢ = qH + qS + 1`, `q_c` and `q_j`. Their sum, that is the whole dual-curve `δ` (SUF included), is between `2^-175.4` and `2^-172.4` at `qH = 2⁴⁰` (`qS = 2³⁰` to `2⁴⁰`; with `qS = 2⁴⁰` the late-preimage term alone is about `2^-174`), and between `2^-127.4` and `2^-127.0` at `qH = 2⁶⁴`. **So, in the proved bounds, the 32-byte shared challenge and inner digests cost nothing beyond terms of the `2^-127` scale at `2⁶⁴` queries.** **[proved bound, hypothetical inputs]**

## 4. What DL success a forger would imply

Here the reduction is read forwards. Take a forger that succeeds with probability ε = 1/2. The proved bound gives the DL success of the solver built from it, with time about `2·qH`. The last column is the generic-group hypothesis at that time.

<!-- table:needed -->
| qH, qS | Surviving | dual EUF: DL success >= | dual SUF: >= | textbook Schnorr: >= | generic DL at t = 2qH |
|---|---|---|---|---|---|
| 2^40, 2^30 | secp256k1 | 2^-42.0 | 2^-42.0 | 2^-42.0 | 2^-174.0 |
| 2^40, 2^30 | P-521 | 2^-42.0 | 2^-42.0 | 2^-42.0 | 2^-439.0 |
| 2^40, 2^40 | secp256k1 | 2^-42.0 | 2^-42.0 | 2^-42.0 | 2^-174.0 |
| 2^40, 2^40 | P-521 | 2^-42.0 | 2^-42.0 | 2^-42.0 | 2^-439.0 |
| 2^64, 2^30 | secp256k1 | 2^-66.0 | 2^-66.0 | 2^-66.0 | 2^-126.0 |
| 2^64, 2^30 | P-521 | 2^-66.0 | 2^-66.0 | 2^-66.0 | 2^-391.0 |
| 2^64, 2^40 | secp256k1 | 2^-66.0 | 2^-66.0 | 2^-66.0 | 2^-126.0 |
| 2^64, 2^40 | P-521 | 2^-66.0 | 2^-66.0 | 2^-66.0 | 2^-391.0 |

**Reading.** The extracted DL success is the same, after rounding, for the dual-curve and the textbook reductions: just under `ε²/q`, the square-root loss. The textbook column is **[argued]**. Under the generic hypothesis, each extracted value is far above what any algorithm of that cost can achieve (for example `2^-66 ≫ 2^-126`). So no forger with ε = 1/2 and these budgets exists in that model. The gap measures the reduction's looseness, which is the same for single Schnorr.

## 5. What it means

- **One curve survives, classical adversary, abstract groups and ROM:** the dual-curve signature's proved bound matches single Schnorr on the surviving curve, apart from terms of order `(queries)²/2²⁵⁶`. In the secp256k1 direction those terms are invisible under the forking term. In the P-521 direction they are what limits the bound, at about `2^-127` for `2⁶⁴` queries. A single P-521 signature has no such terms. The cost of the compact 32-byte shared challenge and the 32-byte inner digests is therefore "128-bit-scale birthday terms", not a weaker forking reduction. The flat variant VFLAT, with the same 130-byte signature, avoids those terms in its kernel-checked bound **[Lean]**. So in the proved bounds they are a cost of nesting, not of the shared challenge. Beyond the bound, nesting costs a factor `q_S` in SUF (and, for VSRC, in K/B) against a real attack at about `2^256/q_S` ([attacks-and-variants §10](attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack), **[argued]**). For v0.1 EUF it is **[open]** (O-2); no attack was found.
- **Compared with BIP340, in the secp256k1 direction the dual-curve reduction has the same leading forking term at the tabulated budgets, with a larger additive simulation error** (about `2^-127.4` against `2^-151` at `qH = 2⁶⁴`, `qS = 2⁴⁰`; rounding hides the difference in the ε column). The standard forking reduction for BIP340 has the same square-root loss, and at byte level the same `2/2²⁵⁶` residue effect **[argued]**. This compares upper bounds from two proofs. It does not show the schemes are equally secure, since neither bound is tight.

## 6. O-7 in practice, and what is not covered

**O-7.** Only the C theorems (and SUF-B) need it. They model "the other curve is broken" as an oracle that answers any discrete log in that curve, and they prove that forging then still requires `DLᵢ` relative to that oracle. If the break is an ordinary classical algorithm, the oracle can be replaced by running that algorithm. O-7 then reduces to plain `DLᵢ` at the combined cost ([security-proof §9.1](security-proof.md#91-which-theorem-needs-which-assumption)). A written generic-group argument ([§9.2](security-proof.md#92-justification), **[argued]**) says that an oracle for a group of one prime order is no help in an independent group of a different prime order. O-7 is a real extra assumption only when the break is a capability outside the ordinary DL experiment: a quantum device large enough for 256-bit curves but not 521-bit ones, curve-specific precomputation, or an idealized oracle. The risk O-7 does not address is a **correlated break**, meaning whatever breaks one curve also breaks the other. No theorem can exclude that.

**Not covered by these numbers.**
- **Tightness.** All bounds, dual and single, carry the forking lemma's square-root loss. Tighter analyses of Schnorr (algebraic group model, one-more DL) are not attempted here. **[open]**
- **Generic group versus real curves.** `Adv = t²/n` is a hypothesis. The proofs are over abstract groups, and real secp256k1/P-521 arithmetic is not in Lean. Hash functions are modeled as random oracles, not SHA-256.
- **Running time.** The Lean statements count oracle draws (at most `2(7N+6)`), not time. Solver time `2·qH` is stipulated.
- **Quantum.** Both curves fall to Shor's algorithm. The proofs are classical ROM only.
- **Implementation:** nonce generation, side channels, and multi-user and multi-key settings. VSRC's rows rest on its own Lean theorems; the toy-suite VSRC transfer is still argued ([attacks-and-variants.md](attacks-and-variants.md) §6).

## 7. Reproduce

```sh
python3 -I reference/concrete_bounds.py                                       # prints every table on this page
python3 -I -m unittest discover -s reference -p 'test_concrete_bounds.py'     # formulas, inversion, tables current
```

`test_doc_tables_current` fails if a table on this page differs from the script's output.

## References

Cited from memory. Check them before relying on any specific constant.
- D. Pointcheval, J. Stern. "Security arguments for digital signatures and blind signatures." *J. Cryptology* 13(3), 2000.
- M. Bellare, G. Neven. "Multi-signatures in the plain public-key model and a general forking lemma." ACM CCS 2006.
- V. Shoup. "Lower bounds for discrete logarithms and related problems." EUROCRYPT 1997.
- BIP340: Schnorr Signatures for secp256k1.
