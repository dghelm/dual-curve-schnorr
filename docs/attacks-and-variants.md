# Attacks and the source-faithful variant (Stage 7.6)

Draft of 2026-12-11, against [SPEC](../SPEC.md) v0.1 and Stage 7.6 of the [milestone 7 charter](milestone-7-security-proofs.md). This file replaces §6–§8 of [security-proof.md](security-proof.md), which now point here. The games, notation and theorems it refers to are those of security-proof §1–§5.

## Summary

- **No break of the source construction was found.** VSRC is this repository's frozen reading of the [post-1 construction](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1) (§2). In the real suite, every theorem proved for SPEC v0.1 now holds for VSRC in Lean, in all six games, with one shared-oracle birthday term and no separate companion term (PRs #29, #31; [RESULTS](../RESULTS.md#milestone-7-progress)). **[Lean]** The written transfer in §5 and §6 came first and is kept as the argument. Among the strategies considered (§4), none beats the generic `t/2^256` strategy in EUF-CMA or L_j. The exception is R8 (§10): with `q_S` signatures on one message it costs about `2^256/q_S` in SUF, and in K_j/B_j under a changed companion key. That is impractical at real width. That is evidence about those strategies, in the random-oracle model, for the frozen VSRC with range checks. It is not a proof that no faster attack exists.
- **No malleability in SPEC v0.1's 130-byte signature.** Fixed widths, canonical scalar ranges, byte comparison of `e` and injective point encodings give strong unforgeability at the cost of one companion-collision term (§3). **[proved]** in Lean (`Strong.*`, RESULTS).
- **Two verifier deviations break SUF.**
  - Dropping the scalar range check (VNORANGE) gives about 127 valid aliases of every real-suite signature, at zero cost (R6).
  - Comparing residues instead of bytes (VRESCMP) gives aliases in the toy suite only (R5).
  - Neither deviation affects EUF.
- **Structural attacks that survive real parameters exist only for weakened variants,** apart from R8 (§10). R8 applies to V0 and VSRC, but at about `2^256/q_S` work, so it bears on tightness rather than practicality.
  - Truncated challenges, VTRUNC(b): about `2^b` hash trials (R1, R2).
  - VNORANGE: SUF only (R6).
- **The post's single shared hash.** No attack exploiting it was found among the strategies considered (R4, R7). It does change the proof, which needs one hash table with a single fork index and one extra `2/M` term (§6). That argument also covers the toy-suite VSRC, which was [open] in the previous draft. **[argued]**

- **The flat challenge of post 5 (VFLAT).** One tagged hash over `(R_1, R_2, P_1, P_2, M)` gives the standard Fiat–Shamir transform of the AND of the two Schnorr proofs. Every A, B, C and SUF statement holds with a smaller loss than nested SPEC v0.1: no inner-collision, late-preimage, combiner-programming or SUF companion term, and the same fork penalties (§9). **[Lean]**: kernel-checked in all six games, both directions (PRs #35, #36). The broken-curve games rest on O-7, as for v0.1. Post 5's "doesn't affect the arguments in the ROM" holds qualitatively. Quantitatively, the nested form's current proofs carry `q²/2^256` terms that the flat form does not. VFLATSRC, post 5 read literally (untagged, `ctx` empty), has the same twelve theorems by a lossless transfer to VFLAT (PR #39). **[Lean]**
- **O-2 tightness (§10).** The nested forms' `q²/2^256` terms partly reflect a real attack (R8). With `q_S` signatures on one message, grinding a companion commitment until its inner digest hits any signer's costs about `2^256/q_S`. That gives an SUF win in L/K/B for both v0.1 and VSRC, and a changed-companion-key EUF win in K/B for VSRC. VFLAT is immune. **[argued]**, **[demo]** at truncated width. A fork at the inner query was tried as a tighter proof for the nested forms. With balanced query budgets it does not improve the inferred advantage (**[argued]**). v0.1 EUF and small `q_S` stay **[open]**.

## 1. Scope and labels

Labels are those of [security-proof.md](security-proof.md#labels): **[proved]** (kernel-checked, cited by name; written **[Lean]** for the variant theorems below), **[argued]** (a written argument here, unchecked by machine), **[open]**, **[expert claim]**. **[demo]** marks a runtime demonstration at reduced width. Runtime experiments are measurements on stated inputs. They are never proofs. A toy-group forgery disproves nothing, because toy discrete logs are trivial.

The games are those of security-proof §2: EUF-CMA, L_j (leaked key), K_j (adversarial companion key), B_j (broken group, with DL-O_j), and their SUF versions. `i` is the surviving index and `j = 3 − i`.

**What is proved for V0 (SPEC v0.1).**
- Theorems A_1 and A_2 (game L_j) are **[proved]** (RESULTS.md, PRs #10 and #14).
- Theorems B_1 and B_2 (game K_j) are **[proved]**: `Companion.First.theorem_B₁`, `Companion.Second.theorem_B₂` and their corollaries (RESULTS.md, PR #16). They reduce to ordinary DL_i.
- Theorems C_1 and C_2 (game B_j) are **[proved]** relative to `DL_i^{DL-O_j}`: `Broken.First.theorem_C₁`, `Broken.Second.theorem_C₂` and their corollaries (RESULTS.md, PR #17). The surviving discrete log is hard with oracle access to companion logarithms only under SPEC O-7, which stays **[open]**.
- The SUF versions of A, B and C are **[proved]** (Stage 7.5, PR #19). SUF-B is relative to `DL_i^{DL-O_j}`.

Every statement about another variant is a transfer argument and **[argued]**, except three variants that now have their own Lean theorems: VSRC (real suite, PRs #24–#31), VFLAT (real suite, PRs #34–#36) and VFLATSRC (real suite, PR #39). Those are marked **[Lean]**.

## 2. Frozen variants

The first six were frozen on 2026-12-10, the next three on 2026-12-11, VFLAT and VFLATSRC later on 2026-12-11, and VDIG(b) and VSRCDIG(b) still later on 2026-12-11 (for §10), each before any experiment that uses it. Git history records each later freeze as a separate commit before the experiments. Each variant differs from SPEC v0.1 in exactly the listed points. Everything else stays as in v0.1: groups, `ser_i` and key decoding, scalar widths and canonical ranges, the domain `𝒟`, signing, and Verify steps 1–6. A variant may add a `ChallengeInvalid` check after step 2. The executable definitions are in [`reference/variants.py`](../reference/variants.py).

| Id | Frozen | Changes from SPEC v0.1 |
|---|---|---|
| **V0** | 2026-12-10 | None |
| **VSRC** (source-derived) | 2026-12-10 | One untagged hash `h = SHA-256` for all three roles: `e_1 = h(ser_1 R_1 ‖ ser_1 P_1 ‖ m)`, `e_2 = h(ser_2 R_2 ‖ ser_2 P_2 ‖ m)`, `e = h(e_1 ‖ e_2)`. There is no tag, suite ID, context or length prefix, and no key in the combiner. `ctx` must be empty, otherwise `ContextUnsupported` |
| **VNOKEY** | 2026-12-10 | The combiner is `H_c(h_1 ‖ h_2)`, so the keys appear only in the inner hashes |
| **VRED** | 2026-12-10 | The transmitted challenge is `e := int(H_c(X)) mod n_1`, as 32 bytes, with `c_1 = c_2 = int(e)`: one common challenge domain `[0, n_1)`. Verify adds `ChallengeInvalid` if `int(e) ≥ n_1` |
| **VTRUNC(b)** | 2026-12-10 | The challenge is `c = ⌊int(H_c(X)) / 2^{256−b}⌋`, sent as a 32-byte integer, with `c_i = c mod n_i`. Verify adds `ChallengeInvalid` if `c ≥ 2^b` |
| **VZREJ** | 2026-12-10 | Sign refuses, and Verify returns `ChallengeInvalid`, when `c_1 = 0` or `c_2 = 0` |
| **VSHARED** | 2026-12-11 | SPEC v0.1's three hash inputs, byte for byte, but all three roles use one untagged `h = SHA-256`: `H_1 = H_2 = H_c = h` |
| **VNORANGE** | 2026-12-11 | Verify step 2 has no canonical range check. `s_i` is any integer of its fixed width, and reconstruction uses `s_i mod n_i` |
| **VRESCMP** | 2026-12-11 | Verify step 6 compares the residues `(c_1, c_2)` of the recomputed challenge with those of the transmitted `e`, instead of the bytes |
| **VFLAT** | 2026-12-11 (after [post 5](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5)) | No inner digests. The challenge is one flat tagged hash, `e = H_{T_f}( ser_1(R_1) ‖ ser_2(R_2) ‖ ser_1(P_1) ‖ ser_2(P_2) ‖ M )`, with `T_f = SID ‖ "/flat"`. `H_tag`, `SID` (so the suite), the message block `M` (so `ctx`), `ser_i` and the 32-byte raw `e` are v0.1's (§4.1–§4.2). `T_1`, `T_2` and `T_c` are not used. The length domain's overhead becomes `D = 64 + 2(w_1 + w_2) + 12`: `276` bytes (real) and `88` (toy), in place of v0.1's 210 and 84, so the single input still stays below SHA-256's limit. Everything else is v0.1's |
| **VFLATSRC** | 2026-12-11 (after post 5) | The literal untagged reading of post 5's `e = h(R_2, R_5, P_2, P_5, m)`: `e = SHA-256( ser_1(R_1) ‖ ser_2(R_2) ‖ ser_1(P_1) ‖ ser_2(P_2) ‖ m )`. There is no tag, suite ID, context or length prefix. `ctx` must be empty, otherwise `ContextUnsupported`, as in VSRC. The domain is VFLAT's. Everything else is v0.1's |
| **VDIG(b)** | 2026-12-11 (for §10) | Each inner digest `h_i` is cut to its first `b/8` bytes (`8 ∣ b`, `8 ≤ b ≤ 256`) before the combiner, so `e = H_c(ser_1 P_1 ‖ ser_2 P_2 ‖ h_1[:b/8] ‖ h_2[:b/8])`. The 32-byte `e`, the tags and everything else are v0.1's. `VDIG(256)` is V0. A test-only scaling device: it makes the inner-digest hits of §10 measurable at small `b`, as VTRUNC(b) does for the challenge |
| **VSRCDIG(b)** | 2026-12-11 (for §10) | VSRC with each inner digest cut to its first `b/8` bytes: `e = h(e_1[:b/8] ‖ e_2[:b/8])`. Everything else is VSRC's. `VSRCDIG(256)` is VSRC. Test-only, as VDIG(b) |

**Which variant isolates which question.**

| Question (charter §7.6 and the Stage 7.6 request) | Variant |
|---|---|
| No key binding in the combiner | VNOKEY; VSRC also has it |
| The source's `e = h(e_1, e_2)` (the post's `h(e_2, e_5)`) | VSRC |
| The post's single shared `h` | VSHARED isolates it; VSRC also has it |
| A challenge reduced to a smaller common domain | VRED (`[0, n_1)`), VTRUNC(b) (`[0, 2^b)`) |
| `c_i = 0` handling | V0 accepts; VZREJ rejects |
| Encoding malleability (for SUF, §3) | VNORANGE (scalars), VRESCMP (challenge) |
| Nested `e = h(e_1, e_2)` against one flat hash ([post 5](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5)) | VFLAT (tagged, SPEC encodings); VFLATSRC (post 5 read literally) |

**VSRC decomposes into three changes from V0:**
1. the shared untagged hash, which is VSHARED's change;
2. the keyless combiner, which is VNOKEY's change;
3. its own encoding: no suite ID, no `ctx`, no length prefixes, and a 64-byte combiner input.

Its challenge semantics (`c_i = int(e) mod n_i`, `c_i = 0` accepted, byte comparison) are V0's. §5 and §6 treat the three changes separately and then combine them.

**VSRC normalizations** relative to the [source post](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1). Item (a) corrects an apparent typo. Items (b)–(e) are choices this variant makes where the post is silent or inconsistent. Item (f) keeps the post as written.

- (a) Typo correction: `R_5 = k_5 G_5`, not `x_5 G_5` (SPEC §1 item 2).
- (b) The inner field order is `(R, P, m)`. That is how the post's shared-`e` section defines `e_2` and `e_5` and writes verification. Its expanded signing line writes `(P, R, m)`.
- (c) Encoding choice (this variant's, not the post's): tuples are plain concatenation, points are SEC1 compressed with fixed width, `m` is a raw suffix, and the combiner takes the 64-byte `e_1 ‖ e_2`. The post gives no encoding. This one parses uniquely, because every field before `m` has a fixed width.
- (d) The tuple order `(s_2, s_5, e)` follows the post. The scalar widths 32, 66 and 32 are this variant's choice. The post leaves the P-521 ("BIP340.521") encoding open.
- (e) Range, key and identity checks follow v0.1. The post is silent on them. R6 shows what dropping the range check would cost.
- (f) The post's single shared `h` is kept, as the charter requires, so the three roles share one oracle.

A result about VSRC is a result about this defined variant. It is not about any other byte construction the post might be read as describing.

## 3. The SPEC v0.1 signature encoding and strong unforgeability

A V0 signature is `s_1 (32 bytes) ‖ s_2 (66 bytes) ‖ e (32 bytes)`, 130 bytes in the real suite. Verify accepts it only if:
- the length is exact (step 1);
- `s_1 < n_1` and `s_2 < n_2` (step 2);
- both keys are canonical compressed encodings (step 3);
- both reconstructed nonces `R'_i = s_i G_i − c_i P_i` are non-identity (step 5);
- the raw bytes `e` equal `H_c(X)` (step 6).

**Lemma U (unique response).** Fix the decoded keys `P_1, P_2` and a 32-byte `e`, and let `c_i = int(e) mod n_i`. For each pair of points `(R_1, R_2)` there is exactly one pair `(s_1, s_2) ∈ [0, n_1) × [0, n_2)` with `s_i G_i = R_i + c_i P_i`. This holds also when `c_i = 0`, where `s_i` is the logarithm of `R_i`. **[argued]** `G_i` generates a group of prime order `n_i`, so `s ↦ s G_i` is a bijection from `[0, n_i)` onto `𝔾_i`.

**Lemma E (no encoding aliases).** An accepted 130-byte string is the canonical encoding of its decoded triple `(s_1, s_2, e)`. **[argued]**
- The fields have fixed offsets.
- Step 2 accepts only one integer per residue class.
- `e` is compared as raw bytes, not as residues.
- Each public key has exactly one accepted encoding, since uncompressed, hybrid and `x ≥ p` forms are rejected (`test_key_encoding_unique`, and `test_curves.py`).

**Proposition S (SUF for V0).** Let `σ ≠ σ'` be two signatures accepted for the same keys and the same `(ctx, m)`. By Lemma E their decoded triples differ. **[argued]**
- If `e' ≠ e`, the combiner inputs differ, because `H_c` is a function.
- If `e' = e`, Lemma U gives `R'_k ≠ R_k` for some `k`. `ser_k` is injective on non-identity points, so the two inner inputs for component `k` differ. Then:
  - either `h'_k ≠ h_k`, so the combiner inputs `X' ≠ X` are different strings with the same output `e`;
  - or `h'_k = h_k`, which is an `H_k` collision.

In the reduction of Theorems A_i and B_i, `σ` is a signing reply, whose combiner input `X` is a programmed point. A fresh combiner input `X'` is handled exactly as a fresh-message forgery: it is not programmed, so the reduction forks on it. What remains is the programmed-cell case `X' = X`. There, key binding makes the keys equal, so `h'_i = h_i` and `h'_j = h_j`.
- If the component-`i` inner inputs differ, that is an `H_i` collision, already inside `δ_i` (`Coll_i`).
- If the component-`j` inner inputs differ, that is an `H_j` collision. This is the one new term.
- Otherwise `R_1, R_2` and the message agree, so `σ' = σ` by Lemmas U and E, and `σ'` is not fresh.

Hence the anticipated SUF loss is `δ_i^{SUF} = δ_i + q_j(q_j − 1)/(2M)`. Here `q_j` counts every `H_j` definition: the adversary's, one per Sign, and the final Verify's. **[argued]**
- There is no late-preimage term for `H_j`, because the final Verify's evaluation is in the table.
- There is no zero-residue term, because Lemma U covers `c_i = 0`.
- There is no encoding term, because of Lemma E.

The fork term `μ_i/M` is unchanged. This sharpens the `q_j²/(2M)` of the earlier §5.4 sketch. It is the target the Proof lane adopted for Stage 7.5 (reviewed 2026-12-11), and security-proof §5.4 now states it.

**Measured on the real suite** ([`reference/test_variants.py`](../reference/test_variants.py), `TestEncoding`):
- One flipped bit at each of the 130 byte positions (bit `pos mod 8` of byte `pos`, so 130 of the 1,040 single-bit changes) is rejected by V0 (`test_bit_flips_rejected`).
- No other 32-byte `e` has the same residues, since `c_2 = int(e)`, so no residue alias exists (`test_residue_partners_real_none`).
- All 127 scalar aliases `s_2 + k·n_2` of a fixture signature are rejected with `ScalarOutOfRange2` (`test_scalar_aliases_norange_only`).

**Answer to the Stage 7.5 question.** SPEC v0.1's 130-byte encoding has no structural malleability that would make SUF false. **[argued]** The two deviations that would break SUF are R5 and R6 in §4.

## 4. Attack reports

Each report names the variant, the game, the adversary's capabilities, how to reproduce it, and how its cost scales. Reproduction:
- `python3 -I reference/attacks.py --scaling --seeds 32` takes about 20 s (2026-12-11, Python 3.14.8). Its output is identical to the 2026-12-10 run, since the seeds are fixed.
- The tests are in [`reference/test_variants.py`](../reference/test_variants.py).

| Attack | Variant | Game | Mean trials | Expected |
|---|---|---|---|---|
| R1 `challenge_guess` | VTRUNC(4) | EUF-CMA | 20 | 16 |
| R1 `challenge_guess` | VTRUNC(8) | EUF-CMA | 217 | 256 |
| R1 `challenge_guess` | VTRUNC(12) | EUF-CMA | 3661 | 4096 |
| R1 `challenge_guess` | VTRUNC(16) | EUF-CMA | 71151 | 65536 |
| R2 `companion_grinding` | VTRUNC(4) | L_1 | 15 | 16 |
| R2 `companion_grinding` | VTRUNC(8) | L_1 | 259 | 256 |
| R2 `companion_grinding` | VTRUNC(10) | L_1 | 1052 | 1024 |
| R3 `zero_residue`, toy | V0 | L_2 | 58830 | 65521 |
| R6 `scalar_aliases` | VNORANGE | SUF-CMA, one Sign query | 0 (127 aliases) | 127 or 128 |

Each mean is over 32 seeds. Under the geometric approximation of R1 and R2, which holds over the measured range, the relative standard error is about 18%.

**R1. Challenge guessing.** VTRUNC(b), game EUF-CMA. The adversary has no key and makes no signing query. It needs only the public keys and hash evaluations. Real secp256k1 and P-521 arithmetic is used.
- Method: fix `(s_1, s_2, c)` and set `R_i = s_i G_i − c_i P_i`. Vary the message until the truncated combiner output equals `c`.
- Success probability after `t` **fresh** combiner definitions is `1 − (1 − 2^{−b})^t ≤ t/2^b`. Distinct messages give distinct inner inputs, but their digest pairs `(h_1, h_2)` can repeat. A repeat gives no fresh combiner input, and among `t` trials that happens with probability at most `t(t − 1)/(2M²)`. So the per-trial success probability is `2^{−b}` up to that allowance, and the expected cost is about `2^b` trials, plus two scalar multiplications per curve in total. **[argued]**
- **Measured:** only `b ∈ {4, 8, 12, 16}`. The forgery is accepted by VTRUNC(b) and rejected by V0 (`test_challenge_guess_real_curves`).
- **Extrapolated to V0** (`b = 256`, not run): the same strategy succeeds with probability about `t/2^256` after `t` evaluations, in EUF-CMA and hence in every game. Every security statement for V0 is therefore bounded by a term of order `t/2^256`, whichever curve survives. **[argued]**
  - This is one strategy's success probability, kept symbolic per the charter.
  - It does not settle whether the 32-byte challenge is adequate (O-1, O-2 stay [open]), and it disproves nothing about V0.
  - [Delving post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3) states that "a 256-bit $e$ hash suffices". **[expert claim]** Nothing here depends on it.
- The same strategy applies unchanged to VSRC, VSHARED and VNOKEY, with the same `t/2^256`.

**R2. Companion grinding.** VTRUNC(b), game L_1. The adversary knows `x_1` (secp256k1 broken). The message is fixed, and only the broken component's nonce `k_1` varies.
- Cost: about `2^b` trials, with one secp256k1 point addition per trial.
  - That is a geometric approximation. Distinct nonces `k_1` can give the same `h_1` (an `H_1` collision, probability at most `t²/(2M)` among `t` trials), and then the combiner input repeats.
  - The nonce enumeration cycles only after `n_1 − 1` trials.
  - The approximation is claimed only for `t ≪ min(√M, n_1)`, which covers the measured range. **[argued]**
- Meaning: with this strategy, adaptive control of the broken component's combiner contribution gives one fresh challenge per combiner evaluation, as security-model §8 argues. The measurements show no advantage beyond that. **[argued]** This is evidence about one strategy, not a proof that no better one exists. Theorem A_2 is the proof-side statement for V0.

**R3. Zero residue.** V0, game L_2. The adversary knows `x_2` and does not use `x_1`.
- Method: grind messages until `c_1 = 0`. Then `s_1 = k_1` satisfies component 1.
- Cost: `M / |φ_1^{-1}(0)|`.
  - That is about `n_1 = 65521` in the toy suite, as measured.
  - It is `2^255` in the real suite, where `φ_1^{-1}(0) = {0, n_1}` (`test_real_zero_residue_set`).
- **A toy forgery alone disproves nothing.** Its value is to show why VZREJ and V0 differ only by a term of order `μ_1/M` per combiner evaluation (§5).

**R4. Attacks that were considered and not found.** These are heuristic estimates in the random-oracle model. No reproducible search was run. **[argued, heuristic]**
- **Key substitution under V0.** Fix an honest `σ = (s_1, s_2, e)` on `(ctx, m)`. A different key pair under which `σ` verifies needs a new combiner input `X' ≠ X` with `H_c(X') = e`. That has probability at most `t/M` over `t` evaluations.
- **Companion-key reuse under VNOKEY and VSRC (game K_j).** The adversary knows `x_j`, has a fixed honest `σ` on a queried message, and wants acceptance under `P_j* ≠ P_j`. `R'_i` and `c_i` are fixed by `σ`, so acceptance needs one of two things:
  - an inner digest `h_j* = h_j` for a signer-chosen target, which is a second preimage;
  - a different combiner input with the fixed output `e`.

  Both have probability at most `t/M` per target, so `Q_S·t/M` over `Q_S` signatures. The adversary cannot turn this into a birthday attack: the target digest contains the signer's fresh `R_j`, which the adversary does not control. The proof term `q_j(q_j − 1)/(2M)` of §5 is a convenient upper bound for it, not an attack cost.
- **Cross-role reuse under a shared hash (VSHARED, VSRC).** Every value the honest signer computes with `h` is computable by anyone from public data. The signer's inner evaluations use `R_i`, which can be reconstructed from the signature. So sharing one oracle gives the adversary no value it could not query itself. The overlap matters to the proof (R7, §6), where it costs one `2/M` term. No strategy exploiting it was found.
- **Cross-suite reuse.** The signature lengths differ, so it is rejected at step 1.

**R5. Residue comparison (VRESCMP; a separation in the toy suite only).**
- In the toy suite, VRESCMP accepts `σ` with `e` replaced by any other 32-byte value with the same residues, that is, `e + k·n_1 n_2`. That is a second signature on the same message, so SUF fails. This is measured on a fixture (`test_residue_partners_toy_rescmp`) and in the vector `toy-hashed-e-partner-minus-n1n2`.
- In the real suite the joint map `e ↦ (c_1, c_2)` is injective, because `c_2 = int(e)` (`DCS.real_second_reduction_identity`, **[proved]** (RESULTS.md); `test_residue_partners_real_none`). So VRESCMP accepts exactly what V0 accepts.
- The separation does **not** survive real parameters. **[argued]** Byte comparison (SPEC §7 step 6) avoids the question.

**R6. Scalar aliases (VNORANGE; SUF, real suite, zero cost).**
- Variant VNORANGE, game SUF-CMA (and every SUF version of §2). The adversary needs one signing reply and no key.
- Method: given `σ = (s_1, s_2, e)`, output `(s_1, s_2 + k·n_2, e)` for any `k ≥ 1` with `s_2 + k·n_2 < 2^528`. Verify reduces `s_2` mod `n_2`, reconstructs the same `R'_2`, and accepts.
- Count: `⌊(2^528 − 1 − s_2)/n_2⌋` aliases. That is 127 or 128 for every `s_2 < n_2`, because `2^528/n_2` is just above 128 (`test_alias_count_bounds`). There is also an `s_1` alias exactly when `s_1 < 2^256 − n_1`, which has probability about `2^{−127.6}` for an honest signature.
- **This attack survives real parameters** and costs nothing beyond one signature (`test_scalar_aliases_norange_only`: 127 aliases accepted by VNORANGE, all rejected by V0).
- It is not an EUF break. Every VNORANGE-accepted signature reduces, scalar by scalar, to a V0-accepted signature on the same message and keys (§5).
- **Relevance to the post.** The post does not state range checks. VSRC adopts v0.1's checks (normalization (e)). An implementation of the post that range-checked the 32-byte secp256k1 scalar, as BIP340 does, but left the 66-byte P-521 scalar unchecked would have this malleability on component 2. **[argued]** SPEC v0.1 step 2 excludes it.

**R7. Role overlap under a shared hash (VSHARED, VSRC; a structural fact, not a forgery).**
- **VSRC, real suite: the roles are disjoint.** Combiner inputs are exactly 64 bytes. Inner inputs are at least 66 bytes (component 1) and at least 134 bytes (component 2) (`test_src_real_roles_disjoint`). So programming `h` at a combiner point never fixes an inner value.
- **VSRC, toy suite: the roles overlap.** An honest signing transcript's combiner input `e_1 ‖ e_2` is also a well-formed component-1 inner input with `|m| = 60`. This is exhibited in `test_src_toy_roles_overlap`.
- **VSHARED, real suite: the roles overlap.** Combiner inputs are exactly `33 + 67 + 64 = 164` bytes, inner-1 inputs are `78 + L` bytes and inner-2 inputs `146 + L`, with `L = |ctx| + |m|`.
  - `attacks.shared_overlap_real` builds an explicit 164-byte string that parses both as an inner-1 input (with `|ctx| = 40`, `|m| = 46`) and as a combiner input. Its slot-2 key field is a valid P-521 encoding (`test_shared_real_roles_overlap`). The search took 60 secp256k1 candidates and one context tweak.
  - So SPEC v0.1's keyed 164-byte combiner input, under a shared untagged hash, loses the length separation that VSRC's 64-byte combiner happens to have.
- **Consequence.** No attack exploiting the overlap was found (R4). The proof cannot use the disjoint-role shortcut for VSHARED or toy VSRC, and §6 replaces it.

**R8. Companion-digest hit (VDIG(b), VSRCDIG(b); V0 and VSRC at real width).** Reported in §10.1 with the O-2 analysis.

## 5. Transfer map

Bounds are relative to the V0 theorems (security-proof §4–§5): `δ_i` with `q_i, q_j, q_c`, selector slots `q_F`, and fork term `μ_i/M`, where `μ_1 = 2` and `μ_2 = 1` in the real suite. Every entry below is **[argued]**, except the rows marked **[Lean]**.

| Variant | A_i (L_j) | B_i (K_j) | C_i (B_j, relative to O-7) | SUF (all three games) |
|---|---|---|---|---|
| V0 | proved | proved (PR #16) | proved relative to `DL_i^{DL-O_j}` (PR #17; O-7 open) | §3: `+ q_j(q_j−1)/(2M)`; proved (PR #19) |
| VZREJ | `+ 2q_c/M` (note 1) | same | same | as V0, plus note 1 |
| VRED | fork term `2/M` for both `i`; `Unq ≤ 2/M` (note 2) | same | same | as V0, plus note 2 |
| VTRUNC(b) | fork term `⌈2^b/n_i⌉/2^b` (note 3) | same | same | as V0, plus note 3; R1 matches |
| VNOKEY | unchanged | `+ q_j(q_j−1)/(2M)` (note 4) | as B_i | as V0 (the same term) |
| VSHARED | one table, `+ 2/M` (§6) | one table, `+ 2/M` (§6) | one table, `+ 2/M` (§6) | one table, `+ 2/M` (§6) |
| VSRC, real | **[Lean]** (PR #29): `δ_i = qs(1/n_i + q_h/(n_i−1) + q_h/M) + q_h(q_h−1)/(2M) + 1/M`, `q_h = qa + 3qs + 3`. The argued version: one table; roles disjoint (R7), so no `2/M` | **[Lean]** (PR #29): same `δ_i`. The single birthday term covers notes 4 and 5 | **[Lean]** (PR #31): same `δ_i`, relative to `DL_i^{DL-O_j}` | **[Lean]** (PR #31): same `δ_i`, no separate companion term |
| VSRC, toy | one table, `+ 2/M` (§6) | as real, `+ 2/M` | as real, `+ 2/M` | as real, `+ 2/M` |
| VFLAT | **[Lean]** (PR #35): `δ_flat,i = Q_S(1/n_i + q_f/(n_i−1)) + 1/M`, same `μ_i/M` (§9) | **[Lean]** (PR #35): same, with no companion term | **[Lean]** (PR #36): same, relative to `DL_i^{DL-O_j}` | **[Lean]** (PR #36): same `δ`, no companion term |
| VFLATSRC | **[Lean]** (PR #39): VFLAT's `δ_flat,i` and fork term, by a lossless transfer; `ctx` empty. No domain separation from other uses of plain SHA-256 (out of scope, §9) | **[Lean]** (PR #39): as VFLAT | **[Lean]** (PR #39): as VFLAT, O-7 relative | **[Lean]** (PR #39): as VFLAT |
| VNORANGE | exact (note 6) | exact | exact | **fails** (R6) |
| VRESCMP | real: equals V0. Toy: not analysed | real: equals V0 | real: equals V0 | real: as V0. Toy: **fails** (R5) |

**Note 1 (VZREJ).** Couple VZREJ and V0 on a common oracle. The games differ only if some fresh `H_c` output lands in `{0, n_1}`, the raw outputs with a zero residue in the real suite. Any such output is a fresh uniform value, so the bound covers adaptively chosen signing messages that revisit exposed points. In the toy suite the set is larger, and the term is `q_c·|{e : c_1 = 0 ∨ c_2 = 0}|/M`. VZREJ and V0 are equivalent up to that term. The same coupling applies in every game.

**Note 2 (VRED).**
- The simulator samples a uniform **raw** output `u ← {0,1}^256`, transmits `e = u mod n_1` and programs `H_c(X) := u`.
- The composed residue maps `φ_i(u) = (int(u) mod n_1) mod n_i` have maximum fiber 2 **for both** `i`, so the fork term is `2/M` in A_1 and in A_2.
- `Unq ≤ 2/M`.
- A_2 loses its injectivity, and A_1 gains nothing.
- VRED signs identically to V0 unless `int(H_c) ≥ n_1`, which has probability about `2^{−127.7}` per point. Moving the reduction into the challenge does not remove the residue issue.

**Note 3 (VTRUNC(b)).**
- The simulator samples a uniform raw `u`, transmits `c = ⌊u/2^{256−b}⌋` and programs `H_c(X) := u`, so `H_c` answers stay full-width.
- Lemma F is applied to `ψ_i(u) = ⌊u/2^{256−b}⌋ mod n_i`. Its maximum fiber is `μ_i^{(b)} = 2^{256−b}·⌈2^b/n_i⌉`. That is `2^{−b}` per fork when `2^b ≤ n_i`. For `b = 256`, VTRUNC is V0.
- The programming-conflict term stays `q_c/M`, and `Unq ≤ μ_i^{(b)}/M`.
- R1 and R2 show matching `2^b`-trial strategies, so the bound is tight in `b` up to constants.

**Note 4 (keyless combiner).**
- In K_j, Lemma B's first case (`P_j* ≠ P_j` makes `X*` fresh) fails. `X* = h_1* ‖ h_2*` can equal a programmed point if `h_j* = h_j` for inputs that differ in the key field, which is an `H_j` collision.
- Charging `q_j(q_j − 1)/(2M)` restores the lemma. The `Q_S·q_j/M` second-preimage bound of R4 also suffices.
- L_j is unaffected, because its forgery keys are the honest ones. B_j adds nothing, because DL-O_j answers are independent of `h`.
- Since the B_i proof's case split uses the slot-`j` field of the combiner input (`Encoding.combineInput_injective`), its Lean form would need a new case under VNOKEY.

**Note 5 (VSRC).** Combine §6 (one table), note 4 (no key binding) and VSRC's encoding.
- The encoding is injective. Every field before `m` has a fixed width, so distinct `(R_i, P_i, m)` give distinct inner inputs, and the 64-byte combiner input determines `(e_1, e_2)`.
- `ctx` is empty by definition, so VSRC has no context binding. That is a property of the variant, not a forgery.
- No separation from V0 was found in any game.

**Note 6 (VNORANGE).** The map `(s_1, s_2, e) ↦ (s_1 mod n_1, s_2 mod n_2, e)` sends every VNORANGE-accepted signature to a V0-accepted signature on the same keys and message. It preserves message freshness and the K_j predicate. So every EUF-type bound for V0 holds for VNORANGE with no loss, and only SUF fails.

**Out of scope: an other-scheme output as the challenge.** Delving post 2 ([post-9954](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2)), retracted by its author, uses a hash of the SHRINCS signature as the P-521 challenge.
- Post 3 ([post-9961](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3)) calls it a reinvention of Birds-of-Prey 2.
- Post 4 ([post-9962](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4)) agrees that its assumption (an information-theoretic commitment to `e`) is strong.

That is a **different construction**. In every variant above, each component's contribution to the combiner is a hash of that component's own transcript, never another scheme's output. None of the theorems or transfers here apply to it, and it is not analysed.

## 6. One hash table: the transfer for VSHARED and VSRC

**Historical argument.** This section is the written transfer made before the Lean proofs. For VSRC in the real suite it is superseded by the kernel-checked bound (PRs #29, #31; [RESULTS](../RESULTS.md#milestone-7-progress)). That bound has one birthday term `q_h(q_h−1)/(2M)`, which covers the companion collision, and needs no `+2/M` final-evaluation term at real widths. The argument below still stands for VSHARED and the toy-suite VSRC. **[argued]**

The V0 reduction (security-proof §4.1) keeps three tables and assigns selector indices only to fresh `H_c` definitions. Under one shared `h`, a string can be defined in one role and used in another (R7). The argument below replaces the three tables by one. **[argued]**

**Setting.** One lazily sampled table `T` for `h`. Every definition gets the next index in one sequence: an adversary query, an evaluation inside Sign, a point programmed by the simulated Sign, or an evaluation by the final Verify. `q_h` is the total number of definitions, and the selector has `q_h + 1` slots.

**Simulation.** The simulated Sign is security-proof §4.2's, with these steps:
1. Sample `u` and `s_i`, and set `R_i = s_i G_i − φ_i(u) P_i`.
2. Sign component `j` honestly with the leaked `x_j`.
3. Evaluate both inner inputs through `T`.
4. Program `T(X) := u`, aborting if `X` is already defined.

A programmed value is uniform and independent of everything else, which is the distribution of an honest evaluation. So a programmed point used later in another role (as an inner input) is still correctly distributed. The abort event needs either:
- the inner input for `R_i` to be already defined, at most `q_h/(n_i − 1)`, since `R_i` is uniform on `𝔾_i \ {O}` up to the `1/n_i` term;
- or the fresh digest `h_i` to put `X` among the defined points, at most `q_h/M`.

So `bad_sim ≤ Q_S(1/n_i + q_h/(n_i − 1) + q_h/M)`, which is security-proof §4.2's form with `q_i, q_c` replaced by `q_h`.

**Selection.** Select the index at which the forgery's combiner input `X*` was first defined. There are three cases.
- **(a) `X*` was programmed by Sign.** In L_j and EUF-CMA this is security-proof §4.3's no-programmed-forgery lemma. In K_j and B_j, which share K_j's win predicate (a changed companion key wins even on a signed message), it is Lemma B (security-proof §5.2). For a keyless combiner, Lemma B's first case needs note 4's companion-collision term.
- **(b) `X*` was first defined by an evaluation inside the final Verify.** With one table there are two ways this can happen.
  - The final combiner evaluation defines `X*`. That is V0's `Unq` event, bounded by `μ_i/M`.
  - New with a shared table: an earlier **inner** evaluation of the final Verify has input `Y_k* = X*`. Its fresh output `h(Y_k*)` lands in `X*` at the digest offset `k`. But `Y_k*` was fixed before that output was sampled, so the output must equal bytes that are already fixed. Each of the two inner evaluations does so with probability `1/M`.

  So `Unq ≤ μ_i/M + 2/M` under one table. Codex review found this case (2026-12-11). With fixed `Y_1 = X*` and independent inner outputs, the acceptance probability of such an output is `1/M + (1 − 1/M)/M²`, which exceeds V0's `1/M` when `μ_2 = 1`. The extra term is therefore needed, and `2/M` covers it.
- **(c) Otherwise.** `X*` was first defined by an adversary query or by an honest evaluation inside Sign or Verify. Its value is an unprogrammed lazy sample, and the replay fork resamples it and everything after it.

  If that index lies inside a Sign call, the call's later steps are recomputed in the second run. They depend on the new value only through `T`, and the simulation is perfect in both runs. That is all the general forking lemma needs.

**Fixing and extraction.** Both runs share the prefix before the fork index, so `X*`, its digest fields and its key fields are the same strings in both runs. For the surviving component's inner input `Y_i*` there are three cases.
- `Y_i*` was first defined before the fork index. Its value is then shared by both runs, and `¬Coll` makes it the unique preimage of `h_i*`.
- `Y_i*` was first defined after the fork index. That is `Late_i`, bounded by `q_h²/M` as before.
- `Y_i* = X*`. Then `h(Y_i*)` is the forked value, which differs between the runs, while `X*` contains the fixed bytes `h_i*`. So the forgery cannot verify in both runs, and the case contributes nothing to `frk`.

Extraction then proceeds as in security-proof §4.4: same `R_i*`, two residues `φ_i(u) ≠ φ_i(u')` by Lemma F with the same `μ_i`, and `DCS.extract_secret`.

**Result.** Theorems A_i, B_i and C_i transfer to VSHARED with `q_i, q_j, q_c` replaced by `q_h`, `q_F = q_h + 1`, the same `μ_i`, and an extra `2/M` in `Unq`. They transfer to VSRC in both suites in the same way, adding note 4's term in K_j and B_j. SUF transfers with §3's term in `q_h`. **[argued]** In the toy suite this closes the item that the previous draft left [open], though toy parameters carry no security.

**Not covered.** Domain separation from other protocols that also use plain SHA-256 is outside these games. **[open]**, and out of scope. SPEC v0.1's tags provide it, and VSRC and VSHARED drop them.

## 7. What this shows and what it does not

- **For the post-1 construction (as VSRC):** no structural attack in EUF-CMA or EUF-L_j; argued transfers of all V0 theorems with symbolic losses (now **[Lean]**); and the generic `t/2^256` strategy (R1) there. In SUF and in K_j/B_j, R8 (§10) costs about `2^256/q_S`, which matches the birthday term of the proved bound when `q_S ≈ q`.
  - It does not show that no better attack exists.
  - It does not cover other readings of the post's encoding, or VSRC without range checks (R6).
  - It does not cover the post's later proposals (posts 2–4), as stated under the out-of-scope paragraph in §5.
- **For SPEC v0.1:** an argued SUF proposition with a named single extra term, and measured absence of bit-flip, scalar-alias and residue-alias acceptance on the real suite. The SUF proposition is now kernel-checked (PR #19).
- **Attacks that survive real parameters:** only on VTRUNC(b) (`2^b`, EUF) and VNORANGE (zero cost, SUF only). Both are deliberate weakenings. R8 (§10) applies to V0 and VSRC at real width, but at about `2^256/q_S` it is a tightness statement, not a practical attack.
- **For the flat challenge (VFLAT, post 5):** kernel-checked theorems in all six games with a strictly smaller simulation error than nested v0.1 **[Lean]**. The source author's stated reasons for nesting are readability and modularity, not security ([post 6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6), §9).
- No concrete security level is claimed for any variant (charter).

## 8. Reproduction

From the repository root:

```bash
python3 -I -m unittest discover -s reference -p 'test_*.py'   # 97 tests
python3 -I reference/attacks.py --scaling --seeds 32           # the §4 table, about 20 s
python3 -I reference/attacks.py --digest --seeds 32            # the §10 (R8) table, about 4 min
```

Last run 2026-12-11, Python 3.14.8, OpenSSL 3.6.5: 97 tests passed and none were skipped, in 20 s.

## 9. The flat challenge (VFLAT, post 5)

[Post 5](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5) (`AdamISZ`, 2026-12-11) reads the construction as the AND of two sigma protocols. It asks why post 1 nests `e = h(e_2, e_5)` rather than hashing once, `e = h(R_2, R_5, P_2, P_5, m)`, and expects no difference in the ROM. VFLAT and VFLATSRC (§2) were frozen to answer this before any experiment. The argument below was written first, as **[argued]**. For **VFLAT in the real suite it is now kernel-checked**, in the classical ROM over abstract prime-order groups (**[Lean]**, PRs #34–#36), and for VFLATSRC by a lossless transfer to VFLAT (**[Lean]**, PR #39). The toy suite remains **[argued]**.

**Lean theorems** (`security/DualCurveSecurity/Flat/`; [RESULTS](../RESULTS.md#milestone-7-progress)):
- Definitions (PR #34): `Flat.Scheme`, `Flat.Games`, `Flat.Adapter`. These include `flatInput_injective` and `canonical_bytes_at_input`, the deterministic step of case 1 below.
- L and K, EUF (PR #35):
  - `Flat.Reduction.{First,Second}.theorem_A₁/A₂` (game L) and `theorem_B₁/B₂` (game K), with the exact loss `Flat.Reduction.error`.
  - These reduce to **ordinary DLᵢ**.
- C and SUF (PR #36):
  - `Flat.Broken.{First,Second}.theorem_C₁/C₂` and `theorem_suf_B₁/B₂` reduce to **DLᵢ relative to the companion-DL oracle (O-7, [open])**.
  - `Flat.Strong.{First,Second}.theorem_suf_L₁/L₂/K₁/K₂` reduce to ordinary DLᵢ.
- Every family has query, zero-query, primitive-draw budget (`2(4N+3)`) and `_certified` forms.
- VFLATSRC (PR #39): `FlatSource.{First,Second}.theorem_A/B/C` and `theorem_suf_L/K/B` in both directions, with twelve `_certified` forms. Each is a Flat headline applied through an exact experiment equality, with no extra loss ([report](../security/DualCurveSecurity/FlatSource/REPORT.md)).

**Setting.** One random oracle `H_f` (tagged, so separate from every other hash in the games) with `q_f = Q^A_f + Q_S + 1` queries: the adversary's, one per signing query, and the final verification. `i` survives and `j = 3 − i`. The signature encoding, Lemma U and Lemma E (§3) are v0.1's.

**Simulation (games L_j, K_j, B_j).** To sign `M`, draw a raw `e` uniformly, draw `s_i` uniformly in `F_i`, and set `R_i = s_i G_i − c_i P_i`. Abort if `R_i = O`, which has probability `1/n_i`. The companion side is honest: the reduction holds `x_j` in all three games. Program `H_f(X) := e` at `X = ser_1(R_1) ‖ ser_2(R_2) ‖ ser_1(P_1) ‖ ser_2(P_2) ‖ M`, and abort if `X` is already defined. `X` contains `ser_i(R_i)`, and `R_i` is uniform on `𝔾_i \ {O}` and independent of the at most `q_f` defined inputs, so that abort has probability at most `q_f/(n_i − 1)`. This is the textbook Schnorr simulation, done once.

**Forgery classification.** Let `X*` be the flat input reconstructed from an accepted forgery. Its `H_f` value was defined in one of three ways:
1. **By a signing query.** Then `X* = X` for some signing reply. The fields before `M` have fixed widths, `ser_i` is injective on non-identity points, and `M` parses uniquely. So `R_1, R_2, P_1, P_2, ctx` and `m` all agree with that reply. The raw `e` agrees too. By Lemma U the scalars agree, and by Lemma E the bytes agree. So the message is not fresh (EUF), the pair is not fresh (SUF), and the companion key is unchanged (K_j, B_j): the forgery does not win. This step is deterministic and costs nothing. It replaces the nested proof's inner-collision event and, for SUF, its companion-collision term (§3). The keyless nested variants also need that term in K_j and B_j (note 4).
2. **By an adversary query.** This is the forked query.
3. **Not before the final verification.** The challenge is then a fresh uniform string, accepted with probability `1/M`.

**Fork and extraction.** Fork at the adversary's `H_f` query for `X*`. Both branches share the prefix up to that query, so they share `X*` and with it `R_i`, `P_i` and `M`. No fixing lemma, collision event or late-preimage event is needed, because the forked input contains the surviving commitment itself. Distinct challenges give the witness by special soundness, with Lemma F's residue filter for `i = 1`. So the fork term is unchanged: `a(a/q_F − μ_i/M)`, with `μ_1 = 2`, `μ_2 = 1` and `q_F ≤ Q^A_f`.

**Result.**

```
δ_flat,i = Q_S (1/n_i + q_f/(n_i − 1)) + 1/M
```

The same `δ` serves EUF, L_j, K_j and B_j and all their SUF versions, with the fork term above. B_j forwards DL-O_j exactly as C_i does and targets `DL_i^{DL-O_j}`, so O-7 is unchanged.

| Term of nested v0.1's `δ_i` | VFLAT |
|---|---|
| `Q_S/n_i` (identity abort) | kept |
| `Q_S q_i/(n_i − 1)` (inner input already defined) | kept, as `Q_S q_f/(n_i − 1)`: the flat input already defined |
| `Q_S q_c/M` (combiner input already defined) | **gone**: the programmed input contains `R_i`, so the `n_i` term above covers it |
| `q_i(q_i − 1)/(2M)` (inner collision) | **gone** |
| `q_i q_c/M` (late preimage) | **gone** |
| `1/M` (unqueried challenge) | kept |
| SUF companion term `q_j(q_j − 1)/(2M)` (v0.1's EUF K/B bounds have none; keyless VNOKEY and the argued VSRC transfer add it in K/B too, note 4; the real-suite VSRC Lean bound absorbs it in its single birthday term) | **gone** (case 1 above) |
| Fork penalty `μ_i/M` | kept: the 32-byte `e` and the reduction mod `n_1` are unchanged |

**VFLATSRC** (post 5 read literally, untagged, `ctx` empty). There is only one hash role, so the cross-role overlap of §6 and R7 does not arise. The input still parses uniquely: four fixed-width fields followed by `m`. The same argument and the same `δ` apply. **[Lean]** (PR #39): `FlatSource` routes every raw adversary hash input injectively to a Flat address, forwards empty-context Sign requests and proves each experiment equal to VFLAT's, so all twelve headlines hold with `δ_flat,i` and the original `qa`, `qs`. Only the query-bound forms are lifted, not the zero-query or draw-budget corollaries. Interactions with other protocols that also use plain, untagged SHA-256 lie outside these games and stay out of scope. **[open]**, out of scope, as for VSRC.

**What Lean confirmed.** The kernel-checked loss is exactly `δ_flat,i` above, with `q_f = qa + qs + 1` and `qa` counting every adversary `H_f` request. The fork term is `a(a/(qb+1) − μ_i/M)₊` with `qa ≤ qb + 1`. The three-way classification is the one used in the proof, and case 1 needs no collision premise. Every claim this section made about VFLAT in the real suite held. None was revised.

**Numbers.** [concrete-bounds.md](concrete-bounds.md) §3 has a VFLAT row at every budget, now **[Lean]** for the bound. With P-521 surviving and `qH = 2⁶⁴`, VFLAT's bound is the forking term, about `2^-163.5`. That equals single P-521 Schnorr with a 256-bit challenge, against about `2^-127` for nested v0.1. In the secp256k1 direction all rows agree after rounding. These are symbolic bounds at hypothetical inputs, not security levels.

**Why nest? What the evidence shows.**
- **The author's answer (post 6).** Replying to post 5, the source author wrote ([post 6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6), Tadge Dryja, `adiabat`, 2026-12-11): "No, no real reason. I think it just looks cleaner / nicer. It seems completely equivalent to put all the R points in directly". The post adds that "maybe the code would be easier to reason with as two separate hashes", with "a nice line between 'stuff I care about' and 'one other random thing that doesn't matter'" for each signature algorithm. So the stated reasons are readability and modularity. No security reason is claimed. **[expert claim]** (the author's own account).
- **What the proofs show against "completely equivalent".** No practical attack on either form was found. In EUF-L_j the best strategy against either is the generic `t/2^256` (R1). But the **proved bounds differ**. §10 later found an impractical attack, R8 at about `2^256/q_S`, that separates the nested forms from VFLAT in SUF, and VSRC from VFLAT in K/B.
  - Nested SPEC v0.1 carries the inner-digest birthday terms. With P-521 surviving at `2⁶⁴` queries its bound is about `2^-127`. VSRC's is about `2^-129`, with `qH` queries in total rather than per oracle (concrete-bounds §2).
  - VFLAT has none of these terms, and its bound matches single P-521 Schnorr with a 256-bit challenge, about `2^-163.5` ([concrete bounds](concrete-bounds.md)).
  - All three bounds are kernel-checked. The difference is between upper bounds. Part of it reflects a real attack at about `2^256/q_S` in SUF and in VSRC's K/B (R8, §10). For v0.1 EUF it remains **[open]** (O-2).
  - In the secp256k1 direction the two forms agree after rounding.
- **The modularity point is real, and has a cost.** The nested form does give each curve its own 32-byte digest, so code for one curve can treat the other curve's digest as an opaque input. The flat form costs fewer SHA-256 compressions (below) and has a shorter proof.
- **Post 1's analogy.** Post 1: "for the purposes of verifying a single signature, you can just think of that extra hash in `e` as an opaque tag." Each component then looks like a single-curve `(s, e)` Schnorr signature with an extra input. The analysis above shows the flat form satisfies the same intuition more directly: the shared challenge already binds both transcripts.
- **Hashing cost favours the flat form.** Nested v0.1 hashes the message block twice, once per inner hash, and adds a fixed 228-byte combiner. VFLAT hashes it once. `variants.challenge_blocks` (tested) counts SHA-256 compressions with the tag digests `SHA-256(tag)` cached but the 64-byte tag prefix blocks included. Under that convention a 32-byte message costs 11 against 5, and a 1 MB message costs 31,261 against 15,630. Recomputing the tag digests on every call adds 3 against 1.
- **Structural differences with no stated use.**
  - The nested form reduces each curve's transcript to a 32-byte digest before combining. Software that already computes a per-curve challenge could reuse that step.
  - Its combiner input has a fixed length (164 bytes in v0.1, 64 in VSRC).
  - Signing needs both commitments before `e` in either form, so neither saves a round.

  Post 6's "line between 'stuff I care about' and 'one other random thing that doesn't matter'" corresponds to the first item. The other two are not mentioned in the thread.
- **Proof cost.** The nested form needs the fixing lemma, the inner-collision and late-preimage events, and the companion term. The flat form needs none of them.

**Quantum remark.** Post 5 also asks about a weak quantum computer that breaks only the smaller curve. That is the O-7 case of a capability outside the ordinary DL experiment ([security-proof §9.1](security-proof.md#91-which-theorem-needs-which-assumption)). Classical access to such a device fits the relativized experiment. General quantum adversaries are out of scope.

## 10. O-2 tightness: do the nested birthday terms reflect an attack?

[Post 6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6) expects the nested and flat forms to be equivalent. In this repository's results they have different proved bounds. With P-521 surviving, nested SPEC v0.1 and VSRC are limited by terms of order `q²/2^256` from the 256-bit inner digests. VFLAT has no such term (§9; [concrete-bounds](concrete-bounds.md)). This section asks which of two things is true. Either (a) some attack exploits 256-bit inner-digest or combiner collisions, or (b) a tighter proof for the nested form avoids the `q²/2^256` scale.

**Answer in short.**
- (a) Partly. There are real attacks at the bilinear scale `t·q_S/2^256`, for `t` hash trials and `q_S` signing queries. They exist in three settings:
  - SUF in games L, K and B, for both SPEC v0.1 and VSRC;
  - EUF in games K and B, for VSRC only.

  With `q_S ≈ t` this reaches the `q²/2^256` scale, so the corresponding terms are tight up to constants in those games. **[argued]** for the cost, **[demo]** at truncated digest width (R8). No attack at the `q²/M` scale was found when `q_S` is small, and none at all beyond the generic one in v0.1 EUF L/K/B.
- (b) Not achieved. One route was tried, forking at the adversary's inner query instead of its combiner query. It removes the adversary-only collision terms from `δ`. But the residue-tie cost that replaces them puts a `q²/M` penalty back into the fork when the combiner and signing budgets are comparable to the inner budget. So in that balanced regime the advantage it lets one infer is no better (below). **[argued]** The unbalanced regime is not worked out.
- O-2 therefore stays **[open]** as a proof question for v0.1 EUF and for small `q_S`. It is now partly answered by attacks for SUF, and for VSRC under a changed companion key. Neither attack is anywhere near practical at real width: about `2^256/q_S` hash evaluations.

### 10.1 The attacks (R8)

**R8. Companion-digest hit (VDIG(b), VSRCDIG(b) at truncated digest width; V0 and VSRC at full width).**
- **Games.** SUF-L_j, SUF-K_j and SUF-B_j for both nested forms. EUF-K_j and EUF-B_j for VSRC. The adversary needs the companion secret `x_j`, which L_j and K_j give and B_j can obtain. It also needs `q_S` signing replies on **one** message `m`.
- **Method.**
  - The signer returns `σ_k = (s_{i,k}, s_{j,k}, e_k)` for `k = 1..q_S`. Each one has a fresh companion nonce, and so a fresh companion digest `h_{j,k}`. The adversary recomputes each `h_{j,k}` from public data, since `R_{j,k} = s_{j,k}G − c_{j,k}P_j`.
  - It tries commitments `R' = rG_j` for consecutive `r`, at one point addition per trial. Each trial costs one inner hash `H_j(ser R' ‖ ser P' ‖ M)`.
  - Commitments equal to a signer's own `R_{j,k}` are skipped: they would replay `σ_k`. A forgery is kept only if it differs from every signing reply.
  - When the result equals any `h_{j,k}`, the combiner input of `σ_k` is unchanged, so `e_k` is unchanged too. The adversary outputs `(s_{i,k}, r + c_{j,k}x', e_k)`. Component `i` is copied and component `j` is honest under `x'`.
  - With `x' = x_j` and `P' = P_j`, this is a new signature on a signed message: an SUF win. With a fresh `x'` and `P' = x'G_j ≠ P_j`, it is a valid signature under a changed companion key, which K_j counts as a win even on a signed message (security-proof §2).
- **Where it fails.**
  - The keyed v0.1 combiner `H_c(ser P_1 ‖ ser P_2 ‖ h_1 ‖ h_2)` binds `P_j`, so the changed-key version is rejected there even after a digest hit (`test_digest_hit_changed_key`). VSRC's keyless combiner `h(e_1 ‖ e_2)` accepts it.
  - In VFLAT the challenge input contains `R_j` itself, so no digest is shared to hit.
  - Without `x_j` (plain EUF-CMA or SUF-CMA) component `j` cannot be completed.
- **Cost.** Assume the `q_S` targets are distinct, and count only previously unqueried inputs other than the signer's own commitments. Each such trial hits a target with probability `q_S/2^b`. So `t` trials succeed with probability about `t·q_S/2^b` while that is small. Constant success needs about `2^b/q_S` trials, provided that is well below the companion commitment space. At real width with `q_S = 1` and secp256k1 as companion, the domain is itself about `2^256`, and with probability about `e^{−1}` it holds no second preimage at all. So `≈ 2^256/q_S` is a constant-success work estimate for `q_S ≫ 1`, a factor `q_S` better than the generic `t/2^256` challenge guess (R1). **[argued]**
- **Measured** with `attacks.digest_hit_forgery`, real curves, `b = 16`, 32 seeds:

| Game | Variant | `q_S` | Mean trials | `2^16/q_S` | Hits | Accepted |
|---|---|---|---|---|---|---|
| SUF | VDIG(16) | 1 | 48,728 | 65,536 | 32 | 32 |
| SUF | VDIG(16) | 4 | 13,802 | 16,384 | 32 | 32 |
| SUF | VDIG(16) | 16 | 3,890 | 4,096 | 32 | 32 |
| SUF | VSRCDIG(16) | 1 | 64,282 | 65,536 | 32 | 32 |
| SUF | VSRCDIG(16) | 4 | 14,342 | 16,384 | 32 | 32 |
| SUF | VSRCDIG(16) | 16 | 3,893 | 4,096 | 32 | 32 |
| changed key (K) | VSRCDIG(16) | 1 | 62,299 | 65,536 | 32 | 32 |
| changed key (K) | VSRCDIG(16) | 4 | 20,670 | 16,384 | 32 | 32 |
| changed key (K) | VSRCDIG(16) | 16 | 4,636 | 4,096 | 32 | 32 |
| changed key (K) | VDIG(16) | 16 | 4,230 | 4,096 | 32 | **0** |

  The mean cost falls about linearly in `q_S`, as predicted. The trial counts are geometric, so a 32-seed mean has a relative standard error of about 18%. The last row is the negative control: digest hits occur at the same rate, and the keyed v0.1 combiner rejects every one of them. Command: `python3 -I reference/attacks.py --digest --seeds 32` (about 4 minutes, 2026-12-11, Python 3.14.8).

- **What it shows.** The SUF companion term `q_j(q_j−1)/(2M)` of v0.1 (security-proof §3), and VSRC's shared birthday term in SUF and in K/B, are tight up to constants once `q_S` is comparable to the hash budget. These terms are not proof artifacts. The attack does not reach v0.1 EUF on a fresh message. That would need two simultaneous digest matches, or a combiner match on a fresh input, and no linear-cost strategy for it was found. **[open]**
- **Relevance.** None at real width. It does mean that the post's nested form and the flat form are not equivalent in SUF and companion-key games. The flat form is immune; the nested forms lose a factor `q_S`. Whether that matters depends on whether SUF matters for the use case (security-model §5).

### 10.2 The tighter-proof attempt

The existing nested proofs pick the fork at the adversary's combiner query `X*`. They pay `q_i²/2M` (inner collisions) and `q_i q_c/M` (late inner preimages) so that the surviving commitment is fixed across the two branches. That is the fixing lemma, security-proof §4. For SUF they also pay `q_j²/2M` for the companion.

**Sketch: fork at the inner query.** Let `Y* = ser R* ‖ ser P_i ‖ M*` be the forgery's surviving inner input. Classify it by its first definition.
1. **An adversary inner query.** Fork at `Y*`, with index space the adversary's `H_i` and `H_c` queries. `Y*` contains `R*`, so both branches share it, as in VFLAT. No fixing, `Coll_i` or late term is needed. Adversary-only collisions are irrelevant here. This removes the zero-signing-query counterexample to the existing selector recorded in the [security/O2 audit](../security/O2/PLAN.md).
2. **A signer evaluation, of any role and any message.** Fork at `X*` as before. Extraction needs only that both branches use the same `Y*`. That fails only if another cell's output equals the signer-fresh digest. The bilinear charges are:
   - `q_S·q/M` for adversary-versus-signer and `q_S²/2M` for signer-versus-signer;
   - `q_S·q/(n_j−1)` for a Sign companion address that was already defined. Only after this charge is the companion digest a fresh uniform value. The cache-hit case is from the security/O2 audit.

   The same-role, same-message conclusion is used only when `X*` is the signer's programmed cell. Under VSRC's single oracle, a cell can serve different roles on different messages, so provenance must record "defined by Sign", not the role.
3. **First defined at the final Verify.** About `(q_c + q_S + 1)/M + 1/M`.

**Why it does not help.** In case 1 the fresh fork answer is an inner digest `h'`, not a challenge. The adversary's second branch may then evaluate several new combiner cells and choose among their answers. The probability that the extracted residues tie, `c(X**) ≡ c(X*) mod n_i`, must therefore be counted over every first definition in the branch-2 suffix: about `(q_c + q_S + 1)μ_i/M`. It cannot be charged as one draw.
- **Charged after the fork,** this gives `a²/q − O(q/M)`, which is positive only when `a ≳ q/√M`. For example, with `q_S = 0`, `q = 2^64` and `a = 2^−96`, the existing bound is positive (`δ ≈ 2^−129`), but `q/M = 2^−192` already exceeds `a²/q = 2^−256`. That comparison is from the security/O2 audit.
- **Charged inside the fork, per selected slot,** this gives `a(a/q − (q_c + q_S + 1)μ_i/M)`, with `q` the fork index space. That is positive only when `a > q(q_c + q_S + 1)μ_i/M`. With balanced budgets (`q_c + q_S = Θ(q)`) this is `Θ(q²/M)`, the same birthday scale as the `δ` terms it replaced. With unbalanced budgets, for example `q_S = 0`, many inner queries and few combiner queries, the threshold is only `Θ(q/M)`. There the route could beat the existing `q_i²/2M` charge, at the cost of a larger fork denominator. That comparison is not worked out here.

So, for balanced budgets, the route moves the `q²/M` scale from `δ` into the fork penalty, and the advantage one can infer is no better. **[argued]** A tighter result would need a joint estimate of residue ties and successful selection on both branches, or a different extractor. Neither is attempted here. **[open]**

### 10.3 Status by game

| Game | v0.1 | VSRC | VFLAT |
|---|---|---|---|
| EUF-L_j | Birthday terms in the proved bound. No attack found. **[open]** | Same. **[open]** | No birthday term **[Lean]** |
| EUF-K_j, EUF-B_j | Same as EUF-L_j. The keyed combiner stops R8. **[open]** | R8 at `≈ 2^256/q_S` **[argued]**, **[demo]** | No birthday term **[Lean]** |
| SUF-L_j, SUF-K_j, SUF-B_j | R8 at `≈ 2^256/q_S`. The companion term is tight up to constants for `q_S ≈ q` **[argued]**, **[demo]** | R8 at `≈ 2^256/q_S` **[argued]**, **[demo]** | No birthday term **[Lean]** |

With `q_S` small, no game has an attack at the `q²/2^256` scale. That gap between proof and attack is the remaining content of O-2.
