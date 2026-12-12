# Security model: shared-challenge dual-curve Schnorr (draft)

> **Historical framing document (milestone 5, 2026-12-10).** It set up the games before any proof existed, so its statements that unforgeability is unproved are out of date. The kernel-checked reductions are in [RESULTS](../RESULTS.md#milestone-7-progress) and the written proofs in [security-proof.md](security-proof.md).

Draft of 2026-12-10, updated for [SPEC](../SPEC.md) v0.1 (verification steps 1–6). This document covers charter milestone 5 ([charter](charter.md)), in particular SPEC open questions O-1 and O-2.

**Nothing here establishes that the construction is secure.** It does three things:

1. It fixes games, oracles, a key model and a corruption model, so any later security claim has a precise target.
2. It sketches why the post's intuition ([source](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1): the extra hash input is "an opaque tag") is plausible in the random-oracle model, and where that sketch would have to be made rigorous.
3. It assesses challenge width and the adversary's adaptive control of the broken component's contribution.

## Labels

Every claim carries one label.

- **[proved]** A Lean statement proves it. The statement is cited by name and file. This lane has not built the Lean project. A [proved] label means the statement exists at the cited path and the Lean lane reports it as building with an axiom inventory, and it holds only once RESULTS.md records that build.
- **[argued]** A written argument in this document or the cited literature supports it. It has no machine check. Literature cited here is not captured in this repository and was cited from memory. Check it before relying on it.
- **[open]** Neither proved nor argued to a standard this document accepts.
- **[expert claim]** A published statement by a named expert, quoted verbatim with a link to the post (see [sources](sources.md)). It records an opinion and carries no argument or proof here. It never upgrades another label, and nothing in this document depends on it.

The reference implementation's runtime tests are evidence about one implementation on particular inputs. They are cited as illustrations and never upgrade a label.

## 1. Scope

| In scope | Out of scope |
|---|---|
| Unforgeability notions for one signer key pair `(P_1, P_2)`, and the multi-user variant in §5 | Quantum adversaries: Shor's algorithm breaks both curves, so the hybrid gives nothing. **[argued]** |
| A classical adversary that can compute discrete logarithms in one of the two groups (§6) | Failure of SHA-256. Both components depend on it, so it is a single point of failure for the hybrid. **[argued]** |
| Hashes modeled as random oracles (§3) | Nonce generation, side channels, faults and constant-time behavior (SPEC §6) |
| Challenge width and residue handling (§8, §9) | Batch verification (SPEC O-6), aggregation, multisignatures, adaptor or blind variants |

## 2. Syntax and names

These names are proposed for shared use by the Lean statements and this document (see [LANES.md](../LANES.md)).

- Groups `𝔾_1`, `𝔾_2` of prime order `n_1`, `n_2`, generators `G_1`, `G_2`. Scalars are `ℤ/n_iℤ`.
- `KeyGen → ((x_1, x_2), (P_1, P_2))`, with `P_i = x_i G_i`.
- `Sign((x_1, x_2), ctx, m; k_1, k_2) → σ = (s_1, s_2, e)`, as in SPEC §6.
- `Verify((P_1, P_2), ctx, m, σ) → Accept | Reject(reason)`, as in SPEC §7.
- **Inner hashes** `H_1`, `H_2` and **combiner** `H_c` are the three tagged hashes of SPEC §4.3.
- **Transcript** `T(R_1, R_2, P_1, P_2, ctx, m) = e`.
- **Residues** `c_i = int_be(e) mod n_i`.
- **Response relation `Rel_i(R, c, s)`**: `s G_i = R + c P_i` in `𝔾_i`.
- **Combiner query** of a signature is the `H_c` input `(ser P_1, ser P_2, h_1, h_2)`.

## 3. Hash model

**Model H-ROM.** `H_1`, `H_2` and `H_c` are three independent random oracles with 256-bit output. The adversary may query them, and a reduction may program them.

- Domain separation. The six tags of both suites are distinct strings. Each tag enters as a 64-byte prefix `SHA-256(tag) ‖ SHA-256(tag)`, so distinct tags give distinct prefixes unless SHA-256 collides on the tag strings. Modeling the three functions as *independent* oracles is a modeling assumption, as for BIP340's tagged hashes, not a consequence. **[argued]**
- Unique parsing. The inner input `ser(R) ‖ ser(P) ‖ u32(|ctx|) ‖ ctx ‖ u64(|m|) ‖ m` parses uniquely, because `ser` has fixed width and both variable fields carry length prefixes. The combiner input has a fixed width: 164 bytes in the real suite, or 228 with the 64-byte tag prefix (SPEC §4.2). Distinct `(R, P, ctx, m)` therefore give distinct oracle inputs. **[argued]** The reference vector `*-ctx-msg-boundary` illustrates this.
- Length extension does not help. SHA-256 is Merkle–Damgård. An extension of an inner input would have to keep a correct `u64(|m|)` field, and an extension of a combiner input would change its fixed length, so neither is a well-formed transcript input. Plain Merkle–Damgård is not indifferentiable from a random oracle, though. Treating SHA-256 as a random oracle here carries the same caveat as BIP340. **[argued]**
- No proof may assume a concrete hash is injective or collision-free unless that is a named hypothesis (charter). The Lean `Hash` interface (`Model/Hash.lean`) carries no such premise.

Weaker standard-model hash properties, such as random-prefix (second-)preimage resistance in the style of Neven–Smart–Warinschi, are an alternative to H-ROM. Whether they suffice for this shared-challenge construction is **[open]**.

## 4. Signing oracle and nonce model

**Oracle Sign-O.** On a query `(ctx, m)`, the challenger samples fresh `k_1 ← [1, n_1)` and `k_2 ← [1, n_2)` uniformly and independently, signs under the honest keys, and returns `σ`. It does not return `R_i`, but anyone can recompute it from `σ`. Queries are adaptive. Each query uses fresh nonces even when `(ctx, m)` repeats.

**Requirement N-X (cross-component independence).** SPEC v0.1 §6 adopts this requirement. Nonce generation itself remains out of scope. If `k_i` can be computed from component `j`'s secrets (`x_j` or `k_j`) and public data, then breaking group `j` reveals `k_i`. The relation `x_i = (s_i − k_i) / c_i` then breaks component `i` too, and the hybrid property is lost. **[argued]** This is elementary algebra, not a reduction.

Concretely, a deterministic nonce `k_2 = F(x_1, m)` is unsafe. A derivation that takes `x_i` or independent fresh entropy as secret input for `k_i` does not have this failure. Likewise `x_1` and `x_2` must not be derivable from each other. Hiding a common seed is not enough. A KDF that outputs `(u, u)` hides its seed, yet it exposes either key once the other is known. A shared-seed derivation needs a component-compromise property: given all of component `j`'s outputs (`x_j` and every `k_j`), component `i`'s outputs must remain pseudorandom. **[argued]** N-X is a necessary condition. It is not sufficient for secure nonce generation, which remains out of scope. **[argued]**

SPEC v0.1 §6 states N-X as a requirement on nonce and key derivation.

## 5. Keys and key registration

- **K-1 (single user).** The challenger runs `KeyGen` honestly with independent `x_1` and `x_2`, and the adversary receives `(P_1, P_2)`.
- **K-2 (adversarial companion keys).** The adversary may present any valid `P_j*` alongside the honest surviving key `P_i`, both in forgery attempts and, in multi-user settings, as its own registered keys. No proof of possession is assumed. This models deployments that bind an identity to one component, for example a secp256k1 key that already exists and is paired with a new P-521 key. In such a deployment, a valid signature under `(P_1, P_2*)` must not be obtainable without `x_1`.
- **Multi-user.** Each inner hash `h_i` binds its own key `P_i`, and the combiner binds both keys (SPEC §4.3, O-5), so a signature is bound to the full key pair. **[argued]** As with key-prefixed Schnorr, this is the usual route to multi-user security, but no multi-user bound is worked out here. **[open]**

Binding the keys in the combiner as well as in the inner hashes (O-5) is not needed for the argument in §7, because `h_i` already binds `P_i` unless `H_i` collides. It does make the key-substitution property in §7.4 hold without any appeal to inner-hash collisions. **[argued]**

## 6. Corruption models

- **C-0 (both components sound).** Discrete logarithms are hard in both groups.
- **C-j (component `j` broken, component `i` surviving).** At the start the adversary receives `x_j`, plus an oracle that returns discrete logarithms in `𝔾_j` (DL-O_j).
- **Assumption DL_i^{DL-O_j}.** Computing discrete logarithms in `𝔾_i` is hard *for algorithms that also have access to DL-O_j*. Whether this holds is an assumption about the two concrete groups. It does not follow from their being "unrelated". **[open]**
  - Analysis in [security-proof.md](security-proof.md) §9. Only Theorem C_i needs this assumption; A_i and B_i need plain DL_i. For a *classical* break of `𝔾_j`, the assumption follows from ordinary DL_i hardness at the combined cost. **[argued]** In the generic-group model with independent encodings, DL-O_j gives no advantage in `𝔾_i`. **[argued]** That model excludes representation-specific attacks. Two failure modes stay **[open]**: an O-7 separation, where oracle-assisted DL in `𝔾_i` is easy while standalone DL stays hard, and, separately, a correlated break in which `𝔾_i` itself falls.
- Any reduction for C-j gets DL-O_j as well, and answers the adversary's DL-O_j queries by forwarding them. Equivalently, the model can posit an efficient discrete-log algorithm for `𝔾_j` that both parties may run. Generating `x_j` itself would not let the reduction answer queries on arbitrary points.

C-j is a strong form of "one curve is broken": the adversary has full control of component `j`. It can choose `R_j` and `s_j` freely, and it learns every `k_j` from Sign-O outputs.

## 7. Target notions and the surviving-component argument

### 7.1 Games

All games are in H-ROM with Sign-O. `Q` is the set of `(ctx, m)` queried to Sign-O, and `S` is the set of `(ctx, m, σ)` it returned.

- **EUF-CMA (C-0, K-1).** The adversary wins if it outputs `(ctx*, m*, σ*)` with `Verify((P_1, P_2), ctx*, m*, σ*) = Accept` and `(ctx*, m*) ∉ Q`.
- **SUF-CMA (C-0, K-1).** The same, except the winning condition is `(ctx*, m*, σ*) ∉ S`.
- **EUF-CMA-B_j (C-j, K-2).** The adversary also receives `x_j` and DL-O_j. It outputs `(P_j*, ctx*, m*, σ*)` and wins if `Verify` accepts under the pair formed from the honest `P_i` and `P_j*`, and either `P_j* ≠ P_j` or `(ctx*, m*) ∉ Q`.
- **SUF-CMA-B_j.** The same, except it wins if `P_j* ≠ P_j` or `(ctx*, m*, σ*) ∉ S`.

The **hybrid claim** in the source post is that a C-j adversary has negligible advantage for `j = 1` and for `j = 2`. In this model that claim is EUF-CMA-B_1 together with EUF-CMA-B_2, and SUF in the strong version. **Status: [open].** It is not proved anywhere in this project. It would also rest on assumption DL_i^{DL-O_j} (§6), which is itself open. The sketch in §7.2 is **[argued]** at the level of a proof outline, with the gaps listed in §7.5.

### 7.2 Sketch: B_j-unforgeability reduces to DL in 𝔾_i

This sketch follows the standard Pointcheval–Stern and Bellare–Neven forking argument, applied at the combiner. Fix the surviving index `i`. A reduction `B` receives a DL instance `P_i` in `𝔾_i` and has access to DL-O_j (§6). It runs `KeyGen` for component `j` itself, forwards `A`'s DL-O_j queries, and simulates the rest for `A`. Extraction therefore breaks DL_i^{DL-O_j}, not plain DL in `𝔾_i`.

1. **Random oracles.** `B` answers `H_1`, `H_2` and `H_c` lazily from tables.
2. **Sign-O simulation without `x_i`.** For a query `(ctx, m)`:
   - Sample `e` uniformly from `{0,1}^256` and `s_i` uniformly from `ℤ/n_iℤ`, and set `R_i = s_i G_i − c_i P_i`.
   - Sign component `j` honestly with fresh `k_j`.
   - Program `H_i(ser R_i ‖ ser P_i ‖ M) := h_i` with `h_i` fresh and uniform, then program `H_c(P_1, P_2, h_1, h_2) := e`.
   - Programming fails only if a point was already queried. That happens with probability at most `q/n_i` for the `H_i` point, since `R_i` is uniform, and at most `q/2^256` for the `H_c` point, since `h_i` is fresh.
   - The output distribution matches the real oracle up to the event `R_i = O`, which has probability `1/n_i`, because a real `k_i` is never 0.

   **[argued]**
3. **Forgery points to an unprogrammed combiner query.** Let `σ*` verify, with combiner query `X*` that `A` queried to `H_c` or that `B` evaluates while verifying. Suppose `X*` equals a point that `B` programmed for some Sign-O answer `σ`. Then `P_j* = P_j`. Assuming no `H_1` or `H_2` collision, the reconstructed commitments and `(ctx, m)` also equal those of `σ`. A queried message means that is not an EUF-B_j win.

   For SUF, more follows. `e* = e`, so `c_i* = c_i` and `c_j* = c_j`. Since `R_i* = R_i`, the relation `Rel_i` fixes `s_i* = s_i` in `ℤ/n_iℤ`, and likewise `s_j* = s_j`. The canonical range checks of SPEC §7 step 2 (unchanged in v0.1) then force the bytes to be equal, so `σ* = σ`. That is not a SUF-B_j win either.

   So a winning forgery's `X*` is an unprogrammed `H_c` point. **[argued]**
4. **Inner digests determine `R_i`.** Bad event `L`: the *first* evaluation of some previously unseen `H_i` input happens after a combiner query `X`, and its output equals the `h_i` component of `X`. Repeating an inner query whose digest was already placed in `X` is not a first evaluation, so it does not trigger `L`. The adversary can make many later first evaluations and pick its final `(R_i*, M*)` from among them, so `L` is bounded across all of them: `Pr[L] ≤ q_i·q_c/2^256`. It is not bounded per forgery. Here `q_i` and `q_c` count every evaluation of `H_i` and `H_c`: the adversary's queries, the Sign-O simulation and the final verification. Outside `L`, and without `H_i` collisions (`≤ q_i²/2^257`), the `h_i*` in `X*` was produced by an earlier `H_i` query, and it determines `R_i*`. The reduction must also abort on these events before forking, and it must account for Sign-O programming failures in the same run. **[argued]** The exact accounting is **[open]** (§7.5).
5. **Fork at `X*`.** A successful forgery whose `X*` the adversary never queried is first evaluated during final verification, so there is no adversary query to rewind. Its challenge then matches `e*` with probability at most `2^−256`. Exclude such forgeries and apply the forking lemma only to the remaining success probability. Otherwise, rewind `A` to its `H_c` query on `X*` and answer it with a fresh `e'`. By the general forking lemma, both runs produce forgeries with the same index with probability at least `ε(ε/q_c − 2^−256)`, where `ε` is the per-run success probability. **[argued; Bellare–Neven 2006]**

   Before the fork point the two runs are identical, so `X*`, and hence `R_i*` and `P_i` (step 4), are common to both. The adversary's control over `P_j*` and `h_j*` has been spent by then: those values sit inside `X*`. **[argued]** This is the precise sense in which the broken component's contribution acts as an "opaque tag", as the source post suggested.
6. **Extract.** The two forgeries satisfy `Rel_i(R_i*, c_i, s_i)` and `Rel_i(R_i*, c_i', s_i')`. If `c_i ≠ c_i'`, then `x_i = (s_i − s_i') / (c_i − c_i')`.
   - Algebraic extraction from two such relations with a nonzero residue difference: **[proved]** (RESULTS.md). See `DCS.extract_response` and `DCS.extract_secret` in `Statements/Extraction.lean`. Their premise `ResponseRelation C p r c s` is `Rel_i` with an externally supplied challenge, and their premise `c − d ≠ 0` is the residue condition. `DCS.toy_extraction_witness` in `Statements/Witnesses.lean` shows that these premises can be satisfied.
   - The probability that `c_i = c_i'` for independent uniform 256-bit `e ≠ e'`: for `i = 2` in the real suite `c_2 = c`, so this is 0. That `c_2 = c` is **[proved]** (RESULTS.md) as `DCS.real_second_reduction_identity`. That distinct `e` can share `c_1` is **[proved]** (RESULTS.md) as `DCS.real_challenge_residue_collision`, with the pair `(0, n_1)`. For `i = 1`, let `M = 2^256` and `Δ = M − n_1 ≈ 2^128.3`. Each of the `Δ` residues below `Δ` has two preimages and every other residue has one. For uniformly random *distinct* `e, e'`, `Pr[c_1 = c_1'] = 2Δ/(M(M−1)) ≈ 2^−383`. **[argued]** The forked challenge is not an independent uniform pair conditioned on success, though. The bound a fork can use is the worst case: given any `e`, at most one other `e'` shares its residue, so a fresh uniform `e'` collides with probability at most `1/M = 2^−256` per fork. **[argued]**

**Proposed bound, [open].** An adversary that wins EUF-CMA-B_j with probability `ε` after `q_s` signing queries and `q_h` hash queries would give DL in `𝔾_i` with probability of roughly this shape:

```
ε' · (ε' / q_h − 2^−256) − 2^−256,    ε' = ε − δ,    δ ≈ q_s·q_h/2^256 + q_s/n_i + q_h²/2^256 + 2^−256
```

Here `δ` collects the Sign-O programming failures, the late-query event `L`, the inner-digest collisions and unqueried `X*` (`2^−256`), all removed before forking. The DL solver it yields is relative to DL-O_j (§6). This is a proposed shape, not a derived bound. The `q_h²/2^256` term comes from the proof, not from any known attack (§8).

### 7.3 Where this does not reach

- **Fixed-hash verifier lemma.** In a fixed deterministic hash, two accepted signatures with the same keys, message, context and reconstructed commitments have the same `e`. A theorem that assumes two verifier acceptances with equal commitments and *different* challenges therefore has an unsatisfiable premise. The charter requires extraction to use externally supplied challenges and a separate forking argument. **[argued]** The positive statement, that fixed commitments imply equal challenges, is `DCS.fixed_hash_challenge_unique` (`Statements/Extraction.lean`). It is **[proved]** (RESULTS.md).
- The forking reduction is non-tight, losing a factor of about `q_h`. For Schnorr this loss is believed unavoidable for algebraic reductions (Seurin 2012). Tight bounds are known in the algebraic group model plus ROM (Fuchsbauer–Plouviez–Seurin 2020). Whether those transfer to the shared-challenge construction under C-j is **[open]**.

### 7.4 Related properties

- **SUF and malleability.** Without SPEC §7 step 2, `s_2 + n_2`, which fits in the 66-byte field because `2^528 > 2 n_2`, would be a second valid encoding of every signature. `s_1 + n_1` would be one whenever `s_1 < 2^256 − n_1`. The range checks are therefore necessary for SUF. **[argued]** Vectors `real-s2-plus-n2` and `*-s1-eq-n1` illustrate this.
- **Key substitution.** Given an honest `σ` on `(ctx, m)`, producing a different key pair under which `σ` verifies requires `H_c(ser P_1*, ser P_2*, h_1*, h_2*) = e` for a new input. In H-ROM that costs about `2^256` queries, even under C-j. **[argued]**
- **Concatenation baseline.** Take independent `(s, e)` or `(s, R)` signatures per curve, and include the *complete key pair* `(P_1, P_2)` in each component's signed input. Then EUF-B_j follows from single-curve Schnorr EUF-CMA for component `i`: a win with `P_j* ≠ P_j` needs a component-`i` signature on an input that was never signed. If each component signs only `(P_i, ctx, m)`, the baseline does **not** meet EUF-CMA-B_j as defined in §7.1. The adversary can reuse the honest component-`i` signature with any companion key of its own. That baseline only meets the weaker notion in which a forgery needs a fresh `(ctx, m)` whatever the companion key. **[argued]** The shared challenge binds both keys through the combiner, but it removes the per-component hash separation, so it needs the argument above. **[argued]**

### 7.5 Gaps before §7.2 could be called a proof

Milestone 7 update: [security-proof.md](security-proof.md) §3–§4 gives written arguments for gaps 1 and 2: a residue-aware forking lemma, first-evaluation bad events and the fixing lemma. The *leaked-key analogues* of gaps 1–2 (games L_j, honest companion key) are closed in both directions by kernel-checked reductions: `SecondReduction.theorem_A₂` for P-521 surviving (RESULTS.md, PR #10; [security/STAGE72.md](../security/STAGE72.md)) and `FirstReduction.theorem_A₁` for secp256k1 surviving (RESULTS.md, PR #14; [security/STAGE72-A1.md](../security/STAGE72-A1.md)), both **[proved]** (security-proof §4.0). Gaps 1–2 as stated, with an adversarial `P_j*`, are closed for game K_j by `Companion.Second.theorem_B₂` and `Companion.First.theorem_B₁` (RESULTS.md, PR #16), both **[proved]**. For game B_j they are closed by `Broken.Second.theorem_C₂` and `Broken.First.theorem_C₁` (RESULTS.md, PR #17), **[proved]** relative to `DL_i^{DL-O_j}`. That assumption, SPEC O-7, stays **[open]**. Items 1–2 below record the original gaps.

1. The forking-lemma instantiation with three programmable oracles and adversarially chosen `P_j*` needed a precise written proof or a mechanized one. Now **[proved]**: for K_j outright, and for B_j relative to O-7 (above).
2. Step 3 assumes no inner-hash collisions between the forgery and the Sign-O transcripts. Those probabilities are bounded above, and the case analysis needed an independent check. Now **[proved]** in the same theorems.
3. Multi-user and multi-key K-2 bounds. **[open]**
4. A tight or algebraic-group-model treatment. **[open]**
5. The leaked-key (A_i), adversarial-companion (B_i) and broken-curve (C_i, relative to O-7) reductions and Lemma F are mechanized. SUF versions are Stage 7.5. The charter makes a full robust-unforgeability reduction optional further research.

## 8. O-1: is a 32-byte shared challenge adequate when one curve is broken?

The question is whether the surviving component is weakened when the adversary can adaptively choose the broken component's contribution `(P_j*, h_j)` to the combiner, after seeing `h_i`.

**What adaptive control gives, narrowly.** Under H-ROM, every `H_c` output on a fresh input is uniform and independent of how the adversary chose that input. Choosing `(P_j*, h_j)` adaptively therefore yields one fresh uniform challenge per `H_c` query. It is not a way to steer `e`. **[argued]**

This is *not* equivalent to message grinding in plain Schnorr. Here the adversary obtains new challenges while the surviving inner transcript `(R_i, P_i, ctx, m)` stays fixed, including for a `(ctx, m)` it has queried to Sign-O. Plain message grinding changes that transcript and its freshness with respect to signing queries. In the forking sketch the adaptive choice is fixed inside `X*` before the answer (step 5), and step 3 handles programmed combiner points. Whether that suffices for the B_j games is exactly the open reduction. **[open]**

**Generic attack costs, per surviving component, with `q` combiner queries.**

| Attack | Surviving secp256k1 (`i = 1`) | Surviving P-521 (`i = 2`) | Label |
|---|---|---|---|
| Challenge guessing: choose `s_i, c` and set `R_i = s_i G_i − c P_i`, then grind `H_c` until `c_i` matches | success `≈ q/n_1 ≈ q·2^−256` | success `q·2^−256`, since `c_2 = c` | [argued] |
| Forcing a weak residue such as `c_i = 0`, which makes `Rel_i` independent of `x_i` | `e ∈ {0, n_1}`: `q·2^−255` | `e = 0`: `q·2^−256` | [argued] |
| Any attack that needs `c_i` in a set of density `ρ` for a fixed commitment | `≈ 1/ρ` combiner queries, since each fresh output is uniform | same | [argued] for this cost; [open] whether such sets help an attacker |
| Discrete log in `𝔾_i` | outside this model: no concrete-cost claim is made here (AGENTS.md) | same | — |
| Inner-digest collisions (`h_i`, 256-bit) | no EUF attack known. Appears as a reduction term (§7.2 step 4). In SUF, hitting a signer's companion digest costs about `2^256/q_S` (R8, [attacks-and-variants §10](attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)) | same | [argued] for both; [open] for a proof that no EUF attack exists |

For each surviving component, the challenge-guessing strategy succeeds with probability about `q/2^256` after `q` fresh combiner queries. Every bound on V0 therefore contains a term of that order, whichever curve survives. **[argued]** That is a statement about one strategy, kept symbolic. How it compares with the cost of discrete logarithms in either group is not claimed here (AGENTS.md: no bit-security claims from abstract proofs). The truncated-challenge measurements in [attacks-and-variants.md](attacks-and-variants.md) §4 (R1) cover only `b ≤ 16`; the `b = 256` case is an argued extrapolation. Optimal generic costs are **[open]** pending the reduction.

The *proposed* bound in §7.2 is weaker than the generic estimate, and it is not yet a proved bound. It degrades through the `q_h²/2^256` collision term and the forking loss (a factor of about `q_h`). Whether that gap reflects a real weakness or only a proof artifact is **[open]**. No EUF attack on SPEC v0.1 exploiting inner-digest collisions was found. The obvious attempts all need a second preimage of an oracle-chosen value, because Sign-O's `R_i` is fresh and random. **[argued]** Such second preimages are reachable at about `2^256/q_S` when `q_S` signatures share a message. That gives SUF wins in L/K/B, and VSRC changed-key wins in K/B ([attacks-and-variants §10](attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack), R8).

**O-1 status (draft): unresolved.** No EUF attack on SPEC v0.1 was found that uses adaptive control of the broken component's contribution. In SUF, and in VSRC's K/B, R8 uses it at about `2^256/q_S` (attacks-and-variants §10). Each such choice buys one fresh uniform challenge per combiner query. Against the listed generic strategies, the 32-byte challenge contributes a success term of order `q/2^256` in either direction. **[argued]** Whether that is adequate is not decided here. Adequacy in the B_j games is **[open]** until the §7.2 reduction, with its accounting for a fixed surviving transcript, is written and checked.

**Expert opinion on the thread.** In [Delving post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3), Pieter Wuille writes of the shared-`e` construction: "I am relatively sure that is fine, including the fact that a 256-bit $e$ hash suffices." **[expert claim]** It is consistent with the strategies analysed here, but it is not an argument, and O-1 stays **[open]** in this document. The written reductions are in [security-proof.md](security-proof.md) §4–§5.

## 9. O-2: should `h_1`/`h_2` or `e` be wider?

- **Wider `e`, for example 64 bytes.** This removes the `2^256` challenge-guessing cap for surviving P-521, and it makes the residue map for P-521 cover more of `ℤ/n_2ℤ`, which special soundness does not require. It costs 32 bytes, for a 162-byte signature. Its main value would be slack in the proposed bound (§7.2). **[argued]**
- **Wider `h_i`.** This would remove the `q_h²/2^256` collision term from the reduction. It would also stop one real attack, at about `2^256/q_S` hash evaluations. With `q_S` signatures on one message, that attack hits a signer's companion digest and wins SUF in L/K/B, and a changed companion key in VSRC's K/B ([attacks-and-variants §10](attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack), R8). No attack at that scale is known for v0.1 EUF. **[argued]**
- The same [Delving post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3) states that a 256-bit `e` suffices. **[expert claim]** It does not change the analysis above.
- Recommendation: keep the v0 widths for the experiment, and leave O-2 **[open]** (SPEC v0.1 §9) until §7.5 item 1 is written properly. Attacks-and-variants §10 settles part of it: the SUF companion term is tight up to constants when `q_S` is comparable to the hash budget, and one tighter-proof route fails. A wider variant would be a new SPEC version, not an amendment.

## 10. O-3: reject `c_i = 0`?

When `c_i = 0`, component `i` proves nothing: `s_i = k_i` for any `R_i = s_i G_i`. Reaching that case through `H_c` costs about `2^255` (`i = 1`) or `2^256` (`i = 2`) queries (§8), the same order as challenge guessing. Rejecting it would change completeness by a negligible amount and security by a negligible amount. **[argued]**

The Lean lane notes that adding the rejection would change the candidate and is not needed for honest correctness (SpecReview). Recommendation: no special case. SPEC v0.1 §9 records this. The vectors `*-zero-challenge` and `*-coincident-c1-0-*` show that, under v0, a non-hashed zero challenge is rejected only at the byte comparison.

## 11. Status of claims made by other lanes

| Claim | Where | Label |
|---|---|---|
| Honest correctness: for nonzero nonces, `verifyAlgebraic` accepts `sign`, for any deterministic transcript | `DCS.honest_correctness`, `Statements/Correctness.lean` | [proved] (RESULTS.md) |
| Envelope round trip `decodeSignature ∘ encodeSignature = ok` | `DCS.signature_roundtrip`, `Statements/Codec.lean` | [proved] (RESULTS.md) |
| Byte verifier equals algebraic verifier after successful decode, valid keys and representable lengths | `DCS.byte_algebraic_correspondence`, `Statements/Codec.lean` | [proved] (RESULTS.md) |
| Special soundness per component with external challenges and `c_i − c_i' ≠ 0` | `DCS.extract_response`, `DCS.extract_secret`, `Statements/Extraction.lean` | [proved] (RESULTS.md) |
| Those premises are satisfiable (toy groups) | `DCS.toy_extraction_witness`, `Statements/Witnesses.lean` | [proved] (RESULTS.md) |
| Fixed hash and reconstructed commitments imply equal raw challenges | `DCS.fixed_hash_challenge_unique`, `Statements/Extraction.lean` | [proved] (RESULTS.md) |
| Distinct challenges `0` and `n_1` share `c_1`; P-521 reduction is the identity on 256-bit challenges | `DCS.real_challenge_residue_collision`, `DCS.real_second_reduction_identity`, `Statements/Witnesses.lean` | [proved] (RESULTS.md). These are numeric facts about the orders, not curve correctness |
| EUF-CMA-B_j or SUF-CMA-B_j for either `j` | none | [open] |

None of the proved or planned Lean statements implies unforgeability. They are algebraic and codec facts. Honest correctness is not a security property.

## 12. Literature

These sources are not captured in this repository and were cited from memory. They supply the standard techniques the sketch relies on. Check them before relying on any specific bound.

- D. Pointcheval, J. Stern. "Security arguments for digital signatures and blind signatures." *J. Cryptology* 13(3), 2000. Forking lemma.
- M. Bellare, G. Neven. "Multi-signatures in the plain public-key model and a general forking lemma." ACM CCS 2006. General forking lemma.
- G. Neven, N. P. Smart, B. Warinschi. "Hash function requirements for Schnorr signatures." *J. Mathematical Cryptology* 3(1), 2009. Short challenges and random-prefix hash properties in the generic group model.
- Y. Seurin. "On the exact security of Schnorr-type signatures in the random oracle model." EUROCRYPT 2012.
- G. Fuchsbauer, A. Plouviez, Y. Seurin. "Blind Schnorr signatures and signed ElGamal encryption in the algebraic group model." EUROCRYPT 2020.
- BIP340, Schnorr signatures for secp256k1: https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki. Tagged hashes and key prefixing. Its test vectors are kept as a fixture in `reference/data/bip340-test-vectors.csv` (see [sources](sources.md)).
