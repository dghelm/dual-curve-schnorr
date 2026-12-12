# SPEC: shared-challenge dual-curve Schnorr, candidate v0.1

**Status: candidate v0.1, 2026-12-10.** v0 was reviewed against the Lean model ([Proof/SpecReview.md](Proof/SpecReview.md)) and the Python reference, and the adopted changes are listed in §10. Both implementations follow v0.1. This document defines one candidate instantiation of the construction in [Delving Bitcoin #3493](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493) (version 1, [post 1](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1)). It is not byte-for-byte faithful to the post. The post supplies no encoding, so no such fidelity is possible. The post has no security proof. The security reductions for this encoding are in [RESULTS](RESULTS.md#milestone-7-progress).

Every choice is tagged:

- **[N]** normalizes an apparent typo in the source;
- **[V]** chooses a candidate variant where the source is underspecified or where this spec deliberately deviates;
- **[S]** follows the source as written.

Changes after review go through §10 (change log).

## 1. Source normalization

| # | Source (v1) | This spec | Tag |
|---|---|---|---|
| 1 | “64B … 132B … thus 186B total” | 64 + 132 = **196** bytes. The (s,e) variant total of 162 is consistent with 64 + 98; this spec's tuple is 130. | [N] |
| 2 | `R_5 = x_5 G_5` | `R_5 = k_5 G_5`; `x_5` would make the nonce equal the public key. | [N] |
| 3 | Inner hash written both `h(P, R, m)` and `h(R, P, m)` | One order: `R`, then `P`, then the message block (§4.2), following BIP340's `R‖P‖m`. | [V] |
| 4 | `e_combo = h(e_2, e_5)` with no tag | Tagged outer hash that also binds the suite ID and both public keys (§4.3). | [V] |
| 5 | Width of `e` (“if 32B hashes are OK”) | 32-byte challenge string (§5). Its adequacy is an open question (§9), not a result. | [S] as conditional, adopted as [V] |
| 6 | P-521 Schnorr encoding (“BIP340.521”) | Undefined in the source. This spec uses SEC1 compressed points inside transcripts, not x-only (§3). | [V] |
| 7 | No context / domain separation | Context string and suite ID are bound (§4). | [V] |

Source subscripts `2` and `5` are written here as `1` (secp256k1 role) and `2` (P-521 role).

### Later discussion in the thread

As of 2026-12-11, through post 6 (links in [docs/sources.md](docs/sources.md)). None of it changes this specification.

- [Post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3) (Pieter Wuille, `sipa`) is "relatively sure" the shared-`e` construction is fine, "including the fact that a 256-bit `e` hash suffices". It is being considered for a proposed P-521-based signature scheme. The costs the post names are a higher per-byte validation cost and the loss of batch validation. This is an **expert claim, not a proof**. It bears on O-1 and O-2.
- [Post 2](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2) (author, edited) proposes using a SHRINCS signature in place of the P-521 challenge. The author then retracts it: if SHRINCS breaks, its output may be preimageable, which breaks the P-521 component. Post 3 identifies that idea as a reinvention of [Bird-of-Prey 2](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514), and [post 4](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4) agrees, calling its commitment assumption "really strong". That construction is **out of scope** here. In this scheme, each component's contribution to `e` is a hash of that component's transcript. It is not the other scheme's signature output.
- [Post 5](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5) (`AdamISZ`, 2026-12-11) reads the construction as an AND of sigma protocols and asks why `e` is nested rather than one flat hash `h(R_2, R_5, P_2, P_5, m)`, expecting no difference in the ROM. It is studied as VFLAT in [attacks-and-variants §9](docs/attacks-and-variants.md#9-the-flat-challenge-vflat-post-5). The flat form is now kernel-checked in all six games with a smaller loss (RESULTS). It does not change this specification.
- [Post 6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6) (author, 2026-12-11) answers post 5: there is "no real reason" for nesting. It "just looks cleaner / nicer" and "seems completely equivalent", and two separate hashes may make code easier to reason about, separating each algorithm's own transcript from "one other random thing that doesn't matter". This is the **author's stated reason, an expert claim, not a proof**. In this repository's results the two forms have different proved bounds. The nested form carries the inner-digest birthday terms, and the flat form matches single P-521 Schnorr. An impractical attack (R8, about `2^256/q_S` hash evaluations) separates them in SUF for the leaked/chosen/broken-companion games (v0.1 and VSRC) and in VSRC's changed-key K/B games; for v0.1 EUF no attack is known ([attacks-and-variants §10](docs/attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)). The modularity point is real; the flat form also costs fewer SHA-256 compressions.

## 2. Groups and scalars

Group `i ∈ {1, 2}` is a prime-order additive group `𝔾_i` with order `n_i`, generator `G_i` and its own scalar ring `ℤ/n_iℤ`. Scalars of different groups are distinct types; no operation mixes them.

| Suite | Group 1 | Group 2 |
|---|---|---|
| `real` | secp256k1, `n_1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141` | P-521, `n_2 = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409` |
| `toy` | `(ℤ/65521ℤ, +)`, `G_1 = 3` | `(ℤ/4294967291ℤ, +)`, `G_2 = 5` |

The toy groups have trivial discrete logarithms and **no security**. They exist so the construction executes in Lean and so the two lanes can compare bytes. The toy suite has `n_2 < 2^256`, unlike the real suite, so its challenge reduction in group 2 is not the identity (§5).

Both real curves have cofactor 1. For them, “valid point” means on the curve and not the point at infinity.

Public keys reach the verifier as bytes `ser_i(P_i)`. Real suite: SEC1 compressed only, prefix `0x02`/`0x03`, with `x < p` and `x` lifting to a curve point. Uncompressed or hybrid encodings, infinity, `x ≥ p` and non-residues fail. Toy suite: an integer in `[1, n_i)`. The Lean model's byte verifier takes keys that are already decoded group elements. Real SEC1 decoding and curve arithmetic exist only in `reference/`. [V]

## 3. Serialization

All integers are unsigned big-endian, fixed width.

| Item | `real` width | `toy` width | Rule |
|---|---|---|---|
| Scalar in `ℤ/n_1ℤ` | 32 | 2 | canonical representative in `[0, n_1)` |
| Scalar in `ℤ/n_2ℤ` | 66 | 4 | canonical representative in `[0, n_2)` |
| Point of `𝔾_1`, `ser_1` | 33 | 2 | real: SEC1 compressed (`0x02/0x03 ‖ x`); toy: the element's representative |
| Point of `𝔾_2`, `ser_2` | 67 | 4 | real: SEC1 compressed (`0x02/0x03 ‖ x`, x as 66 bytes); toy: as above |
| Challenge `e` | 32 | 32 | raw bytes |

`ser_i` is undefined on the identity. Every algorithm that would serialize the identity fails instead (§6, §7). This is [V]. An x-only/even-Y convention is avoided so that parity is never implicit.

## 4. Transcript hashes

### 4.1 Tagged hash

`H_tag(x) = SHA-256(SHA-256(tag) ‖ SHA-256(tag) ‖ x)`, as in BIP340, with `tag` as ASCII bytes. [V]: the source leaves the hash and its width open.

Suite identifier `SID`, ASCII:

- `real`: `DCS/v0/secp256k1+P-521/SHA-256`
- `toy`: `DCS/v0/TOY-65521+4294967291/SHA-256`

Tags: `T_1 = SID ‖ "/inner1"`, `T_2 = SID ‖ "/inner2"`, `T_c = SID ‖ "/combine"`.

### 4.2 Message block

`M = u32(|ctx|) ‖ ctx ‖ u64(|m|) ‖ m`, where `ctx` is the context byte string, `m` is the message, and `u32`/`u64` are big-endian lengths. [V]

**Input-length domain (v0.1).** The inputs must satisfy `|ctx| < 2^32` and `|ctx| + |m| + D < 2^61`. `D` is the largest fixed overhead of an inner tagged-hash input: 64 bytes of tag digests, plus both serialized points, plus 12 bytes of length prefixes. That is `D = 210` (real) and `D = 84` (toy). The bound keeps every SHA-256 input below FIPS 180-4's limit of 2^64 bits. It also implies `|m| < 2^64`. The combiner input is a fixed 228 (real) or 134 (toy) bytes. Inputs outside the domain are rejected (§6, §7), never truncated.

### 4.3 Challenge

```
h_1 = H_{T_1}( ser_1(R_1) ‖ ser_1(P_1) ‖ M )        32 bytes
h_2 = H_{T_2}( ser_2(R_2) ‖ ser_2(P_2) ‖ M )        32 bytes
e   = H_{T_c}( ser_1(P_1) ‖ ser_2(P_2) ‖ h_1 ‖ h_2 ) 32 bytes
```

Binding `P_1` and `P_2` again in the combiner is [V]. It makes key binding independent of the inner digests. No proof may assume `H` is injective or collision-free unless that is a named, explicitly narrower hypothesis (charter).

## 5. Challenge interpretation

Three representations are kept separate:

1. `e ∈ {0,1}^256`: the 32 raw bytes that are transmitted and compared;
2. `c = int_be(e) ∈ [0, 2^256)`;
3. `c_i = c mod n_i ∈ ℤ/n_iℤ`.

In the real suite `n_1 < 2^256 < n_2`. So `c_2 = c` for every challenge, while distinct `e` can share `c_1` whenever `c' = c + n_1 < 2^256` (for example `c = 0` and `c = n_1`). Verification compares **bytes** `e`, never residues. Extraction theorems must require `c_i ≠ c'_i` explicitly (charter milestone 5).

A hashed real-suite `e` has a coincident-`c_1` partner if and only if `c < 2^256 − n_1` (partner `c + n_1`) or `c ≥ n_1` (partner `c − n_1`). For uniform `c` that has probability `2(2^256 − n_1)/2^256 ≈ 2^−126.7`. Real-suite vectors therefore use chosen pairs such as `(0, n_1)`. The toy suite exhibits the hashed case.

Whether `c_1 = 0` or `c_2 = 0` should be rejected is open (§9, O-3). v0.1 does **not** special-case it.

## 6. Key generation and signing

Inputs: secret keys `x_i ∈ [1, n_i)`, nonces `k_i ∈ [1, n_i)`, `ctx`, `m`. Nonce generation, uniformity, independence and secrecy are **out of scope**. Nonces are explicit inputs, and the honest-correctness theorem states what it requires of them. Nonce reuse across messages leaks keys, as in any Schnorr scheme.

**Component independence (N-X, v0.1).** No secret key or nonce of one component may be derivable from the other component's secrets, for example by deriving both from one seed through a function that is invertible or breakable on either curve. Otherwise breaking one curve exposes the other, and the hybrid goal fails by construction (`docs/security-model.md` §4). [V]

Signing fails, and outputs nothing, if `x_i` or `k_i` is out of range or the input lengths are outside the §4.2 domain.

```
P_i = x_i · G_i           (public keys)
R_i = k_i · G_i
h_1, h_2, e  as in §4.3
c_i = int_be(e) mod n_i
s_i = k_i + c_i · x_i      in ℤ/n_iℤ
σ   = ser(s_1) ‖ ser(s_2) ‖ e
```

`σ` is 130 bytes in the real suite (32 + 66 + 32) and 38 bytes in the toy suite (2 + 4 + 32). Field order follows the source tuple `(s_2, s_5, e)`. [S]

## 7. Verification

`Verify(P_1, P_2, ctx, m, σ) → Accept | Reject(reason)`. It rejects at the first failing step, in this order:

1. `|σ| ≠` envelope width → `Reject(BadLength)`.
2. Parse `s_1`, `s_2`, `e` by fixed offsets. If `int(s_1) ≥ n_1` → `Reject(ScalarOutOfRange 1)`. If `int(s_2) ≥ n_2` → `Reject(ScalarOutOfRange 2)`.
3. Decode `P_1`, then `P_2` (§2). The first that fails gives `Reject(BadPublicKey i)`.
4. If the lengths are outside the §4.2 domain → `Reject(BadInputLength)`.
5. `R'_i = s_i · G_i − c_i · P_i`, checking `i = 1` first. If `R'_i` is the identity → `Reject(NonceIdentity i)`.
6. Recompute `e'` from `R'_1`, `R'_2` by §4.3. If `e' ≠ e` (bytes) → `Reject(ChallengeMismatch)`; otherwise `Accept`.

Rejection reasons are for tests and diagnosis. A deployment might collapse them into one failure. The Lean model must keep the byte-level verifier (steps 1–6) and the algebraic verifier (steps 5–6 over decoded values) as separate definitions with a stated correspondence theorem.

## 8. Required checks (both lanes)

Positive known answers for each suite, plus expected rejections for:

- each step-1–6 reason, including truncated and extended envelopes. `BadInputLength` is tested with declared lengths, since a real instance needs at least 4 GiB;
- `s_i = n_i` (rejected) and `s_i = n_i − 1` (a valid scalar encoding, not on its own an accepted signature), with the actual real-suite orders;
- substituted components (swap `s_1` from another valid signature; replace `e`);
- wrong message, wrong context, swapped/wrong public key, wrong suite (verify a toy signature under real parameters and vice versa where widths allow);
- distinct 256-bit challenges with coincident `c_1` (real orders), showing that byte comparison rejects the non-hashed one. This is a known-answer property of the specific vectors, not a property of arbitrary hashes.

“Every distinct message rejects” is **not** a property of an arbitrary hash and must not be asserted as one.

## 9. Open decisions

| ID | Question | Status |
|---|---|---|
| O-1 | Is a 32-byte shared challenge adequate when one curve is broken? The surviving component faces an adversary who can adaptively choose the broken component's contribution to the combiner. | Open as a tightness question. No attack found; the reductions B and C are kernel-checked (RESULTS). Post 3 states an expert view that a 256-bit `e` suffices, which is consistent with but not a proof of this. |
| O-2 | Should `h_1`/`h_2` be wider, or `e` wider than 32 bytes, for P-521? | Open. Partly answered: R8 shows the SUF companion term is tight up to constants in SUF-L/K/B (and VSRC's K/B term likewise) when `q_S ≈ q` ([attacks-and-variants §10](docs/attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)); v0.1 EUF is open. Keep v0 widths; a wider variant would be a new version (`docs/security-model.md` §9). |
| O-3 | Reject `c_i = 0`? | Not rejected. Reaching it costs about 2^255–2^256 hash queries (`docs/security-model.md` §10). |
| O-4 | SEC1 compressed vs x-only points in transcripts. | v0: compressed. |
| O-5 | Bind the keys in the combiner as well as the inner hashes? | v0: yes (§4.3). |
| O-6 | Batch verification | Out of scope; the source notes that (s,e) form loses common batching. |
| O-7 | Does discrete log in the surviving group stay hard for an adversary that can solve discrete logs in the broken group (`DL_i^{DL-O_j}`)? | Open assumption of Theorems C₁/C₂ and SUF-B (`docs/security-proof.md` §9); generic-model evidence in `security/O7-FEASIBILITY.md`. |
| O-8 | Unforgeability (EUF/SUF-CMA, and the one-component-broken games) | Kernel-checked in the classical ROM over abstract groups for all six games, both directions; the broken-curve games are relative to O-7. See [RESULTS](RESULTS.md#milestone-7-progress). |

## 10. Change log

| Date | Change | Agreed by |
|---|---|---|
| 2026-12-10 | Candidate v0 drafted by parent session | — |
| 2026-12-10 | Recorded later thread discussion (posts 2–4) under §1. No normative change. | parent |
| 2026-12-10 | v0.1: input-length domain and `BadInputLength` (§4.2, §7 step 4); key decoding pinned and checked in order 1 then 2 (§2, §7); nonce-identity check order; component-independence requirement N-X (§6); signing failure conditions; residue-coincidence note (§5); §8 wording on boundary scalars and known-answer properties (§5 partner condition corrected after Lean-lane review); O-1–O-3 statuses, O-7, O-8. No byte changes for inputs inside the domain. | Lean lane (SpecReview items 1–6), reference lane (P1–P6), parent |
