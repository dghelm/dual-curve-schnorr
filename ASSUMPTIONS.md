# Assumptions and axiom inventory

**Kernel axioms.** `AxiomsCheck.lean` checks all 341 exported `DCS` declarations and their transitive dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occur, and anything else fails the build. There are no project axioms.

**Named hypotheses of the core theorems** ([RESULTS.md](RESULTS.md)):

| Hypothesis | Used by | Content and role |
|---|---|---|
| Algebraic setting: scalars `F_i` a `Field`, points `A_i` an `AddCommGroup` with `Module F_i A_i` and decidable equality | every theorem | Abstract. Prime order, finiteness and cyclicity are **not** encoded. The real orders appear only as numeric facts (`Statements/Witnesses.lean`). |
| `Component`: nonzero generator, faithful scalar action | correctness, extraction | Gives non-identity commitments and keys from nonzero scalars. Not cyclicity, finiteness or a sampler. |
| `k_i ≠ 0` (and `x_i ≠ 0` for byte correctness) | `honest_correctness`, `honest_byte_correctness` | SPEC §6 ranges. Excludes identity commitments and keys, which the verifier rejects. |
| `InputLengthsValid` | `honest_byte_correctness`, `byte_algebraic_correspondence` | SPEC §4.2 domain: `|ctx| < 2^32`, `|ctx| + |m| + D < 2^61` |
| `ScalarCodec` laws (`order ≤ 256^width`, canonical representatives below the order, both inverse laws) | codec theorems | Proved for the concrete `ZMod` codecs |
| `c − d ≠ 0` (residue difference) | `extract_response` (yields a scalar opening the given key), `extract_secret` (recovers the specified `x` for key `x · G`) | Stronger than unequal challenge bytes (see `real_challenge_residue_collision`). Shown to be satisfiable by `toy_extraction_witness`. |
| `p_i ≠ 0` for keys | `byte_algebraic_correspondence` | SPEC §7 step 3 |

The core correctness, codec and extraction theorems work without hash injectivity, collision resistance, random-oracle behavior or distributional assumptions on the nonces.

**Security model.** The leaked-key reductions use H-ROM and independent honest key generation. The stronger broken-group oracle game introduces the relativized DL assumption. See [the security model](docs/security-model.md).

- H-ROM, the three hashes modeled as independent random oracles;
- `DL_i^{DL-O_j}` (SPEC O-7);
- component independence N-X (SPEC §6).

**Milestone 7, Stage 7.0 prototype (historical)** (`security/`). The fixing-lemma prototype took these as explicit predicates on a finite execution trace, not as assumptions about the scheme. The later theorems bound all three inside the fork argument:

- `Consistent`: repeated inner inputs give identical answers. The theorems prove it; it is not assumed to survive oracle programming.
- No `InnerCollision`: distinct evaluated inputs have distinct digests.
- No `LateFirstPreimage`: no first evaluation after a combiner query outputs that query's digest.

The theorems bound these inside the fork probability argument, not after conditioning on success. The security package's axiom audit covers its VCVio dependencies: only `propext`, `Classical.choice` and `Quot.sound` occur.

**Out of scope by construction:** nonce generation, constant-time behavior, concrete curve correctness, bit security, quantum security.

## Security package (`security/`)

| Hypothesis | Used by | Status |
|---|---|---|
| `Fact (Nat.Prime RealEnvelope.n₁)`, `Fact (Nat.Prime RealEnvelope.n₂)`: the real secp256k1 and P-521 group orders are prime | Stage 7.1 games, Lemma F, Theorems Aᵢ, Bᵢ and Cᵢ, and their SUF counterparts | The parameterized interfaces accept both facts. The `_certified` query, zero-query and budget corollaries discharge them with the kernel-checked Lucas proofs `prime_n₁` and `prime_n₂`. [OrderPrimality.lean](security/DualCurveSecurity/OrderPrimality.lean) |
| Structural query bounds (`IsQueryBoundP`) on the surviving inner oracle Hᵢ, combiner H_c and Sign, for every adversary input | Theorems Aᵢ, Bᵢ and Cᵢ | The probability bounds use these three budgets. The resource corollaries also bound total adversary queries (including private draws) by N. For Cᵢ, a separate bound qO on the adversary’s companion-DL queries gives at most 2qO forwarded calls. |
| Additional structural bound `qa_j` on queries to the companion inner hash Hⱼ, for every adversary input | SUF-L, SUF-K and SUF-B in both survival directions | With the Hᵢ, H_c and Sign budgets above, this bounds the companion-table collision loss by `q_j(q_j−1)/(2M)`, where `q_j = qa_j + qs + 1` includes final verification and `M = 2^256`. SUF-B uses the separate companion-DL budget qO only to count forwarded calls. |
| Classical random-oracle model with three independent oracles; abstract groups with faithful generator actions and injective fixed-width point encodings | SPEC v0.1 theorems | Model choice; see [security/STAGE71.md](security/STAGE71.md) and [STAGE72.md](security/STAGE72.md) |
| One untagged byte-addressed random oracle shared by every hash role (VSRC); query budget `q_h = qa + 3qs + 3` | VSRC theorems (`Source/`) | Model choice for the literal post-1 construction; see [Source report](security/DualCurveSecurity/Source/Reduction/REPORT.md) |
| One flat random oracle, tagged (VFLAT) or untagged with empty context (VFLATSRC); budget `qa + qs + 1` | `Flat/`, `FlatSource/` theorems | Model choice; see [Flat report](security/DualCurveSecurity/Flat/Reduction/REPORT.md) and [FlatSource report](security/DualCurveSecurity/FlatSource/REPORT.md) |
| Independent generic register model for the two groups | `O7/Generic.lean` only | Evidence for O-7, not used by any security theorem; see [O7-FEASIBILITY](security/O7-FEASIBILITY.md) |
