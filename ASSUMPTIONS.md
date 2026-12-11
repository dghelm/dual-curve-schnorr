# Assumptions and axiom inventory

**Kernel axioms.** `AxiomsCheck.lean` checks all 341 exported `DCS` declarations and their transitive dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occur, and anything else fails the build. There are no project axioms.

**Named hypotheses of the headline theorems** ([RESULTS.md](RESULTS.md)):

| Hypothesis | Used by | Content and role |
|---|---|---|
| Algebraic setting: scalars `F_i` a `Field`, points `A_i` an `AddCommGroup` with `Module F_i A_i` and decidable equality | every theorem | Abstract. Prime order, finiteness and cyclicity are **not** encoded. The real orders appear only as numeric facts (`Statements/Witnesses.lean`). |
| `Component`: nonzero generator, faithful scalar action | correctness, extraction | Gives non-identity commitments and keys from nonzero scalars. Not cyclicity, finiteness or a sampler. |
| `k_i ≠ 0` (and `x_i ≠ 0` for byte correctness) | `honest_correctness`, `honest_byte_correctness` | SPEC §6 ranges. Excludes identity commitments and keys, which the verifier rejects. |
| `InputLengthsValid` | `honest_byte_correctness`, `byte_algebraic_correspondence` | SPEC §4.2 domain: `|ctx| < 2^32`, `|ctx| + |m| + D < 2^61` |
| `ScalarCodec` laws (`order ≤ 256^width`, canonical representatives below the order, both inverse laws) | codec theorems | Proved for the concrete `ZMod` codecs |
| `c − d ≠ 0` (residue difference) | `extract_response` (yields a scalar opening the given key), `extract_secret` (recovers the specified `x` for key `x · G`) | Stronger than unequal challenge bytes (see `real_challenge_residue_collision`). Shown to be satisfiable by `toy_extraction_witness`. |
| `p_i ≠ 0` for keys | `byte_algebraic_correspondence` | SPEC §7 step 3 |

**Not assumed anywhere:** hash injectivity, collision resistance, random-oracle behavior, nonce uniformity or independence. No theorem here needs them, and none claims a security property that would.

**Assumptions of the unproved security argument** ([docs/security-model.md](docs/security-model.md)). None of these is used by any Lean theorem yet:

- H-ROM, the three hashes modeled as independent random oracles;
- `DL_i^{DL-O_j}` (SPEC O-7);
- component independence N-X (SPEC §6).

Milestone 7 states any of these that it uses as explicit hypotheses or experiments.

**Milestone 7, Stage 7.0** (`security/`). The fixing-lemma prototype takes these as explicit predicates on a finite execution trace, not as assumptions about the scheme:

- `Consistent`: repeated inner inputs give identical answers. A future implementation must prove this; it is not assumed to survive oracle programming.
- No `InnerCollision`: distinct evaluated inputs have distinct digests.
- No `LateFirstPreimage`: no first evaluation after a combiner query outputs that query's digest.

These must later be bounded inside the fork probability argument, not after conditioning on success. The security package's axiom audit covers its VCVio dependencies: only `propext`, `Classical.choice` and `Quot.sound` occur.

**Out of scope by construction:** nonce generation, constant-time behavior, concrete curve correctness, bit security, quantum security.

## Security package (`security/`)

| Hypothesis | Used by | Status |
|---|---|---|
| `Fact (Nat.Prime RealEnvelope.n₁)`, `Fact (Nat.Prime RealEnvelope.n₂)`: the real secp256k1 and P-521 group orders are prime | Stage 7.1 games, Lemma F, Theorem A₂ | Named parameters, **not kernel-checked**. These are standard values, and their primality is checked in the Python reference. A Lean primality certificate would remove the hypothesis. |
| Structural query bounds (`IsQueryBoundP`) on adversarial H₂, H_c and Sign queries | Theorem A₂ | Ordinary resource bounds on the adversary |
| Classical random-oracle model with three independent oracles; abstract groups with faithful generator actions and injective fixed-width point encodings | all security theorems | Model choice; see [security/STAGE71.md](security/STAGE71.md) and [STAGE72.md](security/STAGE72.md) |
