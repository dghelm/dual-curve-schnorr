# Charter (maintained version)

The verbatim original is [sources/research-library/charter-2026-12-10.md](../sources/research-library/charter-2026-12-10.md). It was written in the private research library where this project started, and its paths refer to that library. This page restates its operative content for this repository, with working links. If the two differ, the original records the intent, and this page records how the intent maps onto this repository.

## Scope

An isolated Lean experiment on the shared-challenge secp256k1/P-521 Schnorr construction of [Delving Bitcoin #3493](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493) ([captured post](../sources/delving-3493/post.md)).

- It is experimental formalization, not a protocol proposal or production library.
- The source has no security proof.
- Both curves are elliptic curves, so nothing here bears on quantum resistance.
- No publication, push to public locations, contact with the author, real keys or attack tooling, unless the user authorizes it.

## Source normalization

Preserve the source, and label every deviation. That is now [SPEC.md](../SPEC.md) §1:

- 64 + 132 = 196 bytes, not 186;
- the P-521 nonce is `k_5 G_5`, not `x_5 G_5`;
- one canonical hash-field order;
- the 32-byte challenge and P-521 encoding are design choices, not given by the source.

## Model requirements

- Two distinct prime-order groups with separate scalar types.
- A domain-separated shared challenge from both transcripts.
- `s_i = k_i + (e mod n_i) x_i`.
- Verification by reconstruction and challenge recomputation.
- Explicit failure behavior and key validity.
- Message, both keys, suite and context bound.
- No hash-injectivity assumption.
- Raw challenge bytes, integer interpretation, reduction and serialization kept separate.
- Extraction requires a nonzero residue difference.

## Milestones

| # | Content | State |
|---|---|---|
| 1 | Specification and pinned project skeleton, with skeptical review | done ([SPEC.md](../SPEC.md) v0.1, [Proof/SpecReview.md](../Proof/SpecReview.md)) |
| 2 | Typed executable construction over abstract interfaces, plus a labelled toy instantiation | done |
| 3 | Honest verification correctness (algebraic, not unforgeability) | done |
| 4 | Encodings, round trips, byte/algebraic correspondence, meaningful negative and boundary cases | done |
| 5 | Special-soundness extraction with satisfiable premises, and a written adversary model | done ([docs/security-model.md](security-model.md)) |
| 6 | Honest report and skeptical final review | [RESULTS.md](../RESULTS.md), [ASSUMPTIONS.md](../ASSUMPTIONS.md) |
| 7 | Machine-checked unforgeability, and attacks (added later) | in progress ([milestone-7-security-proofs.md](milestone-7-security-proofs.md)) |

**Minimum completed experiment** (original): a pinned, building Lean project with an executable toy construction, honest correctness, codec round trips and correspondence, meaningful negative cases, and an explicit security-gap report.

## Proof hygiene and reproducibility

- No `sorry`, `admit`, unchecked declarations, native evaluation standing in for proof, or assumed security axioms. Named hypotheses are allowed when narrower than the conclusion.
- Runtime tests and kernel-checked statements are different evidence.
- Pin toolchains and dependencies. Keep build caches and logs out of version control. Never claim production nonce generation, constant-time behavior, concrete curve correctness, bit security or quantum security from abstract-group proofs.

## Inspiration

[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at `1758c48e` provides the Model/Scheme/Statements split, known-answer tests and axiom/statement checks ([captured docs](../sources/lean-sphincs/)). Its scheme, proofs and security claims do not transfer.

## Organization changes since the original

- Parallel lanes: [LANES.md](../LANES.md).
- Relocation to a standalone repository: [AGENTS.md](../AGENTS.md).
- Milestone 7: [milestone-7-security-proofs.md](milestone-7-security-proofs.md).
