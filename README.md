# Shared-challenge dual-curve Schnorr experiment

**In response to [“Shorter combined secp256k1 & P-521 signatures”](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493) on Delving Bitcoin**, which closes:

> If anyone has one of those newfangled “LLMs” I keep reading about in the newspaper, maybe they can use that to make some kind of “lean” proof that this construction is just as safe.

Claude and Codex agents built a Lean model of the construction to study that question.

## Short answer

The construction combines secp256k1 and P-521 Schnorr responses with one shared
hash challenge. Its goal is a smaller hybrid signature that stays unforgeable
while discrete log is hard in **either** curve.

**What Lean has checked.** These results cover SPEC v0.1, this repository's 130-byte encoding of the construction. They hold in the classical random-oracle model over abstract prime-order groups. A forger yields a discrete-log solver for the surviving curve in every case below:

| The other curve's side is… | Reduction target | Lean theorems |
|---|---|---|
| leaked (its secret key is given to the attacker) | ordinary DL in the surviving curve | A₁, A₂ |
| attacker-chosen (the attacker picks the companion public key) | ordinary DL in the surviving curve | B₁, B₂ |
| broken (the attacker has an oracle for its discrete logs) | DL in the surviving curve **relative to that oracle** ([O-7](docs/security-proof.md#9-assumption-o-7-what-a-one-curve-broken-claim-needs)) | C₁, C₂ |

Each case is proved for both ordinary unforgeability (EUF-CMA) and strong unforgeability (SUF-CMA), and in both directions (secp256k1 or P-521 surviving). The losses have the usual forking-lemma shape. The simulation error has small terms of order (queries)²/2²⁵⁶ from the 256-bit inner hashes and the shared 32-byte challenge. In the secp256k1 direction the fork term's 1/2²⁵⁶ becomes 2/2²⁵⁶, because two 256-bit challenges can share a secp256k1 residue. The order primalities are kernel-checked as well. See [RESULTS](RESULTS.md#milestone-7-progress) for exact statements and audits.

The same six games are also kernel-checked for two variants: **VSRC**, the construction exactly as post 1 writes it, and **VFLAT**, the single flat hash suggested in [post 5](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5). VFLAT's loss has no inner-digest birthday terms. Post 5's literal untagged form, VFLATSRC, has the same twelve query-bound theorems by a lossless transfer.

**Compared with a single Schnorr signature** ([concrete bounds](docs/concrete-bounds.md); symbolic bounds at hypothetical budgets, not a bit-security claim):
- **secp256k1 surviving:** the dominant forking term is the same as for BIP340 at every budget examined. The extra dual-curve terms are far below it.
- **P-521 surviving:** at 2⁶⁴ hash queries the bound is about 2⁻¹²⁷, against about 2⁻¹⁶³·⁵ for P-521 Schnorr. The gap comes from collision terms on the 256-bit inner digests, not from the challenge length. An impractical attack (R8, below) shows part of it is real in SUF and changed-key games; for v0.1 EUF it is [open].

**What is not settled.**
- **O-7, needed only for C.** A and B reduce to ordinary DL. The broken-curve case C needs DL in the surviving curve to stay hard even with a free DL oracle for the other curve. A written generic-group argument supports this **[argued]** ([§9.2](docs/security-proof.md#92-justification)), and Lean checks its generic-model core ([O7-FEASIBILITY](security/O7-FEASIBILITY.md)). The argument rests on the two groups being independent; their distinct prime orders also mean no nontrivial homomorphism links them. The real risk it leaves open is a *correlated* break: an attack that, by exploiting curve representations, breaks both curves at once. It is an assumption about the real curves, not a theorem here.
- **The post's literal construction.** The construction as post 1 writes it (one untagged hash and no keys in the combiner, frozen here as VSRC) is now kernel-checked in all six games, EUF and SUF, both directions, with one shared-oracle birthday term ([RESULTS](RESULTS.md#milestone-7-progress)). Its broken-curve case rests on O-7, as for SPEC v0.1. The flat-hash variant VFLAT from post 5 (one hash over both commitments, both keys and the message) is also kernel-checked in all six games. Its loss has no inner-digest birthday terms, and with P-521 surviving it matches single P-521 Schnorr ([RESULTS](RESULTS.md#milestone-7-progress)). The source author expects the two forms to be equivalent and nests for readability ([post 6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6)). The proved bounds differ, and part of the difference is real: an impractical attack (R8, about `2^256/q_S` hash evaluations for `q_S` signatures on one message) wins SUF in the leaked/chosen/broken-companion games (L/K/B) against both nested forms and, for VSRC, a changed companion key in games K/B. The flat form is immune. For v0.1 EUF no attack is known ([attacks-and-variants §10](docs/attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)).
- **Scope.** The proofs do not cover real curve arithmetic in Lean, concrete bit security, implementation properties, or quantum attackers. Both curves fall to a quantum computer.

**Research artifact: not for production use and not quantum-safe.** This is an
experimental Lean formalization and independent Python reference, not a protocol
proposal or a signing library.

[SPEC v0.1](SPEC.md) defines a candidate 130-byte signature: a 32-byte secp256k1
response, a 66-byte P-521 response and a 32-byte challenge. The source's
concatenated-signature comparison is 196 bytes (64 + 132); see SPEC §1 for the
arithmetic correction and the explicitly labelled encoding/transcript choices.
This candidate is not a byte-for-byte implementation of an upstream standard.

## Evidence and limits

Status as of 2026-12-11, SPEC v0.1. [RESULTS.md](RESULTS.md) records exact
statements, checks and remaining work; [ASSUMPTIONS.md](ASSUMPTIONS.md)
inventories their hypotheses.

| Status | What the evidence supports | Details |
|---|---|---|
| **Proved** | Honest correctness, codec round trips/canonical acceptance, byte/algebraic correspondence and special-soundness extraction over abstract interfaces. Extraction requires externally supplied challenges with nonzero residue differences. | [Kernel-checked statements](RESULTS.md#kernel-checked-statements) |
| **Proved, security reductions** | For either surviving group, the leaked-key and attacker-chosen companion-key games reduce to ordinary DLᵢ, for both EUF-CMA and SUF-CMA. The broken-group games, including SUF-B, reduce to DL_i relative to the companion-DL oracle (O-7, [open]). The bounds use abstract groups and classical random oracles. Lean checks the game adapter, residue-aware fork and scalar-order primalities. | [Bounds and audits](RESULTS.md#milestone-7-progress), [SUF statements](security/DualCurveSecurity/Strong/REPORT.md) |
| **Tested** | Independent Python real-curve/toy vectors, known answers and expected rejections; Lean toy execution and real-suite envelope/codec/reduction checks. Runtime checks are separate from theorems. | [Executed checks](RESULTS.md#executed-checks), [reference](reference/README.md) |
| **Argued** | The variant and attack study found no practical break of the frozen post-1 variant VSRC. The later O-2 study found R8, an impractical attack at about `2^256/q_S` on SUF in games L/K/B and on VSRC's changed-key games ([attacks-and-variants §10](docs/attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)). Its written transfer of the SPEC bounds to VSRC and VFLAT has since been replaced by Lean theorems for the real suite, as has VFLATSRC's; the toy suite remains argued. | [Attacks and variants](docs/attacks-and-variants.md) |
| **Open** | Assumption O-7 for the real curves; whether the nested form's extra birthday terms (absent for the flat variant VFLAT) are needed for v0.1 EUF and for few signing queries (R8 shows they are tight up to constants in SUF-L/K/B and VSRC's K/B when `q_S ≈ q`); real-curve arithmetic and concrete bit security; SPEC's open encoding decisions. | [SPEC §9](SPEC.md#9-open-decisions), [O-7](docs/security-proof.md#9-assumption-o-7-what-a-one-curve-broken-claim-needs) |

The Lean model uses abstract groups as field modules; it does not encode prime
order or implement real secp256k1/P-521 arithmetic. Real curve arithmetic exists
in the test-only, variable-time Python reference. SHA-256 has known-answer tests,
not a refinement proof. Nonce generation, constant-time behavior and concrete
security guarantees are outside the completed work. Toy groups have trivial
discrete logarithms and no security.

## Verify the artifact

With elan/Lake available, the checked-in `lean-toolchain` selects
`leanprover/lean4:v4.36.0`. Mathlib is pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0); transitive dependencies
are recorded in [lake-manifest.json](lake-manifest.json).

Run from the repository root, with one heavy build at a time:

```sh
export LEAN_NUM_THREADS=8
lake exe cache get
lake build
python3 -I -m unittest discover -s reference -p 'test_*.py'
python3 -I reference/gen_vectors.py --check
python3 -I Proof/import_vectors.py --check
```

`lake build` includes the library, axiom/statement checks and Lean tests, with
warnings as errors. The reference uses the Python standard library; the recorded
run used Python 3.14.8. Its OpenSSL public-key cross-check runs when `openssl` is
installed and is skipped otherwise.

All unforgeability theorems live in the separate `security/` package (pinned
VCVio; the root build does not validate it). It needs roughly 8 GiB of build
cache:

```sh
cd security
LEAN_NUM_THREADS=8 lake exe cache get
LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks
LEAN_NUM_THREADS=8 lake env lean AxiomsCheck.lean   # central axiom audit
```

[security/REPORT.md](security/REPORT.md) has the pins and build evidence.

## Read and contribute

| Path | Purpose |
|---|---|
| [SPEC.md](SPEC.md) | Candidate construction, source normalizations and open decisions |
| `Model/`, `Scheme/`, `Statements/`, `Proof/` | Abstract interfaces, construction, headline statements and proofs |
| `Tests/`, `AxiomsCheck.lean`, `StatementsCheck.lean` | Known answers, expected rejections, axiom inventory and statement pinning |
| [reference/](reference/README.md), [vectors/](vectors/README.md) | Independent Python implementation and shared fixtures |
| [security/](security/REPORT.md) | Security games and the kernel-checked unforgeability reductions (A, B, C, SUF) |
| [RESULTS.md](RESULTS.md), [ASSUMPTIONS.md](ASSUMPTIONS.md) | Evidence, hypotheses and limits |
| [CONTRIBUTING.md](CONTRIBUTING.md), [AGENTS.md](AGENTS.md) | Canonical contribution process and coding-agent rules |
| [docs/sources.md](docs/sources.md) | Public source URLs, standards and upstream test data |

## Credit

The starting idea is Tadge Dryja's (`adiabat`)
[“Shorter combined secp256k1 & P-521 signatures”](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493)
on Delving Bitcoin. The later discussion includes
[Pieter Wuille's assessment](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3)
and Dryja's [edited suggestion](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2)
and [follow-up](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4),
`AdamISZ`'s [question about the nested challenge](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5)
(studied as the flat variant VFLAT in [attacks-and-variants §9](docs/attacks-and-variants.md#9-the-flat-challenge-vflat-post-5)),
and Dryja's [reply](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6) giving readability, not security, as the reason for nesting.
[SPEC §1](SPEC.md#1-source-normalization) records the discussion, its limits and
this project's deviations. Expert comments are not security proofs or an
endorsement of this artifact.

The Model / Scheme / Statements / Proof organization follows
[ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at `1758c48e`.
Only its layout is borrowed; none of its code, proofs or security claims are.

## License and citation

This project's own code and documentation use the [MIT license](LICENSE).
Third-party documents are linked in [docs/sources.md](docs/sources.md);
local copies stay in the git-ignored source folder. The BIP340 CSV under
`reference/data/` is retained as a test fixture under its
[upstream terms](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340/LICENSE),
not relicensed by this project's license. The
[publication audit](docs/publication-audit.md) records the source-handling and
publication decisions.

To cite this evolving artifact, include the revision you used:

> The dual-curve-schnorr contributors. *Shared-challenge dual-curve Schnorr
> experiment*. SPEC v0.1, 2026.
> https://github.com/dghelm/dual-curve-schnorr (commit: FULL_COMMIT_SHA).

Replace `FULL_COMMIT_SHA` with `git rev-parse HEAD` from your checkout. Cite the
source thread separately when crediting the construction; citing this artifact
does not imply a security result.
