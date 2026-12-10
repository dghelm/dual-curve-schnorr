# Shared-challenge dual-curve Schnorr experiment

**Status (SPEC v0.1, 2026-12-10).** Typed construction, honest correctness, codec correspondence and special soundness are kernel-checked, and independent Python vectors cross-check the Lean code. **Unforgeability is not proved.** [Milestone 7](docs/milestone-7-security-proofs.md) is working on machine-checked proofs and attack analysis. See [RESULTS.md](RESULTS.md).

This is an isolated Lean experiment on the secp256k1/P-521 shared-challenge Schnorr construction from [Delving Bitcoin #3493](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493) ([captured post](sources/delving-3493/post.md)). The design and boundaries are set by the [charter](docs/charter.md). It is ECC/ECC research. It is not post-quantum authorization, a protocol proposal or a production signature library. The post's hybrid-security claim is unproved.

## Layout

The Model / Scheme / Statements / Proof split follows [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs) at `1758c48e` ([captured docs](sources/lean-sphincs/)). The layout is borrowed; none of its code, proofs or security claims are.

| Path | Content |
|---|---|
| [SPEC.md](SPEC.md) | Normative candidate spec (v0.1), with source normalizations and open decisions |
| `Model/` | The setting: abstract groups as field modules (prime order not encoded), hash interfaces, what a signature scheme is |
| `Scheme/` | The construction in Lean, the 130-byte codec, the toy instantiation |
| `Statements/` | Headline theorems: correctness, codec correspondence, extraction |
| `Proof/` | Proofs of the statements |
| `Tests/` | `#guard` known answers and expected rejections, run by the build |
| `AxiomsCheck.lean`, `StatementsCheck.lean` | Axiom inventory and statement pinning, with warnings as errors |
| `reference/`, `vectors/` | Independent Python reference and shared JSON test vectors |
| `docs/security-model.md` | Adversary, oracle and corruption model for any security claim |
| `security/` | Milestone 7: VCVio-based unforgeability proofs (separate Lake package, in progress) |
| [ASSUMPTIONS.md](ASSUMPTIONS.md), [RESULTS.md](RESULTS.md) | Hypothesis inventory and final report |
| [LANES.md](LANES.md) | Which agent owns which files, interfaces between lanes, STATUS |
| [AGENTS.md](AGENTS.md) | Rules for agents working in this repository |
| `sources/` | Verbatim copies of external sources, with [MANIFEST.md](sources/MANIFEST.md) |

## Build

Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`), with all dependency revisions in `lake-manifest.json`.

```bash
lake exe cache get   # prebuilt Mathlib
lake build           # library, Checks and Tests
```

This directory is intended to become a standalone repository and must not reference files outside itself (see [AGENTS.md](AGENTS.md)).
