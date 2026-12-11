# Sources

The material this project builds on. Third-party documents are linked, not redistributed. Agents and maintainers may keep local copies under `sources/`, which git ignores (see [AGENTS.md](../AGENTS.md)).

## The construction and its discussion

[Delving Bitcoin #3493: "Shorter combined secp256k1/P-521 signatures"](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493)

| Post | Author | What it says |
|---|---|---|
| [1](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1) | Tadge Dryja (`adiabat`) | The shared-challenge construction this project studies. Unedited (version 1) as of 2026-12-10. |
| [2](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2) | Tadge Dryja | Using a SHRINCS signature as the P-521 challenge. Retracted by its author in an edit. Out of scope here (SPEC §1). |
| [3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3) | Pieter Wuille (`sipa`) | Expert view that the shared-challenge idea is fine, including a 256-bit `e`. Considered for a proposed P-521 scheme. Identifies post 2 as Bird-of-Prey 2. |
| [4](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4) | Tadge Dryja | Agrees about Bird-of-Prey 2 and its strong assumption |
| [5](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/5) | `AdamISZ` | Reads the construction as an AND of sigma protocols. Asks why the challenge is nested, `e = h(e_2, e_5)`, rather than one flat hash, and expects no difference in the ROM. Raises a weak quantum computer that breaks only the smaller curve. Version 1, 2026-12-11. Studied as VFLAT and VFLATSRC in [attacks-and-variants §9](attacks-and-variants.md#9-the-flat-challenge-vflat-post-5). |
| [6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6) | Tadge Dryja (`adiabat`) | Answers post 5: "no real reason" for nesting, which "just looks cleaner / nicer" and "seems completely equivalent"; two separate hashes may make code easier to reason about. Version 1, 2026-12-11. Discussed in [attacks-and-variants §9](attacks-and-variants.md#9-the-flat-challenge-vflat-post-5). |

Related: [Bird-of-Prey 2: non-malleable Schnorr PQ signatures](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514), and [SHRINCS](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158).

### Separate PQ-signature-as-challenge study

[pq-signature-as-challenge.md](pq-signature-as-challenge.md) freezes posts 2–4
of #3493, version 6 of [#2514/1](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514/1),
and version 1 of [#2158/1](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/1).
It is separate from SPEC and milestone 7; its version table records exact
post timestamps and distinguishes literal equations from analytical repairs.

- Jonas Janneck, *Bird of Prey: Practical Signature Combiners Preserving Strong
  Unforgeability*, [ePrint 2025/1844](https://eprint.iacr.org/2025/1844),
  [inspected full version 20260428T172000Z](https://opencryptology.org/2025/1844/versions/20260428T172000Z.pdf).
  Figure 6 defines BoP-2; Definitions 2, 6 and 14 and Theorem 6 identify
  signature spreadness, message-bound security and random-message validity.
  [EUROCRYPT 2026 publication](https://doi.org/10.1007/978-3-032-25317-0_8).
  The ePrint record identifies a CC BY license; this repository links the
  paper and keeps any local copy untracked.

## Standards and test data

- **SEC 2:** Certicom Research, *SEC 2: Recommended Elliptic Curve Domain Parameters*, version 2.0, 2010. <https://www.secg.org/sec2-v2.pdf>. Source of the secp256k1 and secp521r1 (P-521) parameters checked by `reference/test_curves.py`.
- **FIPS 180-4 (SHA-256):** [the standard](https://csrc.nist.gov/pubs/fips/180-4/upd1/final), and NIST's example values: [SHA256.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf) and [SHA2_Additional.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf). These are transcribed into `reference/test_hash.py` and `vectors/hash.json`.
- **BIP340 test vectors:** [bitcoin/bips `bip-0340/test-vectors.csv`](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340/test-vectors.csv) at `c1adae92`. BIP340's code and data are licensed `BSD-2-Clause OR MIT OR CC0-1.0` (its `License-Code` header). The CSV is kept as a test fixture under `reference/data/`.

## Lean and inspiration

- [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs/tree/1758c48e152ca22317b8e680242301505db44a19) at `1758c48e` (MIT OR Apache-2.0). Inspiration for the Model / Scheme / Statements split and the axiom and statement checks. See its [README](https://github.com/ethereum/lean-sphincs/blob/1758c48e152ca22317b8e680242301505db44a19/README.md) and [formal README](https://github.com/ethereum/lean-sphincs/blob/1758c48e152ca22317b8e680242301505db44a19/formal/README.md). No code is copied.
- [Verified-zkEVM/VCVio](https://github.com/Verified-zkEVM/VCVio/tree/f1e63c780de398fb62206dd5890f27e1ad64e0e6) at `f1e63c78` (Apache-2.0), a pinned dependency of `security/`. Its `Schnorr.signature_euf_cma` is the starting point for milestone 7.
- **HOL Light scalar-order factor hints.** The Lucas certificates use integer factors from the order proofs at revision `709290c70298b9b8a8b068e10eaf647897137332`. The primitive roots were found separately, and Lean checks the factors and powers. [secp256k1 (`PRIME_N256K1`)](https://github.com/jrh13/hol-light/blob/709290c70298b9b8a8b068e10eaf647897137332/EC/secp256k1.ml#L57-L67), [P-521 (`PRIME_N521`)](https://github.com/jrh13/hol-light/blob/709290c70298b9b8a8b068e10eaf647897137332/EC/nistp521.ml#L53-L72).
- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.36.0`.
