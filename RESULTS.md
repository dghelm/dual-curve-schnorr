# Results

**As of 2026-12-10, SPEC v0.1.** Milestones 2–5 of the [charter](docs/charter.md) are complete: a typed executable construction, honest correctness, codec correspondence, special soundness, and the expected-rejection checks. **Unforgeability is not proved.** That is [milestone 7](docs/milestone-7-security-proofs.md), now in progress.

The parent re-ran the build, the checks and the tests independently. The lane reports have the details: [Proof/Implementation.md](Proof/Implementation.md) (Lean) and [reference/README.md](reference/README.md) (Python).

## Kernel-checked statements

Each statement is pinned in `StatementsCheck.lean`. `AxiomsCheck.lean` checks every exported `DCS` declaration (341) against `{propext, Classical.choice, Quot.sound}`, and fails the build on anything else.

| Theorem | Statement (informal) | Module |
|---|---|---|
| `honest_correctness` | Nonzero nonces: `verifyAlgebraic` accepts `sign`, for any deterministic transcript function | `Statements/Correctness.lean` |
| `honest_byte_correctness` | Nonzero secrets and nonces, inputs inside the length domain: checked signing succeeds and the byte verifier accepts the encoded signature | `Statements/Codec.lean` |
| `signature_roundtrip` | `decode ∘ encode = ok` | `Statements/Codec.lean` |
| `accepted_encoding_canonical` | Any accepted byte string is the encoding of what it decodes to (no malleable encodings) | `Statements/Codec.lean` |
| `byte_algebraic_correspondence` | After a successful decode, with non-identity keys and valid lengths, the byte verifier equals the algebraic verifier | `Statements/Codec.lean` |
| `extract_response`, `extract_secret` | Two response relations sharing one commitment, with challenge residues whose difference is nonzero: `extract_response` computes a scalar that opens the public key, and `extract_secret` recovers the specified `x` when the key is `x · G` | `Statements/Extraction.lean` |
| `toy_extraction_witness` | Those premises are satisfiable (toy groups) | `Statements/Witnesses.lean` |
| `fixed_hash_challenge_unique` | Two signatures that both verify under the same construction, keys, context and message, with equal reconstructed commitments, have equal challenges. So a distinct-challenge transcript pair with those shared inputs and commitments cannot come from two fixed-hash verifier acceptances. Extraction needs externally supplied challenges (forking). | `Statements/Extraction.lean` |
| `real_challenge_residue_collision` | The distinct challenges `0` and `n_1` have the same secp256k1 residue | `Statements/Witnesses.lean` |
| `real_second_reduction_identity` | P-521 reduction is the identity on 256-bit challenges | `Statements/Witnesses.lean` |
| `toy_prime_orders` | The toy group orders 65521 and 4294967291 are prime | `Statements/Witnesses.lean` |

These are algebraic and codec facts. None of them is an unforgeability result.

## Executed checks

The parent re-ran these on 2026-12-10, from the repository root:

```sh
LEAN_NUM_THREADS=8 lake build                                 # pass, warnings as errors in Checks and Tests
python3 -I -m unittest discover -s reference -p 'test_*.py'   # 35 tests pass
```

Toolchain `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All transitive pins are in `lake-manifest.json`. No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `@[extern]` appears in the project's Lean sources (source scan).

| Evidence | Kind | Coverage |
|---|---|---|
| 153 `#guard` checks transcribed from `vectors/` | runtime, inside the build | SHA-256 and tagged-hash known answers; toy suite: 5 valid signatures and all 46 expected rejections; real suite: envelope, codec and challenge reduction (no curve arithmetic in Lean) |
| Independent Python reference (`reference/`) | runtime | Written from SPEC alone. Checked against NIST FIPS 180-4 examples, SEC 2 v2.0 parameters, all BIP340 test vectors, and `openssl` public keys. Generates `vectors/` (toy: 5 positive, 46 negative; real: 5 positive, 55 negative) |
| Additional Lean guards | runtime | Real-order boundary scalars, truncation and extension, substitutions, wrong message/context/key/suite, rejection precedence, the length domain tested by declared length |

Runtime tests and kernel-checked statements are separate evidence. The Lean SHA-256 is tested against known answers, not proved equal to FIPS 180-4.

## Security status

From [docs/security-model.md](docs/security-model.md) (draft, every claim labelled):

- **Hybrid claim** (unforgeable while either curve survives): **open**. A forking-reduction sketch exists [argued], with its gaps listed. It assumes discrete log in the surviving group stays hard even for an adversary that can take discrete logs in the broken group (SPEC O-7), which is unproved.
- **O-1, the 32-byte challenge:** no attack found. With P-521 surviving, challenge guessing costs about 2^256, against discrete log at about 2^260 [argued].
- **Comparison baseline:** two concatenated independent signatures meet the one-curve-broken game only if each signature covers both public keys [argued].

## Not done

- Unforgeability proofs (milestone 7).
- Real secp256k1/P-521 arithmetic in Lean.
- A SHA-256 refinement proof.
- Concrete security, constant time, nonce generation.
- Anything quantum: both curves fall to Shor.
