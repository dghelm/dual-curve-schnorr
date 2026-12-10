# Test vectors

Owner: reference lane. Files: `toy.json`, `real.json` and `hash.json`. They are produced by [`reference/gen_vectors.py`](../reference/gen_vectors.py) from SPEC v0.1, independently of the Lean code. Byte strings are lowercase hex and integers are decimal strings.

**Status: final for SPEC v0.1.** SPEC v0.1 changed no bytes for inputs inside its domain, so the vector bytes are the same as the provisional v0 files. Only the `spec_version` and `status` fields changed. If the SPEC changes again, the files are regenerated. `python3 -I reference/gen_vectors.py --check` fails when they are stale.

## Schema (`toy.json`, `real.json`)

```json
{
  "suite": "toy | real",
  "spec_version": "v0.1",
  "status": "final for SPEC v0.1",
  "generator": "reference/gen_vectors.py",
  "verify_order": ["BadLength", "ScalarOutOfRange1", "...", "ChallengeMismatch"],
  "params": {"sid": "...", "n1": "...", "n2": "...", "G1": "hex", "G2": "hex",
             "scalar_width1": 32, "scalar_width2": 66, "point_width1": 33, "point_width2": 67,
             "sig_len": 130, "tag1": "...", "tag2": "...", "tagc": "..."},
  "notes": ["..."],
  "positive": [
    {"id": "...", "x1": "...", "x2": "...", "k1": "...", "k2": "...",
     "ctx": "hex", "msg": "hex",
     "P1": "hex", "P2": "hex", "R1": "hex", "R2": "hex", "M": "hex",
     "h1": "hex", "h2": "hex", "e": "hex", "c1": "...", "c2": "...", "s1": "...", "s2": "...",
     "sig": "hex"}
  ],
  "negative": [
    {"id": "...", "derived_from": "<positive id>", "mutation": "plain-language description",
     "P1": "hex", "P2": "hex", "ctx": "hex", "msg": "hex", "sig": "hex",
     "expected": "BadLength | ScalarOutOfRange1 | ScalarOutOfRange2 | BadPublicKey1 | BadPublicKey2 | NonceIdentity1 | NonceIdentity2 | ChallengeMismatch",
     "annotations": {"c": "...", "c1": "...", "c2": "...", "R1_reconstructed": "hex", "R2_reconstructed": "hex"}}
  ]
}
```

`M` is the SPEC §4.2 message block. `annotations` is optional. The coincident-residue cases use it to record the challenge integer, both residues and the reconstructed commitments, so another implementation can check the intermediate values as well as the verdict.

`P1` and `P2` are the verifier's key inputs: SEC1 compressed points for the real suite, and fixed-width values for the toy suite. The `BadPublicKey` vectors pin down which encodings must fail.

`BadInputLength` has no vector because it needs a context of at least 4 GiB. Every other reason appears in both suites.

## Coverage (SPEC §8)

| Category | Vector ids (suite prefix omitted) |
|---|---|
| Positive known answers | `basic`, `ctx-msg`, `max-scalars` (every `x_i = k_i = n_i − 1`), `min-scalars` (toy, all 1), `mixed` (real), `long-msg` (300-byte message, 70-byte context) |
| Length | `truncated-1`, `extended-1`, `empty-sig`, `other-suite-sig` (a valid signature from the other suite) |
| Scalar range, with the actual orders | `s1-eq-n1`, `s2-eq-n2`, `s1-max`, `s2-max`, `s2-plus-n2` (real: the non-canonical alias fits in 66 bytes), `both-scalars-out` (precedence) |
| Boundary values that are in range | `s1-eq-n1-minus-1` and `s2-eq-n2-minus-1` are valid encodings that reach the challenge check and reject there. `s1-zero` likewise |
| Public keys | `keys-swapped`, `P1-zero-bytes`, `P2-zero-bytes`, `P1-truncated`, `P2-extended`, `both-keys-bad`. Real only: `P{1,2}-x-not-on-curve`, `-x-eq-p`, `-x-noncanonical` (`x + p` where `x` is valid), `-prefix-04`, `-prefix-00`, `-sec1-infinity`, `-uncompressed`. Toy only: `P1-eq-n1`, `P2-eq-n2`, `P2-max` |
| Nonce identity | `nonce-identity-1` and `nonce-identity-2` (`s_i = c_i x_i`), `nonce-identity-both` (precedence), `zero-challenge-zero-s` |
| Substituted components | `substituted-s1`, `substituted-s2`, `substituted-e`, `e-bit-flip`, `sig-for-other-key` |
| Wrong binding | `wrong-msg`, `wrong-ctx`, `empty-ctx`, `ctx-msg-boundary` (one byte moved across the ctx/msg boundary), `wrong-P1`, `wrong-P2`, `negated-P1` (parity flipped) |
| Distinct challenges with the same `c_1` | `coincident-c1-0-{a,b}` (`c = 0` and `c = n_1`) and `coincident-c1-5-{a,b}`. Toy only: `hashed-e-partner-*` |

### Coincident `c_1` (SPEC §5)

In the real suite, `c_2 = c`, so distinct challenges always differ in `c_2`. They can share `c_1`, but only as a pair `(c, c + n_1)` with `c < 2^256 − n_1 ≈ 2^128.3`. A hashed `e` with value `c` has a partner if and only if `c < 2^256 − n_1` (partner `c + n_1`) or `c ≥ n_1` (partner `c − n_1`), as SPEC §5 states. For a uniform `c` that has probability `2(2^256 − n_1)/2^256 ≈ 2^−126.7`, so the real suite cannot show a hashed `e` next to a coincident partner. Instead it uses externally chosen pairs. For `c ∈ {0, 5}`, both `(c, …)` and `(c + n_1, …)` carry `s_i = k_i + c_i x_i`. The reconstructed `R'_1` is therefore the honest `R_1` for both challenges, and the annotations record it. Both are rejected with `ChallengeMismatch`. `real.json` explains this in `notes`.

The toy suite does include the hashed case. `toy-hashed-e-partner-minus-n1n2` keeps the honest `s_1, s_2` and replaces `e` with `int(e) − n_1 n_2`. Both residues coincide, so both reconstructed commitments equal the honest ones and the recomputed hash is exactly the honest `e`. The verifier still rejects, because it compares bytes. `-minus-n1` and `-plus-n1` keep only `c_1`: `R'_1` is the honest `R_1`, `R'_2` changes, and the recomputed hash matches neither challenge.

These rejections are known-answer facts about SHA-256 on these inputs. They are not a theorem about arbitrary hashes. The general fact is that verification compares the raw 32 bytes.

## `hash.json`

This file has SHA-256 known answers, transcribed from the captured NIST example documents and listed with their sources, and SPEC §4.1 tagged-hash values for all six suite tags on two inputs. A Lean SHA-256 should match the NIST entries before any transcript vector is trusted (see [LANES.md](../LANES.md)). The tagged-hash entries are reference outputs, not published values.

Test keys and nonces are fixed small fixtures for these vectors only. They are not wallet material.
