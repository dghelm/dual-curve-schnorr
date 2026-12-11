# Independent reference implementation

Owner: reference lane. This is a Python implementation of [SPEC](../SPEC.md) v0.1 for the `toy` and `real` suites. It generates the shared [vectors](../vectors/README.md) and checks the expected rejections. It was written from SPEC.md alone, and it does not import, call or read the Lean code.

**Test-only.** Curve arithmetic is affine and variable-time, nonces are explicit inputs, and there is no side-channel or fault hardening. It is not a signing library. All keys and nonces in it are small fixed fixtures.

It uses only the Python standard library. SHA-256 comes from `hashlib`. The tests also call the `openssl` command-line tool as an outside implementation of secp256k1 and P-521 scalar multiplication, and they skip that check when `openssl` is not installed.

## Files

| File | Content |
|---|---|
| `dcs.py` | Groups (toy `ℤ/nℤ`, secp256k1, P-521), SEC1 compressed codec, tagged hash, transcript, `sign`, `verify` |
| `gen_vectors.py` | Writes `vectors/toy.json`, `vectors/real.json` and `vectors/hash.json`. `--check` fails if the files are stale |
| `test_hash.py` | SHA-256 against the FIPS 180-4 example values, plus the tagged-hash definition and suite tags |
| `test_curves.py` | Curve constants against SEC 2 v2.0, primality, `n·G = O` (without reducing the scalar), cofactor 1 by the Hasse bound, SEC1 round trips and rejections, all BIP340 vectors (sign and verify), and public keys cross-checked with OpenSSL |
| `test_scheme.py` | Transcript bytes rebuilt by hand from SPEC §4.3, challenge residues, random sign/verify round trips, rejection precedence, `BadInputLength`, signing preconditions |
| `test_vectors.py` | Vector files are fresh, follow the schema, cover every SPEC §8 category, and re-verify |
| `variants.py` | Frozen milestone-7.6 variants (V0, VSRC, VNOKEY, VRED, VTRUNC(b), VZREJ, VSHARED, VNORANGE, VRESCMP, VFLAT, VFLATSRC) and SHA-256 compression counts for the nested and flat challenges; definitions in `docs/attacks-and-variants.md` §2 |
| `attacks.py` | Attack experiments R1–R3, R5–R7 and the encoding scan (`docs/attacks-and-variants.md` §3–§4). `--scaling --seeds 32` prints the scaling table |
| `concrete_bounds.py` | Evaluates the proved bounds (`δᵢ`, `δStrong_i`, fork shape) at example budgets beside single-curve Schnorr; prints the tables in `docs/concrete-bounds.md`. Arithmetic only, with a hypothetical generic DL advantage |
| `test_concrete_bounds.py` | The bound formulas against RESULTS, the exact inversion, the `security-proof.md` §10 values, and that `docs/concrete-bounds.md` matches the script's output |
| `test_variants.py` | Variant round trips and separations, V0 against every vector, attack forgeries (real-curve VTRUNC(8), toy zero residue), the SPEC v0.1 encoding checks (bit flips, scalar and residue aliases, key encodings), shared-hash role overlaps, residue fiber sizes |

## Commands

From the repository root:

```bash
python3 -I -m unittest discover -s reference -p 'test_*.py'   # 93 tests, about 18 s
python3 -I reference/gen_vectors.py                            # regenerate vectors/
python3 -I reference/gen_vectors.py --check                    # fail if vectors/ is stale
```

Last run: 2026-12-11, Python 3.14.8 and OpenSSL 3.6.5. All 93 tests passed and none were skipped. No linter is installed on this machine, so the only static check was `python3 -W error -m py_compile`.

## Evidence sources

Each published value is transcribed into a test separately from the constant in `dcs.py`, so an error in either one fails a test. Public links for every source are in [docs/sources.md](../docs/sources.md).

- Curve parameters: [SEC 2 v2.0](https://www.secg.org/sec2-v2.pdf) §2.4.1 and §2.6.1. The test strings were machine-extracted with `pdftotext -layout`. The SEC 2 hex for P-521 `n` matches SPEC §2's `n_2`, and `test_spec_orders_match` reads SPEC.md to check it.
- SHA-256: NIST example values ([SHA256.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf) and [SHA2_Additional.pdf](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf)), plus the one-million-`a` FIPS example.
- secp256k1 arithmetic and the BIP340 tagged-hash construction: every row of the [BIP340 test vectors](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340/test-vectors.csv). The CSV is kept as a test fixture in [`data/bip340-test-vectors.csv`](data/bip340-test-vectors.csv). BIP340's code and data are licensed `BSD-2-Clause OR MIT OR CC0-1.0` (its `License-Code` header).
- P-521 has no comparable published Schnorr vectors. It is checked by its published parameters, the order and cofactor checks, and OpenSSL's compressed public keys for the fixture scalars and `n−1`, `n−2`.

During development, a hand-typed P-521 order was 513 bits long. It produced a self-consistent but wrong curve, and it was caught only when the `n−1` boundary fixture failed. The `n·G = O` check had passed vacuously, because `mul` reduces its scalar mod `n`. That check now uses unreduced double-and-add (`mul_unreduced`), and a bit-length test was added.

## Choices adopted in SPEC v0.1

The reference proposed these choices, and SPEC v0.1 adopts them (§10). They are kept here as the correspondence between the spec and `dcs.py`.

1. **Verifier key input.** `Verify` takes public keys as `ser_i` bytes. For the real suite, only 33- or 67-byte SEC1 compressed encodings with prefix `0x02` or `0x03` and `x < p` that lift to a curve point are accepted. Uncompressed and hybrid forms, the one-byte infinity encoding and non-canonical `x ≥ p` all fail as `BadPublicKey i`. For the toy suite, a key is a fixed-width big-endian value in `[1, n_i)`.
2. **`BadInputLength`** follows the Lean lane's proposals (`Proof/SpecReview.md`, items 1 and 5). It is checked after the keys and before reconstruction. It fails when `|ctx| ≥ 2^32` or `|m| ≥ 2^64`, or when the largest inner hash input would reach SHA-256's limit: `|ctx| + |m| + overhead ≥ 2^61` bytes, with an overhead of 84 bytes for toy and 210 for real. Signing refuses the same inputs. No vector can contain it, so the tests drive it through a length override.
3. **Precedence.** Each step checks component 1 before component 2. The full order is `dcs.REASONS`, which is also recorded in each vector file as `verify_order`.
