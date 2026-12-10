# Lean lane implementation report

Scope: charter milestones 2–5, reviewed against [SPEC v0.1](../SPEC.md) and the
[source post](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1). Source review preceded byte
implementation: [SpecReview.md](SpecReview.md). No real elliptic-curve arithmetic
is implemented in Lean. Nothing here establishes robust unforgeability, concrete
bit security, production nonce generation, constant-time behavior or quantum security.

## Construction and correspondence

| SPEC / requirement | Lean implementation |
|---|---|
| Separate scalar arithmetic and additive groups | `Model/Group.lean`: `Component F A` over a field, additive commutative group and module; two separately typed component parameters |
| Raw challenge, integer interpretation, residues | `Model/Hash.lean`: 32-byte `Challenge`, `intBE`, `Challenge.value`; construction-specific `reduce₁`, `reduce₂` |
| Explicit secrets/nonces, response equations | `Scheme/Spec.lean`: `Construction.sign` (unchecked algebraic core), `signChecked` (nonzero secrets/nonces and length validity) |
| §7 steps 5–6: nonidentity reconstruction and raw challenge equality | `Construction.commitments`, `verifyAlgebraic` |
| §7 steps 1–2: fixed widths, endian, canonical scalar bounds | `Scheme/Codec.lean`: `encodeBE`, `ScalarCodec`, `encodeSignature`, `decodeSignature` |
| §7 steps 1–6: byte versus algebraic verifier | `verifyBytes`; accepts already-decoded abstract group elements |
| §7 step 3: exact toy public-key byte parsing | `Scheme/Toy.lean`: `Toy.decodePoint`, `Toy.verifyEncoded`; fixed width and representative in `[1,n)`; error precedence preserved |
| Tagged SHA-256 and canonical transcript | `Scheme/SHA256.lean`: executable SHA-256, `taggedHash`, `messageBlock`, `transcriptHash` |
| Toy prime-order instantiation | `ZMod 65521` with generator 3 and `ZMod 4294967291` with generator 5; distinct scalar types, trivial DLP; `Toy.sign` is checked, `Toy.signAlgebraic` explicitly unchecked |
| Actual-order envelope arithmetic only | `RealEnvelope` in `Scheme/Toy.lean`: 32/66-byte scalar codecs and challenge reductions; **no real verifier** |
| §4.2 / §7 step 4: SHA input domain | `InputLengthsValid overhead ctxLen msgLen`: context < 2^32 and context + message + overhead < 2^61. Overhead 84 toy / 210 real. Checked signing and verification use the same predicate. Message u64 bound is implied. |

The generic algebraic setting is intentionally broader than prime-order cyclic
curve groups: its proofs hold for any field/module with the stated generator
properties. It does not certify group order or a curve implementation. The toy
instantiations do have the stated prime cardinalities (`toy_prime_orders`).
Serialization/hash cores are total internal functions with documented preconditions;
for example `encodeBE` truncates outside its bound. Public scalar codecs carry
bounds, and checked signing/verification enforce input lengths. SHA-256 is checked
against known answers; no formal refinement proof of FIPS 180-4 is supplied.

## Kernel-checked headline statements

- `honest_correctness`: for any deterministic transcript and scalar reductions,
  nonzero nonces imply algebraic verification of the honest response equations.
  This theorem alone allows identity public keys because that verifier is the
  algebraic core.
- `honest_byte_correctness`: additionally requires nonzero secrets, valid lengths,
  and the scalar codec interfaces. The checked signer returns the honest
  signature, and its canonical envelope verifies under the derived public keys.
- `signature_roundtrip`: decoding an encoded signature returns that exact typed
  signature, including all challenge bytes.
- `accepted_encoding_canonical`: every successfully decoded envelope re-encodes
  to precisely the original bytes. `ScalarCodec` carries both inverse laws.
- `byte_algebraic_correspondence`: after successful decoding, nonidentity keys
  and valid input lengths, byte verification equals algebraic verification,
  including its rejection reason.
- `extract_response`: two Schnorr response relations for the same public key and
  commitment, with externally supplied field challenges `c,d` and `c-d ≠ 0`,
  imply `((c-d)⁻¹*(s-t)) • G = P`.
- `extract_secret`: if `P=x•G` and the generator action is faithful, the extracted
  scalar equals `x`.
- `toy_extraction_witness`: simultaneous response-pair premises in both toy
  components with challenges 1,2, fixed nonzero keys and commitments.
- `fixed_hash_challenge_unique`: two algebraic acceptances for fixed
  keys/context/message with equal reconstructed commitments have equal raw
  challenges. Thus this deterministic verifier cannot supply distinct-challenge
  forks; the response-relation extraction theorem is not a forking reduction.
- `real_challenge_residue_collision`: raw challenges 0 and actual secp order n₁
  are distinct but have equal first residues.
- `real_second_reduction_identity`: every 256-bit challenge is below actual
  P-521 order, so its second canonical residue equals its integer interpretation.

The response relation is the security model's `Rel_i`, named `DCS.ResponseRelation`
in Lean. No signing/adversary/oracle game, probability bound, EUF-CMA/SUF-CMA
reduction or QROM argument is mechanized. The written model belongs to the
reference lane; its sketches do not become proved by citing algebraic extraction.

## Assumptions and axiom inventory

`Component` has a nonzero generator and faithful scalar action on it. Arithmetic
uses Lean's `Field`, `AddCommGroup` and `Module` interfaces. Correctness does not
require hash injectivity, collision resistance, random-oracle behavior, nonce
uniformity or independence. Such properties are necessary questions for stronger
security claims and are not silently assumed here.

`ScalarCodec` has order/width fit, bounded representatives, and both inverse laws
on canonical representatives. The concrete ZMod codecs prove these properties.
Extraction explicitly requires nonzero residue difference. It is not implied by
unequal challenge bytes.

`AxiomsCheck.lean` checks all exported `DCS` namespace declarations and their
transitive dependencies against `{propext, Classical.choice, Quot.sound}`, and
fails on any other axiom. It also prints headline inventories. `StatementsCheck`
restates the headline theorem types. No admitted proof, security axiom, native
proof shortcut or unchecked theorem declaration is used. Runtime `#guard` tests
are reported separately from the kernel-checked statements.

## Executed validation

Toolchain: `leanprover/lean4:v4.36.0`. Mathlib:
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0). Exact transitive pins remain
in `lake-manifest.json`. All builds scoped to this project with
`LEAN_NUM_THREADS=8`; no other project/cache/toolchain was modified.

Commands (from repository root):

```sh
LEAN_NUM_THREADS=8 lake build
python3 -I Proof/import_vectors.py --check
python3 -I -m unittest discover -s reference -p 'test_*.py'
python3 -I reference/gen_vectors.py --check
```

The independent JSON transcription produces 153 `#guard` statements: 12 SHA-256
known answers (including NIST padding/multiblock examples), 24 tag/tagged-hash
checks, 50 checks over 5 toy positive vectors, all 46 toy expected rejections,
10 checks over 5 real positive envelope/transcript vectors, and 11 real codec
rejections. Expected values come only from the reference-owned JSON; the importer
never calls cryptographic code to derive them. `--check` is required when JSON
changes, so a cached Lean module cannot hide stale fixture transcription.

Additional local guards cover zero secrets/nonces, exact envelope sizes,
truncation/extension, canonical order−1/order boundaries (actual real orders),
wrong message/context/keys, substituted response/challenge, identity commitments,
key/identity rejection precedence, altered suite ID with unchanged toy widths,
and declared SHA/context length boundaries without huge allocations.

Final Lean validation: the full build passed with warnings treated as errors for
all project libraries; 341 exported DCS declarations passed the axiom whitelist.
The source scan of Lean model/scheme/statements/tests/proofs found no proof
placeholders, security axioms or native proof shortcuts. Independent vector
transcription and reference regeneration checks passed. The importer passed
`python3 -I -W error -m py_compile Proof/import_vectors.py` and standard-library
`tabnanny`; no Python formatter/linter is installed.

Skeptical available Codex final review: **APPROVED** for the actual Lean
implementation and its stated scope. The earlier length-domain and codec findings
were fixed. Review record: [SpecReview.md](SpecReview.md). Parent recorded SPEC
v0.1 and owns README/ASSUMPTIONS/RESULTS integration; this lane does not edit them.

The final reference test rerun passed **35 tests** (none skipped, 5.077 seconds),
after the reference lane added a test during its own review. The original
34-test run also passed. `reference/gen_vectors.py --check` passed against the
current JSON. The final Lean run completed all default library, Checks and Tests
targets successfully. The 6408 Lake target count includes cached dependency
replay; it is not a concurrency setting.

## SPEC v0.1 / finalized-vector recheck

The reference STATUS now marks its vectors **final for v0.1**; toy/real JSON
report `spec_version: v0.1` and `status: final for SPEC v0.1`, and the hash JSON
also reports v0.1. The reference reports only metadata changed, with identical
fixture bytes. After that finalization, these commands passed:

```sh
python3 -I Proof/import_vectors.py --check
LEAN_NUM_THREADS=8 lake build
python3 -I reference/gen_vectors.py --check
```

The full default build succeeded (6408 targets including cache replay); its
axiom whitelist still covers 341 DCS declarations. Source changes for this
recheck are docstrings/report text only: §7 steps 1–6 for byte verification,
step 4 for BadInputLength, and steps 5–6 for algebraic verification. No executable
definition, theorem statement or proof was changed, and no new security-proof
work was started. The §5 partner-eligibility wording discrepancy is reported in
[SpecReview.md](SpecReview.md) and LANES STATUS; SPEC was not edited.

The reference tests were also rerun after finalization:
`python3 -I -m unittest discover -s reference -p 'test_*.py'` passed all 35 tests,
none skipped (4.897 seconds).

## Public-source-link update

Following the parent decision, this report and `Proof/SpecReview.md` link to the
public source post, pinned upstream documentation, or [docs/sources.md](../docs/sources.md),
rather than the ignored local source folder. No source redistribution or manifest
requirement is assumed by these links.

After the parent confirmed the Reference lane's provenance-only vector
regeneration was complete, both requested commands passed:

```sh
python3 -I Proof/import_vectors.py --check
LEAN_NUM_THREADS=8 lake build
```

The transcription already matched, so `Tests/Vectors.lean` required no
regeneration. The root-project build completed successfully (6408 targets,
including cached dependency replay); the axiom whitelist still covers 341 DCS
declarations. No executable definition, theorem, proof, fixture value, commit or
Git history was changed by this update.

The reference tests also passed after the BIP340 fixture move:
`python3 -I -m unittest discover -s reference -p 'test_*.py'` ran 48 tests,
none skipped (6.949 seconds).
