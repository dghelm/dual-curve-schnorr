# Lean lane skeptical SPEC v0 review (2026-12-10)

Read repository AGENTS, complete charter/addendum, LANES, SPEC v0, README,
[source post v1](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1)
and the pinned [lean-sphincs formal README](https://github.com/ethereum/lean-sphincs/blob/1758c48e152ca22317b8e680242301505db44a19/formal/README.md)
(see the [public source index](../docs/sources.md)).
No upstream scripts or builds were executed. No source text was changed.

The 196/162/130 arithmetic, nonce typo, source hash-order inconsistency,
conditional challenge width and undefined BIP340.521 encoding are faithfully
qualified. Compressed points, tagged hashes, suite/context binding and repeated
key binding define a candidate variant, not a faithful wire implementation.
No robust security result follows from tagging or from algebraic correctness.

Proposed clarifications for parent (nonblocking for algebraic work):

1. §7 needs a result for |ctx| >= 2^32 or |m| >= 2^64. Recommend
   `BadInputLength` after envelope/scalar/key validation, before reconstruction;
   signing also fails for these lengths. Never truncate length prefixes.
2. §8: n_i-1 is a *valid scalar encoding*, not necessarily an accepting complete
   signature. Separate codec acceptance from full verifier acceptance.
3. §7: explicitly check keys in order 1,2 and reconstructed identities in order
   1,2 for stable diagnostic precedence. Byte verifier takes decoded group
   points in Lean; real point parsing/curve arithmetic remains unimplemented.
4. §8 coincident-residue example: rejection of a changed raw challenge is a
   particular known-answer property, not universal for arbitrary hashes.

Lean accepts v0's concrete widths, endian, tuple and transcript choices pending
parent/reference confirmation before shared byte fixtures. Zero challenge is
allowed; adding a zero rejection would change the candidate and is not needed
for honest correctness. Secrets/nonces must be nonzero and generator action
must be faithful to derive nonidentity; generic correctness can state these
point-validity premises directly. Hash is deterministic with exactly 32 output
bytes, with no injectivity/security premise.

Extraction will concern response relations with external challenges and unequal
residues, plus satisfiable toy witnesses. A separate deterministic-verifier
lemma will state that fixed reconstructed commitments imply equal challenges.
It does not prove EUF-CMA, SUF-CMA, oracle forking or surviving-one-curve security.

The legacy review helper is unavailable in this isolated project. A skeptical
available Codex review will be used for actual implementation before completion.
Context7 tools are absent;
Lean/Mathlib API use will be checked against local pinned dependency sources.

## Skeptical peer review, approach pass

An available Codex peer reviewed the actual definitions without editing or building.
Verdict: NEEDS REVISION. It confirmed the nonvacuous extraction scope and raised:

5. SHA-256 accepts fewer than 2^64 *bits*, while v0 permits nearly 2^64
   *bytes*. Add `|ctx| + |m| + overhead < 2^61` to checked signing/verification,
   with overhead 84 (toy), 210 (real), returning BadInputLength. These are the
   largest inner tagged-hash inputs, including the 64-byte tag-digest prefix,
   both serialized points, and the 12-byte length prefixes. Outer hashes and
   fixed ASCII tags are smaller. Without this, the eight-byte bit length silently
   truncates for hypothetical overlong inputs. Parent/reference agreement needed.
6. Strengthen the abstract ScalarCodec with repr(ofNat n)=n below order, enabling
   the accepted decode→encode direction, in addition to existing encode→decode.

Also requested: checked-signing/byte-verification bridge, satisfiable extraction
witnesses, independent vectors, and populated theorem/axiom checks before final
review. All are in scope. Toy's unchecked algebraic core will be named explicitly.

## Resolution and final peer review

The user approved items 1–6 and the SHA bound on 2026-12-10. Retain the separate
context <2^32 rule; the new SHA bound implies the message u64 bound. Both checked
signing and byte verification implement the approved rules. The reference lane
reports agreement and implements them too. The parent subsequently recorded the
accepted changes in SPEC v0.1 §10.

Available skeptical Codex review of actual implementation: **APPROVED**. The
reviewer inspected model, scheme, statements, tests, importer and checks; it ran
the lightweight independent-transcription check, while this lane ran full builds.
The earlier SHA-domain and codec-canonicality findings are resolved. It confirmed
the deliberately limited algebraic/extraction scope and absence of proof holes or
security axioms. Final additions after that review only strengthen the build's
warning policy and pin/print already reviewed theorem statements.

Review of the reference security draft also identified the distinction between
conditional distinct-challenge residue collisions and unconditional collisions,
and wording that incorrectly put both keys into every inner hash. These were
reported in STATUS; the reference lane corrected its draft, including treating
its unforgeability bound as a proposed sketch and avoiding optimal-attack claims.
None of that sketch is relied on by a Lean theorem. Stronger security remains open.

Implementation coverage, exact theorem scope and executed checks are recorded in
[Implementation.md](Implementation.md). No files owned by the reference lane or
parent were edited, except this lane's own STATUS row in LANES.md.

## SPEC v0.1 correspondence recheck

Compared SPEC v0.1 §§2–8 against the existing definitions without changing any
executable definition or theorem. Rejection order matches §7 steps 1–6:
`decodeSignature` covers 1–2; `Toy.verifyEncoded` parses keys in step 3;
`verifyBytes` checks key identities, then `InputLengthsValid` in step 4;
`verifyAlgebraic` implements reconstruction/identity and raw hash equality in
steps 5–6. Scalar widths, actual orders, tuple offsets, endian, unchanged `DCS/v0/`
SIDs/tags, transcript field order and length bounds agree. The v0.1 document
version does not change the SID bytes.

One explanatory SPEC discrepancy for the parent: §5 says a raw challenge has a
coincident-first-residue partner "only if c < 2^256 − n₁". For `M=2^256` and
`δ=M−n₁`, eligibility is **c < δ or c ≥ n₁**. The first condition describes the
smaller member of the pair; the second describes the larger. The already-built
`real_challenge_residue_collision` witness `(0,n₁)` includes both. This changes no
implementation or fixture bytes. SPEC was left untouched.

Scope qualifications remain: the signer takes field scalars, so it has no raw
integer/secret-byte parser that could reject an out-of-range value before scalar
conversion. `signChecked` rejects zero typed scalars and invalid lengths. N-X is
a security-model requirement, not a dynamically checked property or a Lean
security assumption. Real point parsing/arithmetic remain outside Lean. These
are interface/coverage limits, not new security-proof work.

Step references in Lean docstrings and the implementation report now use v0.1's
numbering. The reference lane subsequently marked its vectors final for v0.1;
the transcription check and full LEAN_NUM_THREADS=8 build then passed, as recorded
in the implementation report.
