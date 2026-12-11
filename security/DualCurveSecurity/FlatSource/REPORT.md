# VFLATSRC: literal post-5 flat challenge

The real-width VFLATSRC scheme and its six EUF/SUF L/K/B families, in both
surviving-group directions, are kernel-checked in the isolated classical ROM.
The twelve headlines and their twelve `_certified` forms live in
`FlatSource.First`, `FlatSource.Second`, and `FlatSource.Certified`, all under
`DualCurveSecurity`. This is a transfer of the existing Flat reductions; no
existing Flat definition or theorem statement was changed.

## Frozen scheme and exact correspondence

The single hash input is

```
ser₁(R₁) || ser₂(R₂) || ser₁(P₁) || ser₂(P₂) || raw_message
```

The four nonidentity point fields have real-suite widths 33, 67, 33, 67.
There is no tag, SID, context or message-length prefix in these bytes.
`hashOfRaw` is the identity interpretation: using raw SHA-256 means exactly
hashing this concatenation. The public wrappers require empty context and keep
the frozen Flat input domain with conservative overhead 276. The canonical
130-byte envelope, scalar ranges, accepted zero residues, nonzero keys/nonces,
and raw-challenge byte comparison are unchanged.

`signature_fixedWorld` in Adapter.lean identifies the entire algorithm with its pure
byte implementation, including all rejected envelopes and the complete signing
distribution. Nonempty context produces `contextUnsupported` after signature
decoding and public-key checks, before inherited domain/reconstruction/hash
checks. `valid_complete` checks completeness in the actual single lazy
ROM, not only under one selected hash.

The total injective `routeAddress` preserves inputs shorter than 200 bytes;
otherwise it inserts `messageBlock []` framing between the first 200 bytes and
the remaining suffix. Its image in the long branch has length at least 212;
removing bytes [200,212) is a left inverse. Injection covers **every adversary
byte query**, with no domain or point-parsing premise. On honest/accepted point
tuples the nonidentity width facts identify this image with Flat's actual
framed address. `flatInput_injective` proves raw parsing without a tag; the
context equality follows from the supported-domain guards.

`pull_update`, `route_query`, and `route_run` give exact one-cache
pullback and whole adaptive-program routing, including private randomness.
No finite byte-domain, surjectivity or random-oracle security axiom is assumed.
Flat's tag lives in its concrete hash interpretation, not the ROM address.
The transfer concerns isolated oracle distributions; it does not equate the
concrete outputs of tagged and untagged SHA-256.

`signing_log_transfer` preserves the whole actual byte-reply log,
filtering only nonempty-context queries. An empty-context out-of-domain query
is forwarded and its `none` reply remains recorded. For every accepted source
forgery, `filterLog_message` and `filterLog_pair` preserve message and exact-pair
freshness. Unsupported final contexts become rejecting envelopes in the target.
The K/B changed-key disjunction is unchanged. The six `*_advantage` equalities
therefore have zero transfer loss and no well-formed-adversary hypothesis.

## Theorems and loss

For the actual `FlatSource` game advantage ε, structural bounds `qa` on all
adversary hash requests and `qs` on signing requests, let

```
q_f = qa + qs + 1
δ_flat,i = qs(1/n_i + q_f/(n_i-1)) + 1/2^256
a = (ε - δ_flat,i)_+
```

Each headline proves

```
a (a/(qb+1) - μ_i/2^256)_+ ≤ Pr[explicit transferred DL solver wins],
μ_1 = 2, μ_2 = 1,
```

assuming the request bounds for every public key and supplied companion scalar,
and `qa ≤ qb+1`. Hash queries translate one-for-one; unsupported signing queries
are dropped, so signing counts do not increase. The original `qa,qs` are retained
in the exact Flat loss. No collision, late, companion, programming-conflict or
other transfer term is added. Secp256k1 retains the existing residue-distinct
fork; P-521 retains the raw fork.

`theorem_A_i`, `theorem_B_i`, `theorem_suf_L_i`, and `theorem_suf_K_i` target
ordinary surviving-group DL. `theorem_C_i` and `theorem_suf_B_i` target DL relative
to the companion-DL oracle (SPEC O-7, still [open]). `relativeSolver` is the
existing open Flat broken solver applied to `brokenAdversary`. `translateOpen`
forwards the service unchanged; `companionLog` occurs only in experiment-side
resolution and the proof-only commuting identity, never inside the solver.

The twelve certified forms instantiate these exact statements with existing
`OrderPrimality` proofs. Existing abstract Suite/group/encoding assumptions
remain explicit; no format or correspondence premise is left to callers.
Only the general query-bound headlines are lifted here: there are no separate
VFLATSRC zero-query, positive-query-specialized or primitive-draw-budget
corollaries. No new kernel-checked running-time claim is made.

## Review, scope and validation

Reference correspondence review: AGREE on the plan, literal definitions and
byte adapter, routing/log/budget transfers, and all twelve headlines/certificates.
Skeptical Codex plan and final implementation reviews: APPROVED, with no
remaining actionable issue. The proof is compatible with the frozen §2/§9
VFLATSRC claim; no structural counterexample or parsing failure was found.

Real suite only. The toy suite remains outside these theorems. The decoded-key
abstract interface does not formalize SEC1 decoding or concrete curve arithmetic.
Concrete SHA-256 security/refinement, production nonce generation, constant time,
bit security, quantum security, and interactions with other protocols sharing
untagged SHA-256 are outside the model. Other-protocol domain separation remains
[open], as in the written §9 claim. Correctness tests and ROM theorems do not
settle that question.

Validation passed with `LEAN_NUM_THREADS=8` and one heavy build at a time
under the shared lock:

```
lake build
(cd security && lake build DualCurveSecurity.FlatSource.All DualCurveSecurity.FlatSource.Checks)
(cd security && lake build DualCurveSecurity SecurityChecks)
python3 -I .github/scripts/check_lean_sources.py
python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'
python3 -I -m unittest discover -s reference -p 'test_*.py'
python3 -I reference/gen_vectors.py --check
python3 -I Proof/import_vectors.py --check
```

Core: pass, 6,408 jobs. Scoped security: pass, 9,077 jobs. Complete security plus
central checks: pass, 9,181 jobs. Recorded serialized-command wall durations
are 79.78 s, 103.72 s, and 46.35 s respectively, **including time waiting for
the shared lock**, with existing caches; these are not cold-build times or total
development time. The complete tree, not only the thin headline modules, was
built. Source scan: pass, 577 tracked project Lean files; new files were staged
first. Source-scan unit tests: 4 pass. Reference runtime tests: 93 pass, 20.309 s.
Both vector freshness checks and the whitespace diff check pass. Runtime tests
are separate evidence from kernel-checked proofs.

The scoped and central audits cover 6,025 project/replay roots and 46,604
type-and-value dependencies. The axiom union is exactly `propext`,
`Classical.choice`, `Quot.sound`. All 28 explicit axiom prints pass, including
the twelve certificates, the six game-advantage equalities, routing, parsing,
byte-adapter/completeness and log-transfer facts. The runtime inventory has 94
entries: the previous reviewed Flat inventory's 93 plus Lean's generated
`FlatSource.Reject.ctorIdx` implementation (`_impl`, unsafe). This is constructor
tag dispatch for the new rejection sum, not a cryptographic backend or a proof
axiom. No previously inventoried runtime entry was added or removed otherwise.

Cache disk usage: root 7.4 GiB and security 8.4 GiB (logical directory sizes).
Caches were copied with filesystem copy-on-write, sharing existing package
blocks, rather than independently downloading duplicate dependency trees.
No cache, build output or log is tracked.

Base revision: `5166920`. Exact reviewed topic head and final validation commands,
wall times, disk and audit counts are recorded in the PR for parent integration
into RESULTS. Existing toolchain/manifests remain unchanged, including pinned
VCVio `f1e63c780de398fb62206dd5890f27e1ad64e0e6`. Build output, logs and external
local sources are untracked. RESULTS/README/ASSUMPTIONS were not edited.

AI assistance: OpenAI Codex implemented the transfer and performed a separate
skeptical review; the Reference lane independently reviewed correspondence.
