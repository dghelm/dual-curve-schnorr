# Stage 7.1: games, SPEC adapter, completeness and sampling

Baseline: `fff19c474e1db8011986f1fb84b3978b4454d856`; SPEC v0.1; VCVio
`f1e63c780de398fb62206dd5890f27e1ad64e0e6`; Lean `v4.36.0`; Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Dependency pins are unchanged from
the accepted [7.0 report](REPORT.md). This stage defines and checks the model
and its correspondence. **It proves no unforgeability reduction or security
bound. Stage 7.2 has not started.**

Implementation validation passes and skeptical Codex review is **APPROVED**.
Reference definition review is requested in Proof STATUS; the replay schedule
is agreed. The lane is stopped for the parent before Stage 7.2.

## Definitions and correspondence with the written games

[Parameters.lean](DualCurveSecurity/Parameters.lean),
[Transcript.lean](DualCurveSecurity/Transcript.lean),
[Scheme.lean](DualCurveSecurity/Scheme.lean) and
[Games.lean](DualCurveSecurity/Games.lean) define the construction and games.

| Written §2 object | Lean object / exact convention |
|---|---|
| Raw 256-bit challenge | Core `DCS.Challenge`; `challengeEquiv` gives the bijection with `Fin (256^32)` and `challenge_card` proves cardinality `2^256`. Sampling transports the direct integer sampler; it does not enumerate all challenges. |
| Groups / scalar fields | Abstract `A₁,A₂`, scalars `ZMod RealEnvelope.n₁` and `ZMod RealEnvelope.n₂`; `Suite` carries generators, faithful actions, bijective generator actions, and fixed-width nonidentity point encodings. |
| Nonzero independent secrets/nonces | `Secrets` / `Nonces` are the product of the two nonzero scalar subtypes. `sampleSecrets` samples the coordinates independently. The signing nonce sampler uses the same distribution, with fresh draws. |
| Three independent lazily sampled oracles | `HashSpec` is a sum of three separate byte-input oracle families. `Base` adds private uniform sampling. `runtime` is VCVio's empty-cache `ProbCompRuntime.rom HashSpec`. Repeated cells are cached; different roles are different cells, even for identical input bytes. |
| Sign / Verify | `Suite.signature : SignatureAlg (OracleComp Base) Message (A₁ × A₂) Secrets Envelope`. `Message` is `(ctx,msg)`; `Envelope = Option Bytes`, where `none` represents signing failure. Successful envelopes are the canonical 130-byte `(s₁,s₂,e)` format. |
| EUF-CMA | `Suite.eufExperiment`, directly VCVio's `SignatureAlg.unforgeableExperiment`. |
| L_j | `Suite.leakedExperiment`: receives the honest public pair and the companion scalar; signing stays under the honest pair. |
| K_j | `Suite.companionExperiment`: final output contains an arbitrary companion point. Win requires verification under that point and `(point changed OR message fresh)`. A changed point wins even on a signing-query message. Identity companion keys are rejected. |
| B_j | `Suite.brokenExperiment`: K_j plus an actual companion-DL oracle interface, interpreted by the unique inverse generator action. The ideal oracle is total, including at identity. |
| DL_i | `Suite.dlExperiment`: sample a nonzero surviving scalar, give its public point to the solver, compare the scalar answer exactly. |
| Relativized DL_i | `Suite.relativeDLExperiment`: the solver has `unifSpec + DLSpec` queries; the companion oracle is the same total ideal logarithm used in B_j. |

The Lean index `Survivor.first` / `second` names the surviving component `i`;
the L/K/B suffix in the written model names its opposite, `j`. This naming
translation is the only index convention change. The companion key is chosen
after adaptive queries by being part of the adversary's final output, not fixed
in an initialization phase.

Two interface details are explicit rather than silently changing §2:

- `none` is an observable Sign failure and is always rejected as a forgery.
  Adversaries can also output arbitrary `some bytes`; malformed/noncanonical
  bytes fail the core decoder. No commitment-form signature replaces `(s₁,s₂,e)`.
- VCVio logs all signing queries, including requests outside the input domain.
  The written `Q` includes successful requests. `Suite.valid_freshness` proves
  that filtering out out-of-domain requests does not change freshness of any
  valid final message. `verify_outside_domain` proves all other messages lose.
  Thus this logging convention does not alter the winning event.

The group elements supplied as keys are already decoded, matching the core's
documented abstract verifier interface. Concrete SEC1 decoding and real curve
arithmetic remain outside the Lean theorem. The abstract encoding assumptions
are fixed widths and injectivity on nonidentity points, not hash injectivity.

## Complete adapter

The adapter does not identify the scheme with an arbitrary core `Construction`:
`Suite.core` fixes the actual real orders, the natural-integer residue casts,
overhead 210, and the exact nested transcript over the supplied encodings.

- `core_residues` pins both reductions to `int_be(e)` cast into the corresponding
  actual-order `ZMod`. The existing core numeric P-521 identity and secp256k1
  collision facts continue to apply; no distinct-residue assumption is invented.
- `functionalTranscript_ofHash` identifies the functional transcript with the
  core's real-suite tagged-hash transcript, for **every** deterministic underlying
  hash. This does not prove the H-ROM independence idealization for SHA-256.
- `oracleTranscript_queries` pins the exact byte payloads and order of the two
  inner queries followed by the key-binding combiner query. No extra oracle
  evaluation is introduced by signature-format conversion.
- [Encoding.lean](DualCurveSecurity/Encoding.lean) proves context/message parsing,
  inner-input and combiner-input injectivity under the encoding and valid-length
  premises. `raw_challenge_eq` equates challenge equality with equality of all
  raw bytes, not residues. `envelope_width` and `envelope_roundtrip` pin the
  130-byte format to the core codec.
- `core_verify_accept` proves that the effectful verifier's domain, key,
  reconstructed-identity and challenge checks are exactly the acceptance
  condition of the core byte verifier, including arbitrary malformed envelopes.

[Adapter.lean](DualCurveSecurity/Adapter.lean) independently checks every
algorithm under every fixed total hash world:
`signature_fixedWorld` identifies the interpreted oracle scheme with
`functionalSignature`, which calls the actual core signer/byte verifier.
The fixed-world parameter is a proof device; no infinite random-function table
is sampled and no eager-table distribution is assumed.

[CoreLift.lean](DualCurveSecurity/CoreLift.lean) then lifts the core algorithms
effectfully: each operation makes the exact three protocol queries and
reconstructs a total completion at the three observed cells before executing
the pure core algorithm. Off-trace values are arbitrary and immaterial. This
completion is local to the adapter operation; it never replaces the runtime's
lazy oracle or caches. `coreLiftSignature_eq` proves equality with the actual
oracle signature algorithm **as oracle computations**, not merely equality of
fixed-world tests.

[GameAdapter.lean](DualCurveSecurity/GameAdapter.lean) substitutes that equality
through each of EUF-CMA, L_j, K_j and B_j. `euf_adapter`, `leaked_adapter`,
`companion_adapter`, `broken_adapter` identify the complete computations,
including adaptive signing queries, output key choices, randomness, freshness
checks and final verification. `all_games_probability` explicitly preserves
all four success probabilities under the actual three-oracle runtime.
This also preserves each signing distribution. There is no reduction overhead
or probability loss for the adapter.

## Completeness and nonzero sampling

[Completeness.lean](DualCurveSecurity/Completeness.lean) proves completeness
under **actual lazy random-oracle semantics**, using VCVio's theorem that each
supported cached execution admits a consistent total deterministic answer
assignment. It is not just a fixed-hash signer/verifier round trip.

- `valid_complete` proves acceptance probability 1 on SPEC's input domain.
- `perfectlyComplete` packages it as VCVio's `SignatureAlg.PerfectlyComplete`
  for `validSignature`, whose message type is restricted to that domain.
  The unrestricted-message signature intentionally does not claim perfect
  completeness on invalid inputs: Sign returns failure there.
- `verify_outside_domain` and `verify_identity_key` prove the required losses
  are exact rejections, independently of oracle answers.
- `publicKey_nonzero` proves both honestly generated keys are nonidentity.
  `keygen_first_marginal` / `keygen_second_marginal` give the exact surviving
  key distribution used in the corresponding nonzero DL experiment.

[Sampling.lean](DualCurveSecurity/Sampling.lean) derives local simulation facts
afresh for nonzero nonces:

| Statement | Checked content |
|---|---|
| `responseEquiv`, `response_uniform` | For fixed `x,c`, uniform `k ≠ 0` maps bijectively to uniform `s ≠ c*x`. The response is not uniform on the entire field. |
| `nonzero_transcript` | Equality of every event probability for the joint `(R,s)` distribution under honest nonzero `k` and the restricted uniform-response distribution, for each fixed external field challenge. |
| `nonzeroActionEquiv` | Bijective generator action restricts to an equivalence of nonzero scalars and nonidentity points. |
| `nonzero_card`, `commitment_predictability` | The nonzero space has `N−1` elements. Its commitment predictability is at most `1/(N−1)`, derived rather than inherited from whole-field Schnorr. |
| `oneShotSimulator` | A full-field response simulator with an explicit identity-abort output. Its program does not take the surviving secret. |
| `identity_abort`, `oneShotSimulator_abort` | For every fixed challenge and public point, the unconditioned identity/abort probability is exactly `1/N`, assuming a bijective generator action. |
| `oneShotSimulator_mass` | Every non-abort `(R,s)` atom satisfying reconstruction and `R ≠ 0` has mass `1/N`; every other atom has mass zero. |

Here `N = Fintype.card F` stays symbolic. The restricted-response distribution
in `nonzero_transcript` depends on `x`; it is a distribution identity, not the
efficient no-secret signer. The executable-shaped one-shot simulator instead
samples the full field and has the separately quantified abort. Global
signing-oracle simulation, programming failures and their accumulated game
loss are Stage 7.2 work, not claimed from these local lemmas. In particular no
full-field perfect-HVZK constant is inherited and no bound is applied after
conditioning on fork success.

## Accounting and replay agreement

[Accounting.lean](DualCurveSecurity/Accounting.lean) projects a log of the
**whole experiment** to all hash inputs, retaining Sign/final-Verify calls.
`evaluations` counts every call by role; `definitions` counts distinct cells
in the honest games; `definitions_le_evaluations` proves their relation.
`signingQueries` counts the signing log. `selectorSlots` is separate (`qb+1`).
A future programmer must add an explicit definition log for programmed cells;
programming is not silently counted as a hash evaluation.

Reference and Proof STATUS record the agreed schedule: use VCVio `contextFork`,
retain the full prefix/cache/signing/adversary state, and freshly sample the
focused fresh **unprogrammed H_c miss** and all residual randomness. H_1/H_2
misses and Sign-programmed values use non-focus sampling. The rewritten written
§3 and §4 adopt this schedule and distinguish selector slots `q_F` from cell
definitions and evaluations. No fixed-auxiliary-tape forking theorem is imported
into this model. The forking instantiation itself remains Stage 7.2.

## Explicit hypotheses for parent inventory

- Real scalar-order primality is supplied as two named `Fact (Nat.Prime n_i)`
  parameters. No unchecked axiom or unproved concrete curve theorem is added.
  The concrete-instance style linter is disabled locally precisely to retain
  these conditional hypotheses rather than assert new global instances.
- Standard field/additive-group/module laws; nonzero and faithful generator
  actions; bijectivity for cyclicity and the stated nonzero sampling facts.
- Fixed-width point encodings injective on nonidentity points, with widths
  33/67, and the exact real scalar codecs already proved in core.
- Uniform finite mathematical samplers, provided by VCVio and proved finite
  equivalences. Nonzero finite-type sampling is noncomputable mathematical
  enumeration; no production sampler or runtime efficiency is certified here.
- Classical H-ROM semantics of three independently sampled oracle roles,
  explicitly implemented by the pinned runtime. Nothing establishes that a
  concrete tagged SHA-256 function realizes that idealization.
- Valid-length premises on completeness and parsing; the public game verifier
  checks them instead of accepting arbitrary inputs under an assumed domain.

No hardness premise, assumed security axiom, real-curve correctness,
constant-time/production-nonce claim, concrete security bits or quantum claim
is introduced. The parent's RESULTS/ASSUMPTIONS integration should distinguish
these hypotheses, the kernel results and runtime test evidence.

## Validation and remaining gates

All mandatory builds and integration checks pass. Final commands:

```sh
# From security/, with /usr/bin/time -v:
LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks

# From the repository root:
LEAN_NUM_THREADS=8 lake build
python3 -I -m unittest discover -s reference -p 'test_*.py'
python3 -I Proof/import_vectors.py --check
python3 -I reference/gen_vectors.py --check
sha256sum -c security/VALIDATION-SNAPSHOT-71.sha256
```

One heavy job ran at a time. The security build/audit completed in **17.67 s**
(warm dependencies, 7,999 Lake jobs including cached replay; maximum reported
RSS 3,997,652 KiB). The final cached core build completed in **1.26 s** (6,408 jobs;
RSS 913,540 KiB). The final independent reference run passed **48 tests**, none
skipped, in **6.846 s** (6.89 s wall; RSS 21,072 KiB). The vector checks and
reference/vector snapshot checks all pass. Runtime tests remain separate from
the kernel-checked statements. Failed proof/elaboration iterations are not
included in these successful-run times; these are not cold-build estimates.
The reviewer inspected an earlier passing core/reference run (1.29 s and
6.601 s respectively). During review the parent/Reference lanes migrated source
provenance and the BIP340 fixture into `reference/data/`; the current parent
HEAD is `7f5b297496d42e53fbbf374fdc4c86e6e6055443`. The integration commands were
rerun afterward, and the final reference/vector/CSV snapshot matched before and
after testing. No security Lean source changed after review.

The final census covers **719 roots and 39,727 type/value dependencies**. Its
exact axiom union is `{propext, Classical.choice, Quot.sound}`. Both mandatory
check modules remain default targets with warnings as errors. The complete
runtime inventory and inspection delta are recorded in
[RUNTIME-AUDIT-71.md](RUNTIME-AUDIT-71.md): **87 attributes**, comprising 64
extern and 23 implemented-by replacements, with seven additions to Stage 7.0.
All additions are ordinary representation projections or generated constructor
dispatch; none is a native cryptographic backend. This is not a compiled-code
correctness certificate.

After checks, `du -sb` recorded **7,911,357,190 bytes** in `security/.lake/`,
including **38,486,329 bytes** in this package's build directory. The VCVio and
PolyFun build subdirectories remain 366,253,188 and 92,591,031 bytes. These are
apparent byte sizes, not block allocation or aggregate peak resource use.
All build outputs and raw logs remain outside version control.

Skeptical Codex implementation review: **APPROVED**, one substantive Stage 7.1
round, session `01a26144-3fa0-7810-9642-bdf65a9bf0c7` (continuing the accepted
7.0 review). It inspected the actual definitions, proofs, pinned framework and
validation evidence, ran no builds, and found no material issue. It confirmed
the game semantics, the effect-level adapter and adequacy of the explicitly
scoped local nonzero-sampling foundation. Its verdict explicitly reserves the
global programmed-signing coupling to Stage 7.2 and notes the pending gates.

Reference definition correspondence review is still requested via STATUS and
is a prerequisite, together with parent approval, for Stage 7.2. **Stopped for
the parent; no commits or pushes by this lane.** The next stage must prove the actual signing simulation/coupling,
bad-event and replay bounds and explicit reductions before any A_i claim.
