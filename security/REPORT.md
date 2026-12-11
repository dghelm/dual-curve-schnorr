# Stage 7.0 feasibility gate

Historical accepted Stage 7.0 report. The authorized next stage is documented
separately in [STAGE71.md](STAGE71.md). The A₂ reduction and its current
review/validation state are in [STAGE72.md](STAGE72.md). The A₁ counterpart is
reported in [STAGE72-A1.md](STAGE72-A1.md).

**Verdict: GO for parent-authorized Stage 7.1. Stage 7.1 has not started.**
The pinned Schnorr and replay targets build, their inspected proof dependencies
use only the allowed axioms, and a deterministic fixing prototype checks in Lean.
This establishes a workable foundation, not unforgeability of SPEC v0.1.
The full game adapter, bad-event probability bounds and both surviving-direction
reductions remain open. No theorem here proves the proposed bound in
[security-model §7.2](../docs/security-model.md).

Scope: [approved milestone-7 charter](../docs/milestone-7-security-proofs.md),
Stage 7.0 only; [maintained original charter](../docs/charter.md).
Core baseline: `03dfa212b33a3d8655a8e024375aa1fa7d5b8337`.
No core source, dependency, SPEC or other lane's document was changed by this
lane. Only `security/` and the Proof STATUS row are lane changes. The parent
owns integration into RESULTS/ASSUMPTIONS and all commits/pushes.

## Dependencies and required builds

`security/` is a separate Lake package, library `DualCurveSecurity`, requiring
the core by the relative path `..` and VCVio by its public git URL at exactly
`f1e63c780de398fb62206dd5890f27e1ad64e0e6`. The core still requires only Mathlib.
The package's [resolved manifest](lake-manifest.json) records all 14 entries
(the core path dependency plus 13 git dependencies), including:

| Dependency | Resolved revision |
|---|---|
| VCVio | `f1e63c780de398fb62206dd5890f27e1ad64e0e6` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| PolyFun | `528b3b1fda285487e55704409bd1b058dc18fcad` |
| QuantumFoundations | `5ecbeec205ce3e9e4a5b7cb900c181884856ba19` |
| cslib | `22b39634cb3dc80d829683ad1f65c5680b722309` |

Lean: `leanprover/lean4:v4.36.0`. Resolution command, from `security/`:

```sh
LEAN_NUM_THREADS=8 lake update --keep-toolchain
```

The sandboxed fetch failed with DNS resolution; the authorized network retry
succeeded. Mathlib's dependency-resolution hook built its cache utility and
unpacked 9,116 already-cached files, with no new cache downloads. No default
VCVio aggregate, quantum library, native cryptographic backend or submodule was
built. QuantumFoundations is resolved, but the selected imports do not build it.
The supplied external browsing checkout was read only; no repository file
refers to it. Dependency checkouts and build outputs are local ignored state.

Commands timed with `/usr/bin/time -v`, one build at a time:

```sh
# From security/: only the upstream modules needed for the gate.
LEAN_NUM_THREADS=8 lake build VCVio.Schemes.Schnorr.Signature \
  VCVio.CryptoFoundations.ReplayFork \
  VCVio.CryptoFoundations.ReplayForkCost VCVio.CryptoFoundations.SeededFork

# From security/: the local library and both mandatory check modules.
LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks

# From the repository root: required integration build.
LEAN_NUM_THREADS=8 lake build
```

| Successful build | Wall time | Maximum RSS reported by time | Lake target/job count |
|---|---:|---:|---:|
| Upstream targets, first build after Mathlib cache setup | 83.91 s | 1,650,932 KiB | 6,750 |
| Local library + final expanded audit/checks, dependencies warm | 5.99 s | 4,040,928 KiB | 7,963 |
| Core integration, cached | 1.10 s | 918,516 KiB | 6,408 |

Counts include cached jobs and are not concurrency settings. RSS is the tool's
reported process metric, not aggregate peak RAM across every concurrent process.
Prototype elaboration/check iterations failed before correction; these times
describe the specified successful runs, not total development time. Dependency
resolution/cache setup was not separately timed.

After the successful checks, `du -sb` recorded 7,882,615,016 bytes for
`security/.lake/`, including 366,253,188 bytes for the VCVio build directory and
92,591,031 bytes for PolyFun's. These are apparent sizes, not filesystem block
allocation or a cold-build minimum. The resolved dependency sources and cached
Mathlib dominate the total. Toolchains and other projects' caches were not changed.

Both `AxiomsCheck.lean` and `StatementsCheck.lean` are roots of the default
`SecurityChecks` target. All local libraries/checks use warnings as errors and
disable implicit undeclared variables.

## Axiom and runtime audit

[AxiomsCheck.lean](AxiomsCheck.lean) walks the actual kernel type/value dependency
graph, including inductive constructors and cycles through a visited set. Roots
are the Schnorr headline, every declaration in ReplayFork, ReplayForkCost,
SeededFork, FiatShamir.Sigma.Fork and OracleComp.Constructions.Fork.Basic,
and all `DualCurveSecurity` declarations. This includes private declarations
and generated helpers in those modules, not merely their exported theorems.

**351 roots; 38,772 reachable declarations; exact axiom union:
`{propext, Classical.choice, Quot.sound}`.** Any other axiom fails the build.
Individual `#print axioms` checks give the same three for:

- `Schnorr.signature_euf_cma`;
- `OracleComp.le_prEvent_isSome_contextFork`;
- `OracleComp.contextFork_success` and `contextFork_propertyTransfer`;
- `OracleComp.isQueryBoundP_contextFork`;
- `OracleComp.le_prEvent_isSome_seededFork`;
- `FiatShamir.Fork.replayForkingBound`;
- `DualCurveSecurity.Fixing.shared_prefix_fixes_commitment`.

The census deliberately uses legacy import mode (no `module` header) to load
transitive private proof bodies. In module mode, even `import all` of the root
can leave indirect imports as signature-only, axiom-shaped placeholders. Reading
those as real axioms produced a false `AddCommGroup.add_comm` alarm during
development. Full-body traversal removes that ambiguity; the individual Lean
axiom checks independently agree. This uses the normal kernel environment, not
a trust-level override or a native proof shortcut.

The independent runtime-attribute census found **61 extern attributes and 19
implemented-by attributes**, including ordinary Lean runtime primitives and
generated constructor dispatch. The complete inventory and inspection findings
are in [RUNTIME-AUDIT.md](RUNTIME-AUDIT.md). There are no handwritten such
attributes under the pinned VCVio/PolyFun source trees used here; the census
does find the generated `FiatShamir.Stateful.CmaQuery.ctorIdx` replacement and
this package's generated `Fixing.Event.ctorIdx`. No native VCVio cryptographic
backend occurs in this closure. Native/runtime equivalence is not certified.

## Lower-level replay interface to reuse

All paths below refer to files at the recorded dependency pins, obtainable
under this package's `.lake/packages/` after resolution.

| Interface | Role and premises |
|---|---|
| `VCVio/CryptoFoundations/ReplayFork.lean`: `OracleComp.contextForkWitness`, `contextFork` | Arbitrary `OracleComp spec α`, not a Fiat–Shamir signature. An output selector `cf : α → Option (Fin (qb i + 1))` chooses an occurrence of index `i`. |
| `CfReachable`, `PathCfReachable`, `CfReachable.toPathCfReachable` | Prove that every selected ordinal is an actual occurrence of the forkable primitive query. The numeric parameter `qb i + 1` bounds selector slots; it does not by itself prove query complexity. |
| `contextForkWitness_success`, `contextFork_success` | Supported success provides a typed common occurrence, two completions with different focused answers, and both outputs selecting the same ordinal. |
| `contextFork_propertyTransfer` | Transfers a separately proved invariant about first-run outputs and logs to both successful branches. |
| `le_prEvent_isSome_contextFork` | With `AnswerMeasure spec`, finite uniform answers at index `i`, and reachability, proves `acc * (acc / (qb i + 1) - 1 / card(Range i)) ≤ Pr[fork succeeds]`, using truncated ENNReal subtraction. |
| `VCVio/CryptoFoundations/ReplayForkCost.lean`: `isQueryBoundP_contextFork` | A structural predicate-targeted source query bound `N` gives an actual replay bound `N + N`, including rejected forks. It is an oracle-query account, not a complete group-operation/time account. |
| `VCVio/OracleComp/Constructions/Fork/Basic.lean`: `Cursor.prEvent_answer_completeOccurrence` | The focused answer of a completion has the configured fresh-query distribution. Candidate interface for bounding residue failures inside a fork, before conditioning on success. |
| PolyFun `PFunctor/Free/Cursor/Occurrence.lean`: `Occurrence`, `Completion`, `ForkView` | The two typed paths retain a common structural prefix. The cursor and continuation retain pre-fork state; the residual computation is run again. |

For the three-oracle application, put managed tables and transcripts in the
simulated program. Select the *fresh sampling occurrence* for the chosen H_c
cache miss, under a dedicated primitive index, rather than an arbitrary cache
hit or the `(message, commitment)` Fiat–Shamir wrapper. Preserve the entire
prefix, including tables, prior oracle answers, sampled keys/signing state and
adversary choices already made. The second completion freshly samples the
focused H_c answer and all subsequent primitive randomness, including later
adversary coins, oracle misses and signing randomness; it does not preserve a
whole fixed random tape. Repeated queries use the retained tables. These are
an intended instantiation and obligations, not a constructed Stage 7.1 adapter.

The Reference lane's concurrent [written draft](../docs/security-proof.md)
§4.3 has the same deterministic fixing claim. Its §4.5 instead proposes keeping
an entire auxiliary tape `ω` fixed and resampling the H_c suffix. That replay
schedule differs from the contextual-fork schedule above. Stage 7.1 definition
review must reconcile the replay choices and their distribution/efficiency
arguments before either written bound is attached to a mechanized reduction.

Stage 7.1 update (2026-12-10): the paragraph above records the historical 7.0
disagreement. Reference and Proof now agree on contextual replay: retain the
prefix and resample the focused fresh, unprogrammed H_c-miss answer and all
residual randomness. The Reference STATUS and written §3/§4 now adopt that
schedule. Stage 7.1 definitions and correspondence checks are in progress.

The future proof must connect physical sampling occurrences to logical combiner
queries, track `q_1`, `q_2`, `q_c`, `q_S` including simulation and verification,
and derive prefix equality of the projected inner/combiner trace. Unqueried
forgery points and programmed signing points need their own treatment. Merely
appending a final verification query cannot be copied from ordinary Schnorr:
the nested commitment-fixing and guess cases must still be established.

## Fixing-lemma prototype

[DualCurveSecurity/Fixing.lean](DualCurveSecurity/Fixing.lean) projects a finite
execution trace to one surviving inner oracle and the corresponding digest
field of combiner queries. `inner x h` records every evaluation, including
repeated evaluations; `combine h` records a query before its answer.
The named, explicit predicates are:

- `Consistent`: repeated inner inputs have identical answers (cache integrity).
- `InnerCollision`: two different evaluated inputs have the same digest.
- `LateFirstPreimage`: a first evaluation of an input, strictly after a combiner
  query, outputs that query's surviving digest. A repeat alone is not this event.

The kernel-checked statements are:

1. `preimage_before`: if the selected combiner at time `c` contains `h`, an
   evaluated input `x` has digest `h`, consistency holds, and the late-first
   event is absent, then some evaluation of `x` with digest `h` occurred
   strictly before `c`. The proof chooses the least evaluation index.
2. `selected_query_fixes_input`: additionally excluding inner collisions makes
   this the unique evaluated input with digest `h` in the whole branch.
3. `shared_prefix_fixes_commitment`: two traces with the same selected digest
   and identical strict prefix before `c`, each consistent and excluding both
   bad events, have equal commitment projections of their evaluated preimages.
   Their post-fork inner answers need not be globally identical.

`StatementsCheck.lean` pins the complete third statement. Small kernel-checked
examples show a clean trace with a repeated evaluation, a genuinely late first
preimage, and an inner collision. This guards against a vacuous notion that
would wrongly count repeats as fresh queries.

**Exact remaining gap:** these are deterministic finite-trace lemmas. No claim
yet relates the trace to a VCVio managed oracle, SPEC encodings, the actual
three-oracle nested transcript, game success, adaptive programming, or a replay
cursor. No bad-event probability is proved. Consistency must be proved from
the future implementation; it cannot be assumed to survive conflicting oracle
programming. The input must be a full, uniquely parsed inner transcript (or
come with a proved injective encoding) before its commitment projection can be
identified with SPEC's reconstructed `R_i`. The two branch bad-event exclusions
must be included in the selector/fork probability argument, not added after
conditioning on a successful fork.

## Consequences for the approved next stage

The positive gate is narrow: dependencies, proof trust, replay interfaces and
the deterministic combinatorial fixing step present no observed blocker.
It does not remove any Stage 7.1 acceptance criterion. Before 7.2:

- Define EUF-CMA, L_j, K_j and B_j, and the relativized DL experiment, with
  witness `x_i` only and explicit finite cyclic/sampling hypotheses.
- Prove the full SPEC v0.1 adapter: exact reductions, nested oracle transcript,
  encoding/length and identity restrictions, signature conversion/query costs,
  signing distributions and forgery-success preservation. Obtain Reference
  lane definition review before relying on those games.
- Re-derive nonzero-sampling simulation error and commitment predictability;
  ordinary Schnorr's whole-field perfect-HVZK constants do not transfer.
- For A_2 use the injective P-521 residue map. For A_1 account for residue
  collisions *inside* the replay probability proof; ordinary Schnorr's
  every-distinct-raw-challenge special soundness is false here. The per-fork
  unconditioned bounds in the charter are not conditional success bounds.
- Supply an explicit reduction and operation/storage/replay account, beyond
  the reusable `2N` query lemma. No efficiency theorem is delivered at 7.0.

No core change is currently required for this gate. Any future encoding or
adapter lemma needed from core will be requested from Lean via Proof STATUS.
Reference definition review is deferred until parent authorization for 7.1.

## Integration evidence and handoff

From the repository root:

```sh
python3 -I Proof/import_vectors.py --check
python3 -I -m unittest discover -s reference -p 'test_*.py'
python3 -I reference/gen_vectors.py --check
```

All passed. The final reference run passed **48 tests**, none skipped, in
7.262 s (7.36 s wall time). This includes the Reference lane's in-flight
variant/attack work, not just the 35 tests in baseline `03dfa21`.
[VALIDATION-SNAPSHOT.sha256](VALIDATION-SNAPSHOT.sha256) records the reference
Python files and vector files present at validation; paths are relative to the
repository root. This evidence does not approve the other lane's security
claims. Runtime tests and kernel-checked theorems are separate evidence.
The earlier run inspected by the reviewer passed the same 48 tests in 6.765 s.
Two Reference source files changed concurrently during review, so the tests,
transcription and regeneration checks were refreshed afterward. The recorded
snapshot matched immediately before and after this final test run. The security
Lean sources and their reviewed claims did not change.

The build cache, tool output and scratch review logs are excluded from version
control. The manifest, source checkers, prototype and inspected audit/report
are the durable evidence. The parent should incorporate the commands, baseline,
pins and explicit prototype hypotheses into RESULTS/ASSUMPTIONS on integration.

Skeptical Codex implementation review: **APPROVED**, 2026-12-10, one substantive
round, session `01a26144-3fa0-7810-9642-bdf65a9bf0c7`. The approved charter was
supplied to a fresh reviewer session because the parent's plan-review session
was not shared with this lane. The initial review was interrupted with the
working turn; the same session was resumed and completed. The reviewer read
the actual artifacts, pinned sources and saved validation evidence, ran no
builds, and found no material Stage 7.0 issue. It specifically confirmed
satisfiable fixing premises, the audit's stated scope, and the distinction
between this gate and the remaining game/probability/runtime claims.

**Stage 7.0 handoff state (historical): stopped for the parent.** Stage 7.1 had not started. No commit,
push or publication was performed by this lane.
