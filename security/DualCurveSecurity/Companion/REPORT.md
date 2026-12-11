# Stage 7.3: Theorems B₂ and B₁

Both accepted-game adversarial-companion reductions are kernel-checked.
Reference correspondence reviews for both complete statements are **AGREE**,
including all six B₁ Corollaries/Certified statement checks. Skeptical Codex
architecture and final implementation reviews are **APPROVED**. See [REVIEW.md](REVIEW.md).

Baseline `db234c1` (A₁/A₂, scalar-order primality and certified integration).
The anticipated B statements reviewed here are security-proof §4.0/§5.2,
as merged in `c0a1fdd`. Only new files under `Companion/` are changed; shared
files, core sources, pins, manifests, SPEC and other lanes' reports are unchanged.

## Checked statements

Use `import DualCurveSecurity.Companion.All`. Namespaces are
`DualCurveSecurity.Companion.Second` (B₂, P-521 survives, K₁) and
`DualCurveSecurity.Companion.First` (B₁, secp256k1 survives, K₂).

For either surviving index i, ε is exactly
`Suite.advantage (P.companionExperiment side adv)` from Stage 7.1. The adversary
receives the honest pair and companion secret, signs under the honest pair,
and returns any companion **group element**, message/context and signature.
Final Verify uses that returned companion; it wins when the key differs from
the honest companion **or** the message/context is fresh. An identity key is
rejected by the actual `earlyValid`. This is an abstract decoded-point game;
no concrete point-decoder/game-equivalence theorem is added.

Let M=2^256, qᵢ=qaᵢ+qs+1 and q_c=qaC+qs+1. The unchanged A error is

```text
δᵢ = qs(1/nᵢ + qᵢ/(nᵢ−1) + q_c/M)
     + qᵢ(qᵢ−1)/(2M) + qᵢ q_c/M + 1/M.
```

The actual source selection probability is `acc = sourceAcceptance P adv qb`.
Each direction proves:

```text
companion_le_selection: ε ≤ acc + δᵢ,
solver_bound:           acc(acc/(qb+1) − μᵢ/M) ≤ Pr[ordinary DLᵢ solver wins],
theorem_Bᵢ:             a(a/(qb+1) − μᵢ/M) ≤ Pr[ordinary DLᵢ solver wins],
                       a = ε − δᵢ, μ₂ = 1, μ₁ = 2.
```

Subtraction is ENNReal truncated subtraction. Hypotheses are precisely structural
`IsQueryBoundP` bounds on the surviving inner oracle, H_c and Sign for every
honest input pair/companion scalar, plus `qaC≤qb+1`. No companion-inner query
bound or companion-key restriction is added. There is no companion hardness
assumption or DL oracle in either solver.

`theorem_Bᵢ_queries` takes `qaC>0` and `qb=qaC−1`, giving denominator qaC.
`theorem_Bᵢ_zero_queries` proves ε≤δᵢ when qaC=0. The same solver in
`theorem_Bᵢ_with_budget` has the checked worst-case bound `2(7N+6)` on bounded
integer draws, including failed replay branches, when N bounds all adversary
primitive queries (including private draws and companion-oracle queries).
The three `_certified` corollaries discharge both primality Facts using the
existing scoped `OrderPrimality` proofs. Exact full-type examples check that
these wrappers change only the two Fact arguments.

## Reuse and branch combination

The A signers, full-field and nonzero distributions, managed states, lazy oracle
handlers, monitored field projections, honest ROM/log adapter and generic
sampling/trace/focus/resource lemmas are reused. New modules adapt only the
source/session/final-result-dependent conclusions. The new K gate is conjoined
into the `verified` argument at source/projection call sites; selection retains
its remaining flag, decoding, cache, challenge and adversary-origin checks.

[SigningKeys](SigningKeys.lean) proves that signing-origin cells satisfy an
allowed-input predicate. Specialized signers establish
`HonestInput P pk input := ∃ h₁ h₂, input = combineInput enc₁ enc₂ pk.1 pk.2 h₁ h₂`.
This records the entire honest pair, rather than introducing another byte-slice
parser. Base handlers preserve the invariant. B₁ reuses the same key predicate
and table invariant, with its own first-monitored handlers.

`signing_origin_honest_queried` proves simultaneously `other=honest` and
`message∈signed`: `Encoding.combineInput_injective` supplies the key equality,
and the existing no-inner-collision freshness argument supplies membership.
This uses the actual verifier's nonidentity witnesses and honest nonzero key.
Thus a changed-key win cannot use a programmed cell, even on a queried message;
an honest-key win uses the usual fresh-message branch.

`verified_K_selected_or_guess` combines the two cases **pointwise**, returning
selection or `VerifierCell`. `clean_K_le_selection` proves the one-event
probability inclusion outside badSim, collision, late preimages and verifier
origin. `raw_success_or_fault_bound` then charges **one δᵢ**, including one final
`1/M` guess and the single `1/nᵢ` signing-simulation charge. No branch factor,
`2δᵢ`, companion collision term, conditioned-fork loss or additional TV loss
is introduced.

Actual selected transcripts and provenance are proved for the returned key.
`main_pathCfReachable` is discharged inside each source fork bound. B₂ uses
ordinary contextual forking; B₁ uses the merged Lemma F and filters distinct
`reduce₁` residues **before** witness erasure. Both actual fork outputs extract
the surviving scalar via the existing fixing lemma and generator faithfulness.
Extraction already uses reconstructed surviving coordinates with companion 0,
which are definitionally independent of the returned companion. It does not
need an equality-of-companions premise between completions.

B₁ retains `(b.drop 100).take 32` and B₂ retains `b.drop 132` on arbitrary
adversarial combiner byte strings. Physical SPEC key/combiner/signature order,
the real uniform raw challenge and both reductions remain unchanged. The honest
signer/key adapters reuse A₁'s proved inner-query commutation and accepted key
order, and A₂'s independent-key averaging. Invalid-message signing-log entries
remain immaterial because Verify rejects those messages.

## Replay and efficiency

The agreed schedule is unchanged: retain the complete prefix before a selected
fresh unprogrammed adversarial H_c miss, then resample that challenge and every
suffix private/inner/adversary/signing random primitive. The independently
sampled honest companion key occurs before any focus and stays in the prefix.
Unit spies are deterministic. The residue filter and extraction are pure.

The checked budget counts bounded integer draws, **not execution time**. As in
A, persistent linear tables and trace/list scans give an argued polynomial
source-level account under efficient group/scalar operations, equality and
encoding, and polynomial adversary time and input/query lengths. Replay may
repeat realized-path traversal and pure continuations; no all-answer enumeration
is used. No exact two-source-run time bound is claimed. B adds the returned
point and its equality test; final Verify still has one surviving-inner and one
combiner call, and the companion call is included in the draw budget's constant.
B₁ adds the residue comparison; extraction uses scalar arithmetic and an inverse.
The source continues after sticky failure and disables selection, as in A.

No new suite or security hypothesis is introduced. The groups/actions/encodings
remain abstract and the three classical ROM roles independent by model. There
is no concrete curve/SHA/RNG/constant-time/bit-security/quantum claim, no C-game
result or hidden companionLog evaluation, and no SUF claim.

## Integration and validation

Lean requires imports before module documentation, so literal EOF import appends
to the shared umbrella do not compile. To preserve the requested shared-file
constraint, **all three shared files are unchanged**. [All](All.lean) exposes B;
[Checks](Checks.lean) uses the existing audit algorithm under a separate namespace
and checks the exact certified types and headline axioms. The existing library
`DualCurveSecurity.+` glob builds this check module, including in the named
CI security command. It uses legacy import mode to expose private proof bodies,
as the accepted audit does. No ambiguous cross-package `AxiomsCheck` import is
needed.

Pins: Lean `v4.36.0`, VCVio `f1e63c780de398fb62206dd5890f27e1ad64e0e6`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, unchanged. Validation of the
candidate based on `db234c1`, with one heavy build at a time and eight threads:

| Command / directory | Result |
|---|---|
| `LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks` / security | PASS, 8,355 jobs including cached targets; 7.59 s wall; max process RSS 4,059,944 KiB |
| `LEAN_NUM_THREADS=8 lake build` / root | PASS, 6,408 jobs including cached targets; 1.03 s wall; max process RSS 919,688 KiB |
| `python3 -I -m unittest discover -s reference -p 'test_*.py'` / root | PASS, 54 tests, 8.021 s |
| `python3 -I reference/gen_vectors.py --check` / root | PASS |
| `python3 -I Proof/import_vectors.py --check` / root | PASS |
| `python3 -I .github/scripts/check_lean_sources.py` / root | PASS, 205 tracked/indexed Lean files including all new modules |
| `python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'` / root | PASS, 4 tests |
| `git diff --cached --check` | PASS |

Times are warm integration runs, not total development or cold-build costs.
GNU time `-v` measured individual process maxima, not combined-process memory.
The security cache occupies 8,365,673,269 bytes; root cache 222,005,885 bytes,
sharing dependencies within this worktree. Builds are serialized with a shared
flock in addition to `LEAN_NUM_THREADS=8`. Logs and caches remain untracked.

The Companion audit covers **2,637 roots / 42,788 type/value dependencies** and
finds exactly `{propext, Classical.choice, Quot.sound}`. The accepted audit on
the same baseline covers 2,321 roots / 42,433 dependencies. Both runtime censuses
are identical: **90 attributes, 64 extern and 26 implemented-by**. No attribute
is added or removed; see [RUNTIME-AUDIT.md](RUNTIME-AUDIT.md). Runtime tests and
kernel-checked security inequalities are separate evidence.

Reference's B₂, B₁ and all final corollary/certified statement reviews are
**AGREE** against security-proof §4.0/§5.2. Final skeptical Codex implementation
review is **APPROVED**, with no blockers; copied-comment nits were corrected. Parent owns RESULTS/ASSUMPTIONS and the maintained prose;
this report and the PR supply the integration record. No core changes requested.
