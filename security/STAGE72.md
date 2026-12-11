# Stage 7.2 A₂ — parent handoff

**The complete A₂ inequality kernel-checks, skeptical Codex review is APPROVED,
and integration validation passes.** Reference’s review of the new T1/top-level
correspondence is requested in STATUS and has not yet been recorded. A₁ has not
been started. The parent owns acceptance,
commits, pushes, and integration into RESULTS and ASSUMPTIONS.

Baseline `afd9e79`; Lean `v4.36.0`; VCVio
`f1e63c780de398fb62206dd5890f27e1ad64e0e6`; Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The accepted manifest is unchanged.
The parent reports Lemma F merged separately in PR #7; it is absent from this
checkout and is not needed for A₂.

## Statement and comparison with the written proof

[SecondTheorem](DualCurveSecurity/SecondTheorem.lean) proves T1:

```text
ε ≤ acc + δ₂,
M = 2^256,
q₂ = Q²_A + Q_S + 1,
q_c = Qᶜ_A + Q_S + 1,
δ₂ = Q_S(1/n₂ + q₂/(n₂−1) + q_c/M)
      + q₂(q₂−1)/(2M) + q₂ q_c/M + 1/M.
```

Here ε is exactly `Suite.advantage (P.leakedExperiment .second adv)`, the
accepted SPEC v0.1 L₁ game. `acc = sourceAcceptance P adv qb` is the explicit
simulator's selected-output probability, averaged over ordinary nonzero DL
instances. All query bounds are structural, on every adversary execution path.
`qb+1 ≥ Qᶜ_A` is required, and slot completeness is proved.

[SecondProbability](DualCurveSecurity/SecondProbability.lean) proves T2+T3:

```text
acc(acc/(qb+1) − 1/M) ≤ Pr[P.dlExperiment .second (solver P adv qb) = true].
```

[SecondCorollaries](DualCurveSecurity/SecondCorollaries.lean) combines these:
for `Qᶜ_A > 0`, choose `qb = Qᶜ_A−1`, let `a = ε−δ₂` using ENNReal truncated
subtraction, and obtain

```text
a(a/Qᶜ_A − 1/M) ≤ Pr[P.dlExperiment .second (solver P adv (Qᶜ_A−1)) = true].
```

For `Qᶜ_A = 0`, `zero_source_acceptance` and `theorem_A₂_zero_queries` prove
`acc=0` and `ε≤δ₂`. There is no division by zero. The errors, selector slots,
ordinary DL-instance distribution and P-521 fork penalty agree with
security-proof §3–§4. No hardness assumption on the companion group and no
companion-DL oracle appear. Reference agreed on the earlier T2+T3 statement;
review of the new T1 and top-level statements is requested in STATUS.

## Proof map

The solver receives only the surviving public point. It samples the independent
companion key itself, gives that scalar to the adversary, simulates signing
with uniform full-field surviving responses, and programs only fresh combiner
cells. Identity reconstruction, an old surviving inner input, or a programming
failure sets sticky `badSim`. Selection rejects that flag, collision and late
flags, signed messages, and all combiner origins except fresh adversarial misses.

The selected focused occurrence is an actual fresh unprogrammed adversary
combiner miss. `FocusBridge`, `SecondFocus`, `SecondTrace`, `SelectedWitness`
and `SecondSafety` connect its ordinal, provenance and byte transcript to the
actual primitive query path and prove `PathCfReachable`. `SecondForkExtraction`
uses the shared prefix, the fixing lemma and checked branch safety to prove
extraction on every actual successful contextual fork. P-521's injective
residue map turns distinct raw challenges into distinct extraction scalars.
There is no reachability, extraction or bad-event-absence premise in the final
inequality. `SecondProbability` averages keys using the pinned quadratic
integral inequality; it does not assume a whole security bound.

T1 is assembled from the following checked components:

- `FullDomination`: full-simulator off-failure submeasures are dominated by a
  normalized nonzero-nonce game, then by the honest hoisted-challenge hybrid.
  The zero-nonce atom has zero off-failure mass. Adaptive domination gives
  honest success ≤ full raw success or full `badSim`.
- `HonestROM`, `HonestSignProjection`, `LoggedGame`, `AcceptedGame`: move the
  independent ghost challenge past the nonce/inner-query prefix; use the
  cached challenge for both responses on hits; erase trace/provenance to the
  accepted lazy ROM; and identify the complete signing query log after
  filtering invalid messages. Invalid messages cannot pass Verify. Key
  draws commute and the direct companion sampler is proved uniform.
- `FailureStats`, `FailureAccumulation`: the full adaptive simulator has
  `Pr[badSim] ≤ Q_S(1/n₂ + q₂/(n₂−1) + q_c/M)`. The `1/n₂` local TV charge is
  paid here once. `Freshness` bounds old surviving-inner inputs and full
  combiner-cache keys; `CombineAccounting` proves the latter budget separately
  from the deduplicated digest-target list.
- `Accumulation`: full adaptive collision probability is at most
  `q₂(q₂−1)/(2M)` and late-first-preimage probability at most `q₂q_c/M`,
  including Sign and final Verify. Cached inner evaluations draw no new
  collision opportunity. Bounds precede selection and fork conditioning.
- `SigningOrigin`, `SigningExclusion`: every signing-origin combiner cell
  records a valid signed message and an actual surviving-inner evaluation.
  Outside inner collisions, a verified forgery using that cell has the same
  message, contradicting freshness.
- `VerificationOrigin`, `VerificationGuess`: no verifier-origin cell exists
  before final Verify. After the two verifier inner queries, a fresh combiner
  challenge guesses the previously fixed signature challenge with probability
  at most `1/M`.
- `SelectionComplete`, `RawGame`, `SelectionBound`: a full raw win outside
  the three flags is selected or belongs to that single verifier-guess event.
  The union bound and the actual slot-completeness theorem yield T1.

`SecondNonzero`, `NonzeroGame` and `NonzeroSupport` also prove complete-state
nonzero-sampling TV bounds and joint-state support inclusion. These auxiliary
results are retained, but their global `Q_S/n₂` TV bound is not added to T1:
that would pay the sampling loss twice.

## Replay schedule and implementation differences

The agreed schedule is contextual replay: retain the prefix before the chosen
focus; resample the focused challenge and every random primitive in the suffix,
including inner misses and adversary/signing coins. Both completions have the
same unconditioned continuation law. The Reference lane recorded agreement
in STATUS. Unit-valued nonfocus spy queries expose trace events to the cursor
and erase to `pure ()`, with no probability loss.

The implementation continues the finite adversary after setting a sticky
failure flag, then fails closed in selection. The written simulator halts.
All bounds are proved for the actual continuing implementation, including its
post-failure queries. Its selected success agrees with halting on failure.
It evaluates the companion inner query before the surviving one; the proofs
use the actual order and independence rather than assuming an order swap.

## Query and efficiency account

`SecondBudget.solver_budget`, also included in `theorem_A₂_with_budget`, proves
that the actual solver makes at most `2(7N+6)` bounded integer draws when the
adversary has total primitive-query budget N. N includes adversary private
randomness queries. It counts failed branches. One source run uses at most seven
primitives per adversary query, one companion-key draw and at most five final
Verify primitives. The conservative source budget includes deterministic spies;
interpreting those spies consumes no integer draw.

The reduction uses direct `Fin(n₁−1)` draws for its companion secret and nonce.
The surviving full-response sampler uses ZMod's direct FinEnum equivalence;
Challenge uses the checked fixed-width integer equivalence. The nonzero samplers
that enumerate a mathematical finite subtype occur only in proof games.

Tables are finite persistent update histories, with linear lookup and linear
value/target scans. Each trace append is linear in the current trace length.
There are O(N+1) entries/events per source path, so this representation gives
polynomial, potentially quadratic cumulative bookkeeping with byte-comparison
cost included. It differs from the prose ordered-map `O(Q log q)` account.

The pinned cursor executes a first path, walks that path to locate the chosen
occurrence, and samples one suffix completion. `withPath`, `output`, `locateAt?`
and occurrence completion recurse on the realized path; they do not enumerate
all oracle answers. The classifier/returned-output projections traverse paths
again and may recompute pure continuations. Thus the checked `2(7N+6)` draw bound
is not a claim that all deterministic work is exactly two source executions.
These finitely many path traversals, table scans and trace operations give a
polynomial source-level account assuming efficient group/scalar operations,
equality and encoding, plus polynomial adversary time and byte-length bounds.
The final extraction uses one field inverse, scalar arithmetic and the already
obtained responses. No bit-time or machine-cost theorem is asserted.

## Hypotheses and claim limits

The accepted Stage 7.1 suite and full core adapter are unchanged: the actual
SPEC residue maps, nested byte transcript, length domain, identity rejection,
and 130-byte signature codec are used. The parameterized A₂ theorems take two `Fact` arguments for real-order
primality. The certified positive-query, zero-query and budget corollaries supply
both from kernel-checked Lucas certificates. [Certified A₂ corollaries](DualCurveSecurity/SecondCorollariesCertified.lean). Groups, modules, cyclic generator actions and
injective fixed-width encodings of nonidentity points remain abstract.
Independent nonzero honest key generation is retained. The model has three
independent tagged-role random oracles and classical access.

This proves an ordinary DL reduction for L₁ with P-521 surviving. It does not
prove concrete curve correctness, SHA-256 independence, production randomness,
constant-time execution, concrete security bits, quantum security, K/B-game
security, SUF-CMA or A₁. No core change was needed.

## Review and validation

Intermediate skeptical Codex architecture and T1 plan reviews approved the
route. Final skeptical Codex implementation review: **APPROVED**, 2026-12-10, one
substantive final round, session `01a26144-3fa0-7810-9642-bdf65a9bf0c7`. The reviewer
read the actual source, pinned interfaces, report and saved security-build
evidence; it ran no builds/tests and made no edits. It found no material
correctness, model-correspondence or trust issue, specifically accepting the
accepted L₁ adapter, one sampling charge, origin exclusions, ENNReal conversion,
zero-query case, and distinction between checked draw cost and conditional
polynomial bookkeeping. Its approval was subject to recording integration
checks (all pass below) and Reference’s T1/top-level correspondence review
(still requested in STATUS). See [REVIEW72.md](REVIEW72.md).

Validation at baseline `afd9e79` with the uncommitted A₂ sources, one heavy build
at a time:

| Command / working directory | Result |
|---|---|
| `LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks` / `security/` | PASS, 8,131 Lake jobs including cached targets; 12.41 s wall; maximum process RSS 4,019,704 KiB |
| `LEAN_NUM_THREADS=8 lake build` / repository root | PASS, 6,408 jobs including cached targets; 1.89 s wall; maximum process RSS 916,272 KiB |
| `python3 -I -m unittest discover -s reference -p 'test_*.py'` / root | PASS, 48 tests, 6.915 s |
| `python3 -I reference/gen_vectors.py --check` / root | PASS |
| `python3 -I Proof/import_vectors.py --check` / root | PASS, independent JSON transcription matches |
| `python3 -I .github/scripts/check_lean_sources.py` / root | PASS, 33 tracked Lean files |
| `python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'` / root | PASS, 4 scanner tests |
| Filesystem application of that scanner's `code_only` mask and forbidden-token rule | PASS, all 93 project Lean files, including the 60 untracked new modules |
| `git diff --check` | PASS |

The security build cache occupies **8,082,868,062 bytes** (about 7.53 GiB),
including pinned dependencies and artifacts; the core `.lake/` occupies
7,393,521,945 bytes. Both successful builds were wrapped with GNU time (`-v`), directing measurement output to local untracked logs. Timings/RSS describe the successful
integration builds, not total development effort or total concurrent-process
memory. The audit covers **1,672 roots and 41,214 type/value dependencies**.
Its exact axiom union is `{propext, Classical.choice, Quot.sound}`. All headline
A₂, T1, key/log adapter and budget declarations pass explicit axiom checks.
The complete inventory remains **90 runtime attributes: 64 extern and 26
implemented-by**, unchanged from the previous A₂ checkpoint. The three additions
relative to accepted Stage 7.1 are generated constructor dispatch for local
Origin, Spy and Table types. See [RUNTIME-AUDIT-72.md](RUNTIME-AUDIT-72.md).

Kernel-checked theorems and the 48 runtime reference tests are separate evidence.
Build outputs and detailed tool logs remain ignored/untracked outside the report;
no manifest/toolchain revision, core Lean source or other lane's source was changed.
No commit, push or staging was performed.

**Handoff: stopped for the parent before A₁.** The parent should integrate the
new security files, these validation results and the unchanged suite hypotheses
into the maintained results/assumption reports. Reference’s outstanding
correspondence review remains visible in STATUS. No commit or push was made.
