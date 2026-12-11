# Stage 7.2 Theorem A₁

The complete accepted-game A₁ bound is kernel-checked. Reference reviewed both
T2+T3 and the complete T1/top-level correspondence and **AGREES**. Final skeptical
Codex implementation review is **APPROVED**, with no blockers or required changes.
See [REVIEW-A1.md](REVIEW-A1.md). B/C and SUF games are outside this change.

Baseline: `86bffb6` (accepted A₂, PR #10), SPEC v0.1. Work is isolated on
`proof/theorem-a1`; only `security/` changes. Status and requests belong in the
PR description under the current workflow; LANES and the main checkout are
unchanged by this lane.

Pins remain Lean `v4.36.0`, VCVio
`f1e63c780de398fb62206dd5890f27e1ad64e0e6`, and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Neither manifest nor toolchain changed.

## Checked statement

Let ε be `Suite.advantage (P.leakedExperiment .first adv)`, exactly the accepted
L₂ game: the P-521 secret is leaked and secp256k1 survives. With structural
adversary-query bounds `qa₁`, `qaC`, `qs`, define

```text
M = 2^256,
q₁ = qa₁ + qs + 1,
q_c = qaC + qs + 1,
δ₁ = qs(1/n₁ + q₁/(n₁−1) + q_c/M)
     + q₁(q₁−1)/(2M) + q₁ q_c/M + 1/M.
```

[Theorem](DualCurveSecurity/First/Theorem.lean) proves T1,
`ε ≤ sourceAcceptance P adv qb + δ₁`, assuming `qaC ≤ qb+1`.
[Probability](DualCurveSecurity/First/Probability.lean) proves T2+T3:

```text
acc(acc/(qb+1) − 2/M) ≤ Pr[P.dlExperiment .first (solver P adv qb) = true],
acc = sourceAcceptance P adv qb.
```

[Corollaries](DualCurveSecurity/First/Corollaries.lean) combines them. For
`qaC>0`, choose `qb=qaC−1`, let `a=ε−δ₁`, and obtain

```text
a(a/qaC − 2/M) ≤ Pr[P.dlExperiment .first (solver P adv (qaC−1)) = true].
```

Both subtractions use ENNReal truncated subtraction. For `qaC=0`, the separate
`theorem_A₁_zero_queries` proves `ε≤δ₁` with no division by zero.
`theorem_A₁_with_budget` pairs the same explicit solver with the checked bound
`2(7N+6)` on its bounded integer draws, including failed replay branches, for
an adversary total primitive-query bound N. N includes adversary private draws.

The terms and conventions match security-proof §4 and its anticipated A₁
statement exactly. There is **no H₂ term or H₂-specific query-bound premise**.
No companion-group hardness assumption or companion-DL oracle occurs. This is
ordinary surviving DL, with the accepted nonzero-instance distribution.

## Implementation and proof differences from A₂

The new [First](DualCurveSecurity/First/) modules use `FirstManaged` and
`FirstReduction` namespaces. They preserve the accepted A₂ implementation.
Shared code includes the finite table and state representation, origins, spy
and primitive service types, generic result types, generic sampling/TV/fixing
lemmas, primitive interpretation, and the accepted ROM and signing-log adapter.
Direction-specific operations and structural proofs are separate; no swapped
Suite, codec, key order or alternative game is substituted for SPEC.

- The solver receives `Y₁`, samples/leaks an independent `x₂`, and uses public
  keys `(Y₁,x₂G₂)`. Simulated signing draws uniform raw `e` and full-field `s₁`,
  reconstructs `R₁=s₁G₁−reduce₁(e)Y₁`, and aborts on identity or freshness failure.
  Component 2 is honest. Responses serialize as canonical `s₁ || s₂ || e`.
  `Suite.combineForFirst` and `envelopeForFirst` expose companion-first internal
  arguments while their definitions retain physical SPEC ordering.
- [ManagedOracle](DualCurveSecurity/First/ManagedOracle.lean) records H₁ only.
  `firstField b = (b.drop 100).take 32`, including malformed arbitrary combiner
  inputs. [VerificationWitness](DualCurveSecurity/First/VerificationWitness.lean)
  proves that this yields the H₁ digest on valid keys. Plain `drop 100` is not
  used. [Freshness](DualCurveSecurity/First/Freshness.lean) proves injectivity
  in the middle H₁ field with fixed H₂ suffix, by two list cancellations.
- [Fork](DualCurveSecurity/First/Fork.lean) uses the merged
  `le_prEvent_secp256k1_residueFork`. The rich witness is filtered by distinct
  `reduce₁` values before erasure to two source outputs. The actual
  `main_pathCfReachable` is proved in [Focus](DualCurveSecurity/First/Focus.lean).
  [ForkExtraction](DualCurveSecurity/First/ForkExtraction.lean) ties selected
  signature challenges to focused answers and divides only by a proved nonzero
  residue difference. Raw challenge inequality alone is never used as a
  substitute. No reachability, extraction or no-bad-event premise remains in
  the headline bound.
- The simulated/hybrid signer evaluates companion H₂ before target H₁.
  [InnerCommute](DualCurveSecurity/First/InnerCommute.lean) proves the two
  fixed-input lazy inner handlers commute in **joint replies and full managed
  state after primitive interpretation**. H₂ changes no target trace, flags or
  combiner targets. Primitive logs are not identified. The accepted signer and
  verifier retain their original H₁→H₂→H_c order; the reorder is discharged in
  [HonestSignProjection](DualCurveSecurity/First/HonestSignProjection.lean).
- [AcceptedGame](DualCurveSecurity/First/AcceptedGame.lean) and
  [Theorem](DualCurveSecurity/First/Theorem.lean) prove accepted-ROM/log/key
  correspondence, reusing the unchanged generic valid-message signing-log
  projection. Accepted key generation already draws target `x₁` before
  companion `x₂`; only the companion sampler is replaced by its proved direct
  implementation. Invalid-message logging cannot create a verified forgery.
- Full-to-honest off-failure submeasure domination is retained. The one local
  `1/n₁` nonzero-sampling loss is paid inside full signing-failure accumulation,
  once. No global TV charge is added. All local sampling statements fix raw e;
  none assumes `reduce₁(e)` is uniform.
- The complete adaptive full-simulator bounds are checked in
  [FailureAccumulation](DualCurveSecurity/First/FailureAccumulation.lean) and
  [Accumulation](DualCurveSecurity/First/Accumulation.lean): signing failure
  `qs(1/n₁+q₁/(n₁−1)+q_c/M)`, collisions `q₁(q₁−1)/(2M)`, and late preimages
  `q₁q_c/M`. Full combiner keys are bounded separately from deduplicated digest
  targets. These are unconditioned whole-run bounds, including final Verify.
- Signing-origin cells imply nonfreshness outside H₁ collisions. No verifier
  origin exists before final Verify; a fresh final combiner miss costs one
  `1/M`. Selector completeness and the zero-query case account for every
  remaining raw win. There is no post-fork success-conditioning loss estimate.

## Replay, efficiency and hypotheses

The agreed contextual replay schedule is unchanged: keep the prefix before the
chosen fresh unprogrammed adversarial H_c miss, then resample that challenge
and every private/inner/adversary/signing random primitive in the suffix.
The companion key is sampled before every possible focus and remains in the
shared prefix. Deterministic Unit spies expose trace events without adding
random draws. The residue filter and output map introduce no oracle query.

The checked cost statement is an integer-draw count, **not a bit-time theorem**.
The same direct bounded integer samplers, linear persistent-table lookups,
value/target scans and linear trace append as A₂ are used. Realized-path cursor
traversals and pure continuations may be repeated by replay/classification;
no all-answer enumeration occurs, and deterministic work is not claimed to be
exactly two source runs. The filter adds two residue computations/comparison;
extraction adds scalar arithmetic and one inverse. A polynomial source-level
account is argued under efficient group/scalar operations, equality, encoding,
and polynomial adversary time and input/query-parameter lengths. As in A₂,
this differs from a prose ordered-map `O(Q log q)` implementation.

The actual source continues after sticky simulation failure and disables
selection, rather than halting immediately. Bounds cover this actual behavior.
The parameterized A₁ theorems accept two primality facts for the real scalar
orders. The certified positive-query, zero-query and budget corollaries supply
both from kernel-checked Lucas certificates. [Certified A₁ corollaries](DualCurveSecurity/FirstCorollariesCertified.lean).

The suite uses abstract groups and modules with decidable equality, faithful and
bijective generator actions, injective fixed-width nonidentity encodings, honest
independent nonzero keys, and three independent classical random-oracle roles. There are no new security axioms. This does not prove concrete curve
correctness, SHA-256 independence, RNG security, constant time, concrete bit
security, quantum security, B/C-game security or SUF-CMA.

## Reviews and validation

Architecture review: skeptical Codex **APPROVED**, choosing isolated A₁ modules
with selective sharing rather than refactoring A₂ or swapping its Suite. Session
`01a26144-3fa0-7810-9642-bdf65a9bf0c7`, 2026-12-10. Final implementation review
is **APPROVED** in the same session; [REVIEW-A1.md](REVIEW-A1.md) records the
verdict and inspected scope. Reference explicitly **AGREES** on T2+T3 and the complete T1/top-level
correspondence, including the reorder, exact δ₁, key distribution and slot cases.
It plans the maintained prose/results update after merge; this lane does not
edit Reference or parent-owned reports.

Validation of the candidate based on `86bffb6`, with warnings as errors and one
heavy build at a time:

| Command / directory | Result |
|---|---|
| `LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks` / `security/` | PASS, 8,241 Lake jobs including cached targets; 28.41 s wall; maximum process RSS 4,050,944 KiB |
| `LEAN_NUM_THREADS=8 lake build` / root | PASS, 6,408 jobs including cached targets; 4.29 s wall; maximum process RSS 1,588,404 KiB |
| `python3 -I -m unittest discover -s reference -p 'test_*.py'` / root | PASS, 54 tests, 6.938 s |
| `python3 -I reference/gen_vectors.py --check` / root | PASS |
| `python3 -I Proof/import_vectors.py --check` / root | PASS, independent JSON transcription matches |
| `python3 -I .github/scripts/check_lean_sources.py` / root | PASS, 148 indexed/tracked project Lean files including all new A₁ modules |
| `python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'` / root | PASS, 4 scanner tests |
| `git diff --cached --check` | PASS |

The builds were wrapped with GNU time (`-v`); detailed logs remain untracked.
The security cache occupies **8,222,381,625 bytes** (about 7.66 GiB). The root
cache occupies **222,005,885 bytes**, sharing dependency artifacts within this
worktree. Measurements describe the successful integration runs, not total
development effort or total concurrent-process memory.

The audit covers **2,311 roots and 42,041 type/value dependencies**, with exact
axiom union `{propext, Classical.choice, Quot.sound}`. The **90 runtime attributes
(64 extern, 26 implemented-by) are unchanged from accepted A₂**. See
[RUNTIME-AUDIT-A1.md](RUNTIME-AUDIT-A1.md). Runtime tests and kernel-checked
probability statements are separate evidence.
