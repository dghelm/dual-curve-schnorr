# VFLAT L/K reductions

The four EUF-CMA reductions for the real tagged VFLAT suite are kernel-checked:
`First.theorem_A₁`, `Second.theorem_A₂` (leaked companion), and
`First.theorem_B₁`, `Second.theorem_B₂` (attacker-chosen companion).
Namespaces are under `DualCurveSecurity.Flat.Reduction`. They concern the actual
Phase-1 `Flat.leakedExperiment` and `Flat.companionExperiment` in the single
lazy random oracle, and target ordinary surviving-group DL.

For `qa` adversary hash requests, `qs` signing requests, and `M = 2^256`,

```
q_f = qa + qs + 1
δ_flat,i = qs (1/n_i + q_f/(n_i-1)) + 1/M
a = (ε - δ_flat,i)_+
a (a/(qb+1) - μ_i/M)_+ ≤ Pr[DL_i solver succeeds]
μ_1 = 2, μ_2 = 1.
```

The hypotheses bound `Flat.hashQuery` and `Flat.signQuery` structurally for
every public key and supplied companion scalar, with `qa ≤ qb+1`. Focused
fresh adversary misses are bounded by all adversary hash requests. Positive-query
corollaries use `qb = qa-1`; zero-query corollaries give `ε ≤ δ_flat,i(0,qs)`.
Each direction includes eight `_certified` headline/query/zero/budget forms,
instantiated with the existing kernel-checked `OrderPrimality` certificates.
Abstract cyclic-group, faithful scalar-action and injective encoding assumptions
remain in the `Suite`; there is no hash-security or extraction assumption.

The `_with_budget` forms bound primitive random draws by `2(4N+3)` when `N`
bounds all adversary requests, including private randomness. This upper bound
counts administrative spy requests conservatively; spies consume no random
entropy. Running time remains argued, not a kernel-checked time bound.

## Why the flat loss has no additional terms

Sign checks the domain before any draws/program, samples the challenge and full
response, aborts on an identity reconstructed surviving nonce, draws an honest
nonzero companion nonce, and programs exactly one flat input. Reparameterizing
the full response by a nonzero nonce costs `1/n_i`. For each fixed challenge and
companion nonce, the full flat address is injective in the surviving nonzero
nonce; an occupied address costs `definitions/(n_i-1)`. Adaptive accumulation
uses the proved monotone cap `q_f`, including programs and the final Verify.
It does not condition a uniformity claim on successful signing.

The honest-session projection preserves the joint single-ROM cache, all actual
signing byte replies (including `none`), and the one final verification. The
whole-state comparison bounds honest success by simulated success or `badSim`;
it does not charge the identity atom a second time.

Clean classification precedes any freshness predicate. A signing-origin cell
recovers both honest keys and exact returned byte-pair log membership through
`Recorded.signing_cell_replay` and `Flat.canonical_bytes_at_input`. This excludes
both K win branches in one event inclusion. An adversary-origin cell is selected;
a Verify-first cell costs one raw challenge atom `1/M`. `NoInner` is a proved
invariant, not a bad event. This witness is also available to Astra's SUF work.

The typed shared occurrence fixes the complete spy-marked flat input directly.
`flatInput_injective` fixes the surviving commitment and key, without a fixing
lemma, hash injectivity, inner collision, late preimage, programming-conflict
`q_f/M`, or companion collision term. Secp256k1 retains the distinct-residue
filter and penalty `2/M`; P-521 uses the raw fork penalty `1/M`. Concrete
`PathCfReachable` and extraction obligations are discharged in both directions.

`Source.Reduction.State` and replay bookkeeping are reused administratively.
Its inherited collision/late fields are inert and absent from selection and
security hypotheses/losses; its nested signing registry is unused. No nested
input projection fixes a flat commitment.

## Scope and review

This proves the §9 real tagged VFLAT L/K claims with the written exact loss.
No §9 claim failed. VFLATSRC, toy-width transfers, C and SUF are outside this
PR's claims; Astra owns C/SUF. No concrete curve implementation correctness,
production nonce generation, constant-time execution, bit security or quantum
security claim follows.

Reference correspondence: AGREE on the plan, T2+T3/resources, intermediate T1,
and the full L/K headlines and all certified corollaries. The initial statement
that building `Certified.lean` checked the headline certificates was wrong:
that file contained only `solver_bound_certified`. `TheoremCertified.lean` now
contains all eight headline/corollary instantiations per direction, `All` imports
them, and the complete build and `Checks` audit pass. The gap was found by the
full audit and Reference review before submission.

Skeptical Codex plan, T2+T3 and final implementation review: APPROVED. The final
read-only review found no substantive actionable issue in the complete L/K tree
and integration.

## Validation

Base: `cc8c789` (merged Flat definitions); reviewed source/fork/resource slice:
`1362a6f`. The PR records the final reviewed topic revision. The Lean toolchain
and dependency manifests are unchanged; VCVio stays pinned at
`f1e63c780de398fb62206dd5890f27e1ad64e0e6`.
All Lean builds use `LEAN_NUM_THREADS=8` and the shared heavy-build lock.

Commands from the repository root, with `cd security` as indicated:

```
lake build
(cd security && lake build DualCurveSecurity.Flat.Reduction.All DualCurveSecurity.Flat.Reduction.Checks)
(cd security && lake build DualCurveSecurity SecurityChecks)
python3 -I .github/scripts/check_lean_sources.py
python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'
python3 -I -m unittest discover -s reference -p 'test_*.py'
python3 -I reference/gen_vectors.py --check
python3 -I Proof/import_vectors.py --check
```

Core build: pass, 6,408 jobs, 2.40 s cached validation. Security plus central
checks: pass, 9,093 jobs, 11.71 s cached validation. These are final validation
wall times, not a cold build or total development time. Reference: 92 tests pass
(18.284 s). Source-scan unit tests: 4 pass. Both vector checks pass. Newly added
Lean files were staged before the source scan: pass, 540 project Lean files.

The flat and central type-and-value closure audits cover 5,628 project/replay
roots and 46,181 dependencies. Only `propext`, `Classical.choice`, and `Quot.sound`
are reachable axioms. All 93 `implemented_by`/`extern` entries match the reviewed
T2+T3 inventory exactly (no added or removed runtime overrides). The explicit
headline, certified, failure, accepted-game, extraction, reachability and budget
axiom prints pass. No forbidden proof placeholder or unchecked computation is
introduced.

Disk after validation: security cache 9.1 GiB, root cache 236 MiB. Existing caches
were moved from the old merged worktree, not independently downloaded into a
second copy. No build output, logs or external local source is tracked.
RESULTS/README/ASSUMPTIONS are reserved for the parent and were not edited.

AI assistance: implementation and review used OpenAI Codex; Reference lane
review supplied independent statement/model correspondence.
