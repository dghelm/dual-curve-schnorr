# VSRC Phase 2: ordinary L/K reductions

The actual frozen VSRC EUF L and K games reduce to ordinary nonzero-instance
DL in either surviving group. The full T1 + T2 + T3 chain is kernel-checked;
there is no assumed extraction, replay reachability or game-hop premise.
All new implementation files are under `Source/Reduction/`. The parent-authorized
umbrella and central audit imports integrate them into the default security build.
Phase 1 definitions, core Lean and other lanes' implementation files are unchanged.

## Statements and loss

For i = 1 (secp256k1) or 2 (P-521), let M = 2^256,
q_h = qa + 3qs + 3, and

```
delta_i = qs(1/n_i + q_h/(n_i-1) + q_h/M)
          + q_h(q_h-1)/(2M) + 1/M,
a = (epsilon - delta_i)_+.
```

`First/Second.Theorem.theorem_B₁/B₂` prove
`a(a/(qb+1) - mu_i/M)_+ <= Pr[ordinary DL_i solver wins]`,
where epsilon is the actual `Source.companionExperiment` advantage,
mu_1 = 2 and mu_2 = 1. `First/Second.Leaked.theorem_A₁/A₂` prove the same
bound for the actual `Source.leakedExperiment`, by outputting the honest
companion in the K adversary. Their explicit solver is `leakedSolver`.

The structural hypotheses are hashQuery <= qa and signQuery <= qs for every
public-key/leak input, plus qa <= qb+1. qa counts ALL adversarial hash requests,
conservatively covering focused fresh 64-byte misses. Every programmed cell
counts in q_h. `_queries` takes qb = qa-1 for qa > 0; `_zero_queries` gives
epsilon <= delta_i at qa = 0. Each of these statements and `_with_budget`
has a `_certified` form in `First/Second.TheoremCertified`, discharging scalar
primality using `OrderPrimality` rather than a caller-supplied Fact instance.

`Budget.solver_budget` and `_with_budget` give the conservative upper bound
2(8N+7) on primitive integer draws, where N bounds all adversary requests,
including its randomness requests. The source/replay count includes Unit-valued
spy events, so this is an upper bound rather than an exact entropy count.
Running time remains argued; no concrete wall-clock complexity is proved.

## Why transfer works

There is ONE persistent byte-addressed random-oracle table shared by every
caller and role. Only fresh adversarial 64-byte misses focus. Inner calls,
including Sign's and final Verify's, use the same table and sample privately
on a miss. Sign programs a fresh combiner cell. Final Verify's combiner miss
is private. The actual signing log retains every returned byte envelope,
including none.

The analytical non64 projection is not a separate oracle. A single combined
Coll-or-Late birthday telescope bounds prior non64 answers plus prior surviving
64-byte fields by the number of earlier trace events. This absorbs both inner
roles, companion collisions and late preimages into ONE q_h(q_h-1)/(2M) term.
It sharpens the earlier separate late and K companion terms. No second
companion-collision term is silently discarded.

The signing-origin classification precedes freshness. Without a collision,
a programmed combiner hit fixes both inner inputs, keys, commitments and the
actual canonical returned bytes. A changed-key or fresh-message K win is then
impossible. Other wins either select or use the VerifierCell exit, charged
1/M. The changed-key/fresh-message cases combine in one inclusion, without
a branch-split loss. Both fork outputs need only the same surviving key and
commitment; the keyless combiner does not fix their companion keys.

The simulator's pre-drawn raw challenge stays arbitrary in the local conflict
bound. Reparameterizing the full response by a nonzero nonce gives an honest
signer off badSim. The identity atom is charged once, inside the signing-failure
bound, rather than again as a game-hop TV loss. A monotone terminal definition
cap accumulates adaptive signing failures without conditioning on success.
The honest signer projects to the actual single-ROM signer and exact reply log;
First's H2/H1 reorder uses lazy-oracle commutation on joint replies AND cache.

This is the real-width suite (33/67-byte point encodings). Both valid inner
inputs are non64 and differ within a signature; no final-inner +2/M term is
needed. This does not assert the same omission for a toy-width suite. The
existing abstract group/faithfulness, bijective scalar-to-point maps and
injective point-encoding parameters
remain explicit. Concrete SEC1 decoding, concrete curve correctness, bit or
quantum security, constant-time execution and production nonce generation
remain outside these theorems. C and SUF are Astra's separate scope.

## Review and validation

Reference correspondence: AGREE on definitions, T2+T3, combined birthday
accounting, honest-game adapter, signing failures, full K headlines, L restriction,
query/resource corollaries and all certified forms. Skeptical Codex review:
APPROVED on the plan, T2+T3, T1 foundations, full K theorem chain and final
L/certified/query-resource corollaries and integration.

Validation used the reviewed working tree over local `9e97f3d`, based on
`6b5b4a1` (Phase 1 definitions plus Astra's merged forwarding/canonical helpers),
Lean 4.36.0 and the unchanged pinned security manifest. VCVio remains pinned at
f1e63c780de398fb62206dd5890f27e1ad64e0e6. Builds used LEAN_NUM_THREADS=8 and
the shared heavy-build lock. The PR records the final rebased revision.

Commands and recorded results:

- Root: `LEAN_NUM_THREADS=8 lake build`: PASS, 6408 jobs, 1.00 s wall time,
  maximum RSS 914756 KiB (cached incremental validation).
- Security: `LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks
  DualCurveSecurity.Source.Reduction.All DualCurveSecurity.Source.Reduction.Checks`:
  PASS, 8875 jobs, 7.57 s wall time, maximum RSS 4110164 KiB (incremental).
- `python3 -I .github/scripts/check_lean_sources.py`: PASS, 431 Lean files.
- `python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'`: PASS,
  4 tests.
- `python3 -I -m unittest discover -s reference -p 'test_*.py'`: PASS,
  81 tests at the validation base; final rebase checks are recorded in the PR.
- `python3 -I reference/gen_vectors.py --check` and
  `python3 -I Proof/import_vectors.py --check`: PASS.
- `git diff --check`: PASS.

The expanded `Source.Reduction.Checks` audit traverses types AND values of
4706 roots and 45158 dependencies, including all loaded project declarations,
Schnorr.signature_euf_cma and the replay modules. Only propext,
Classical.choice and Quot.sound occur. All headline/certified/failure/game-hop
roots also have explicit axiom prints. No sorry, admit, new axiom or native
proof shortcut is present. The 93 inventoried runtime attributes are unchanged
from the T2+T3 audit; project overrides are generated constructor-index
implementations, not proof replacements. Runtime overrides do not establish
executable correctness. Disk after validation: security/.lake 8.9 GiB,
root .lake 236 MiB. Build outputs and logs remain untracked.

The parent authorized the shared integration imports before merge:
`DualCurveSecurity.lean` publicly imports `Source.Reduction.All`, and central
`AxiomsCheck.lean` imports `Source.Reduction.Checks`. Thus the default
`lake build DualCurveSecurity SecurityChecks` builds the new tree and runs its
expanded audit. The default scoped build passed after this integration: 8875
jobs, 12.91 s wall time, maximum RSS 4112688 KiB. Central AxiomsCheck
reports the same 4706 roots, 45158 dependencies, standard axioms only and
93 runtime attributes. The parent retains RESULTS/README/ASSUMPTIONS updates; those
files are untouched here. The PR records the scoped post-integration rerun.
