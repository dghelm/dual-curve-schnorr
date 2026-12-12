# Contributing

This is an experimental research artifact. Read [README.md](README.md),
[SPEC.md](SPEC.md), [RESULTS.md](RESULTS.md) and
[ASSUMPTIONS.md](ASSUMPTIONS.md) before proposing changes. Unforgeability is kernel-checked only in the classical random-oracle model over abstract prime-order groups; the broken-curve cases are relative to the open assumption O-7. Real-curve security, SHA-256 and production use are out of scope, and nothing here is fit for production use.
Report construction or proof concerns using [SECURITY.md](SECURITY.md).

## License and sources

This project's own code and documentation use the [MIT license](LICENSE),
copyright 2026 the dual-curve-schnorr contributors. Third-party material
remains under its own terms; the project license does not relicense it.

Cite external material with public links in [docs/sources.md](docs/sources.md).
Optional local copies belong in `sources/`, which git ignores; do not add them
to version control. Builds and tests must work without that folder. The
BIP340 CSV used by the reference tests is a tracked fixture at
`reference/data/bip340-test-vectors.csv`, with its origin and licensing terms
documented in docs/sources.md.

Keep the repository self-contained, with no absolute local paths or
dependencies on files outside it. Never add real keys, credentials, wallet
material or runtime-generated secrets. Use small fixed test fixtures.

## Setup and local checks

Install [elan](https://github.com/leanprover/elan) and let the checked-in
`lean-toolchain` select `leanprover/lean4:v4.36.0`. Do not update the toolchain
or dependencies as a side effect of another change. Mathlib and all transitive
revisions are pinned in `lake-manifest.json`; `security/` has its own manifest.

The Python reference uses only the standard library. CI uses Python 3.14.
If `openssl` is on PATH, the reference tests also cross-check curve public
keys with it; that test skips automatically when it is absent. No Python
package installation is needed.

From the repository root, run these checks, matching `.github/workflows/ci.yml`:

```sh
export LEAN_NUM_THREADS=8
lake exe cache get
lake build
python3 -I .github/scripts/check_lean_sources.py
python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'
python3 -I -m unittest discover -s reference -p 'test_*.py'
python3 -I reference/gen_vectors.py --check
python3 -I Proof/import_vectors.py --check
```

`lake build` includes the core library, `Checks` and `Tests`, with warnings as
errors. The source scan covers tracked project Lean files, including
`security/`, and excludes dependencies in `.lake/` and optional local `sources/`.
It is a conservative text check, not a Lean parser or a substitute for the
compiled axiom inventories. Stage newly added Lean files before running it.

For changes to `security/`, core Lean code or either package's build pins,
also run the commands in `.github/workflows/security.yml`:

```sh
cd security
export LEAN_NUM_THREADS=8
lake exe cache get
lake build DualCurveSecurity SecurityChecks
```

The separate **Security proofs** workflow runs for those paths and changes to
its workflow or shared Lean setup action; documentation-only changes outside
those paths skip it. It also supports `workflow_dispatch` on a selected ref
once the workflow is on the default branch. GitHub caches project build
outputs and the extra security dependencies; Mathlib artifacts come from
Mathlib's own cache to keep archives within standard runner disk limits.
The security workspace can use about 8 GB locally. Avoid duplicating that build in extra
worktrees on a shared machine; use CI for validation there. This job is
automatic on matching PRs and pushes to `main`, not manual-only.

Build only this project, use at most eight threads and run one heavy build at
a time on shared machines. Do not mutate other projects' toolchains or caches.
Keep `.lake/`, build outputs and logs out of version control. Record exact
commands, revisions, results and skipped checks in the PR description; update
[RESULTS.md](RESULTS.md) when changing the reported research evidence.

## Proof and specification changes

No `sorry`, `admit`, unchecked declarations, `native_decide` standing in for a
proof, or new axioms are accepted. Named hypotheses must be explicit and
narrower than the conclusion; inventory them in [ASSUMPTIONS.md](ASSUMPTIONS.md).
Keep runtime tests, kernel-checked theorems, written arguments and open claims
distinct. Abstract-group facts do not establish concrete curve correctness,
bit security, quantum security, production nonce generation or constant time.

For a specification change:

1. Propose the change and explain the affected construction, claims and inputs.
2. Obtain review of its effect on both the Lean and independent reference
   implementations before adopting it.
3. Update SPEC and its §10 change log, labeling source normalizations and
   deliberate deviations. Cite the original public sources in docs/sources.md.
4. Update the implementations and regenerate shared vectors with
   `python3 -I reference/gen_vectors.py`.
5. Refresh the Lean transcription with
   `python3 -I Proof/import_vectors.py --write`, then run its `--check` mode
   and all applicable checks above. The reference remains independent of Lean.

When a result differs from a published claim, retain the exact versions and
inputs needed to reproduce both outcomes. A signer/verifier round trip alone
is an interoperability check; add independent known answers and expected
rejections for meaningful evidence.

## Pull requests

Use a topic branch in a separate worktree. Submit one coherent change per PR
against `main`; never push directly to `main`. Use the PR template to describe
the behavior, proof status, assumptions, SPEC/vector changes and exact checks.
Disclose AI assistance plainly, including when no AI was used. Have the diff
reviewed skeptically, address findings and wait for applicable CI to pass.
Maintainers squash-merge reviewed PRs; contributors do not merge their own.
