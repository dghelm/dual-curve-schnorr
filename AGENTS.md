# Agent instructions: dual-curve-schnorr

Experimental Lean formalization of the shared-challenge secp256k1/P-521 Schnorr construction from [Delving Bitcoin #3493](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493). Read [README.md](README.md), [SPEC.md](SPEC.md), [RESULTS.md](RESULTS.md), [ASSUMPTIONS.md](ASSUMPTIONS.md) and the [charter](docs/charter.md) before working. [CONTRIBUTING.md](CONTRIBUTING.md) is the canonical contribution process.

The current maintainer workflow is in [docs/maintainers.md](docs/maintainers.md).

## Self-contained repository

Keep the repository self-contained. Do not link to, import or depend on files outside it. Copy needed material into `sources/` verbatim, only under terms permitting redistribution, and record it in [sources/MANIFEST.md](sources/MANIFEST.md) with the original URL, retrieval date, revision and SHA-256. Otherwise, link to the original public URL. Do not commit absolute local paths. Files under `sources/` retain their own terms and are kept byte-exact (`.gitattributes` disables line-ending conversion there).

## Research standards

- Prefer primary sources. Distinguish implemented behavior, source/author claims, independent reproduction and inference.
- Keep supplied sources verbatim. Corrections and normalizations go in SPEC.md, labelled.
- A signer/verifier round trip is an interoperability check, not a security result. Meaningful evidence includes an independent implementation, known answers and expected rejections.
- Runtime tests and kernel-checked theorems are different evidence. Report them separately.
- If a result disagrees with a published claim, keep the exact versions and inputs needed to reproduce both outcomes.

## Proof hygiene

No `sorry`, `admit`, unchecked declarations, `native_decide` standing in for a proof, or security axioms (for example an assumed `hash_is_secure`). Named hypotheses are allowed when their content is explicit and narrower than the conclusion. Inventory them in [ASSUMPTIONS.md](ASSUMPTIONS.md). Never claim production nonce generation, constant-time behavior, concrete curve correctness, bit security or quantum security from abstract-group proofs.

## Data and builds

- No real keys, wallet material, credentials or runtime-generated secrets. Test keys and nonces are small fixed fixtures.
- Keep `.lake/`, build outputs and logs out of version control.
- The build machine is shared. Build only this project, with at most 8 jobs (`LEAN_NUM_THREADS=8`), and run one heavy job at a time. Do not mutate other projects' toolchains or caches.
- Before reporting completion, run `lake build` and the reference tests, and record exact commands and revisions in RESULTS.md. If file ownership prevents updating that report, include the commands, revisions and outcomes in the PR for the report's maintainer to integrate.

## Version control

Do not change the remote or the repository's visibility. Every change goes through a pull request from a topic branch; do not push directly to `main`. Each PR is reviewed automatically, and review findings are addressed before merge. PRs are **squash-merged** by a maintainer. Coding agents may open PRs within their authorization but do not merge them.

Work in your own `git worktree` on your own branch, never in a shared main checkout. Respect assigned file ownership and keep one change per PR. PR descriptions state the proof and test status of what they change, and disclose AI assistance. Follow CONTRIBUTING.md for the spec-change, source-addition and validation procedures.
