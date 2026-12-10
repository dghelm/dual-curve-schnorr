# Agent instructions: dual-curve-schnorr

Experimental Lean formalization of the shared-challenge secp256k1/P-521 Schnorr construction from Delving Bitcoin #3493 ([captured post](sources/delving-3493/post.md)). Read [README.md](README.md), [LANES.md](LANES.md), [SPEC.md](SPEC.md) and the [charter](docs/charter.md) before working.

## Self-contained repository

This directory is intended to become a standalone repository. Do not link to, import or depend on files outside it. Copy needed material into `sources/` verbatim and record it in [sources/MANIFEST.md](sources/MANIFEST.md) with the original URL, retrieval date, revision and SHA-256. Otherwise, link to the original public URL. Do not commit absolute local paths.

The repository is private research. Do not publish it, create a public remote, push, open PRs, post, contact the source author or quote provisional findings externally without explicit user authorization.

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
- The build machine is shared. Build only this project, with at most 8 jobs, and run one heavy job at a time. Do not mutate other projects' toolchains or caches.
- Before reporting completion, run `lake build` and the reference tests, and record exact commands and revisions in RESULTS.md.

## Version control

Git repository (`main`), remote `origin` = `github.com/dghelm/dual-curve-schnorr`. Do not change the remote or the repository's visibility.

**Now (private, pre-publication).** Lane agents do not commit, push, branch, stash or rewrite history in the main checkout. The parent session commits reviewed results and pushes them to `main`.

**After the repository is made public** (user decision, 2026-12-10), nobody pushes to `main` directly:

- Every change goes through a pull request from a topic branch. Each PR is reviewed automatically, and the review findings are addressed before merge. PRs are **squash-merged**.
- Agents each work in their own `git worktree` on their own branch, never in the shared main checkout. Lane file ownership (LANES.md) still applies, and one PR should normally stay within one lane's files.
- The parent session merges after review. Agents open PRs but do not merge them.
- PR descriptions state the proof and test status of what they change, and disclose AI assistance. Files under `sources/` are kept byte-exact (`.gitattributes` disables line-ending conversion there).
