# Publication prep (charter)

**Status: chartered 2026-12-10. Amended the same day:** third-party sources are no longer tracked. `sources/` is a git-ignored local folder, [docs/sources.md](sources.md) lists the public links, and no hashes are kept. Git history is left as is, and the repository will be published as is. The repository stays private until the user decides to publish. This work makes it ready for outside readers and contributors. It is also the first use of the post-publication workflow in [AGENTS.md](../AGENTS.md): each agent works in its own `git worktree` on its own branch and opens a PR, and the parent reviews and squash-merges.

User decisions:

- **License: MIT** for this project's own code and documentation.
- Implementation goes to Codex agents.
- Nothing is made public, and the upstream author is not contacted, without a further user decision.

## Agents

| Agent | Branch / worktree | Owns |
|---|---|---|
| `dc-infra` (Codex) | `prep/infra` in `../dual-curve-schnorr-worktrees/infra` | `LICENSE`, `.github/`, `CONTRIBUTING.md`, `SECURITY.md` |
| `dc-docs` (Codex) | `prep/public-docs` in `../dual-curve-schnorr-worktrees/public-docs` | `AGENTS.md`, `README.md`, `docs/maintainers.md` (new), `docs/publication-audit.md` (new) |

Neither agent edits Lean sources, `reference/`, `vectors/`, `security/`, `SPEC.md`, `LANES.md`, `RESULTS.md`, `ASSUMPTIONS.md`, or the docs owned by the research lanes. Those lanes keep working in the main checkout in parallel. If a change is needed there, the agent describes it in its PR description.

## dc-infra: license, CI, contribution process

1. **`LICENSE`.** MIT, holder `the dual-curve-schnorr contributors`, year 2026. Do not put any personal name in it. State in README and CONTRIBUTING that files under `sources/` are third-party material under their own terms. The licensing audit of those files is dc-docs's job.
2. **CI** (`.github/workflows/`), on pull requests and on pushes to `main`. Pin every action to a full commit SHA. Use least-privilege `permissions:` and a concurrency group.
   - **core**: install the pinned toolchain (`leanprover/lean-action` or elan), run `lake exe cache get`, then `lake build`. `lake build` already runs `Checks` and `Tests` with warnings as errors.
   - **reference**: Python tests (`python3 -I -m unittest discover -s reference -p 'test_*.py'`), `reference/gen_vectors.py --check` and `Proof/import_vectors.py --check`. Use a Python version the reference supports (check its README and code). Make the optional `openssl` cross-check work if the runner has openssl, and keep it skippable otherwise.
   - **security**: build `security/` (`DualCurveSecurity SecurityChecks`). It is heavy: VCVio and its dependencies, about 8 GB locally. Run it only when `security/**`, the core Lean sources or the manifests change, with caching. If it does not fit a standard runner, make it manual (`workflow_dispatch`) and document that.
   - A source scan step that fails on `sorry`, `admit`, `native_decide` or `axiom` declarations in project Lean files, excluding `.lake/`.
3. **`CONTRIBUTING.md`**, the canonical human process:
   - setup with the pinned toolchain;
   - the exact local checks, matching CI;
   - proof rules: no placeholders or new axioms; named hypotheses go in ASSUMPTIONS.md; runtime tests and theorems are separate evidence;
   - the spec-change process: proposal, review, SPEC §10 change log, vector regeneration, then the Lean transcription check;
   - adding sources: verbatim copy plus a MANIFEST row with URL, date, revision and SHA-256;
   - PR rules: one change per PR, squash merge, proof and test status in the description, AI-assistance disclosure.
4. **`.github/pull_request_template.md`**: summary; proof status (proved, argued, tested, none); assumptions touched; SPEC or vector change; checks run; AI assistance. **Issue templates**: "problem with the construction or a claim" (with fields for variant, game and reproduction), bug, and question.
5. **`SECURITY.md`**: this is research code, not deployed software. Report problems with the construction or with a proof claim publicly, as an issue. Nothing here is fit for production use.

Validation: run the core build and the reference checks locally in the worktree. `lake exe cache get` reuses the shared Mathlib cache. Do **not** build `security/` in the worktree: it would duplicate about 8 GB. CI is validated by its first run on the PR. Watch it with `gh run watch`, then fix and push again. Private-repository Actions minutes are acceptable for this.

## dc-docs: public documentation and the audit

1. **`docs/publication-audit.md`** (do this first, and change nothing in `sources/`). For every file under `sources/`, record its origin, its license or terms of use, and a recommendation: keep verbatim, replace with link plus hash, or ask the rights holder. Expect the SEC 2 and NIST PDFs and the BIP340 vectors to need care. Also inventory every reference to the originating private research context in tracked files: `DogeOS`, `DogeLib`, `pq-research`, "research library", Herdr and agent lane names, internal people or organizations. Include the verbatim charter capture. Give each a recommendation. The parent decides; the agent applies nothing outside its own files.
2. **Split `AGENTS.md`.**
   - The public `AGENTS.md` holds rules for any contributor's coding agent: self-containment, source handling, proof hygiene, evidence standards, build etiquette (scoped builds, capped jobs), the PR workflow, and AI disclosure. It defers to CONTRIBUTING.md for process.
   - It must not describe the project as private, a "parent session", or a particular agent setup.
   - Maintainer-specific coordination (lanes, Herdr agents, the parent's commit role, pre-publication rules) moves to `docs/maintainers.md`. While the repository is private, `AGENTS.md` keeps one short pointer saying the current maintainer workflow is in `docs/maintainers.md`. Running lanes rely on those rules, so nothing operative may be lost in the move.
3. **`README.md` for outside readers.**
   - What the construction is and why it is interesting: smaller hybrid signatures, and the "one curve breaks" goal.
   - A short proved / argued / open table, with links to RESULTS.md and the security docs.
   - How to verify: build and tests.
   - A prominent notice that this is a research artifact, not for production, and not quantum-safe.
   - Credit and a link to the source thread and its author, including the later discussion recorded in SPEC §1.
   - A citation section (consider `CITATION.cff`, which dc-docs owns if created).
   - Keep the README factual and conservative. Claim nothing beyond RESULTS.md.

Validation: check local links in every changed Markdown file. Confirm the new files contain no absolute local paths and none of the private-context terms, except in the audit document, which lists them.

## For both agents

- Read [AGENTS.md](../AGENTS.md), [CLAUDE.md](../CLAUDE.md), [README.md](../README.md), [RESULTS.md](../RESULTS.md), [SPEC.md](../SPEC.md) and this charter first.
- Commit on your branch only. Push the branch and open a PR against `main` with `gh pr create`. Never push to `main`, merge, change repository settings or visibility, or contact anyone.
- Get a skeptical Codex review of your diff before asking the parent to merge.
- PR descriptions follow the template above and disclose AI assistance.
- Build etiquette: `LEAN_NUM_THREADS=8`, one heavy job at a time.
