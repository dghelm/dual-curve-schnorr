# Maintainer coordination

These rules preserve the operative maintainer workflow previously in AGENTS.md.
Read [README.md](../README.md), [LANES.md](../LANES.md), [SPEC.md](../SPEC.md)
and the [charter](charter.md) before working. The general research, source,
proof, data and build rules in [AGENTS.md](../AGENTS.md) continue to apply.
[CONTRIBUTING.md](../CONTRIBUTING.md) is the canonical contribution process;
this page records the temporary authorization and coordination rules for the
existing research work.

## Source handling

The user decision of 2026-12-10 supersedes the earlier verbatim-copy,
MANIFEST and SHA-256 source requirements. Local copies of external material go
in the git-ignored `sources/` folder and stay untracked. Cite public URLs,
listed in [sources.md](sources.md), in tracked documentation. The BIP340 CSV is
the explicit test-fixture exception, kept under `reference/data/`.

The [publication audit](publication-audit.md) records the decision to publish
as is with Git history unchanged. It does not require source-retention approval,
new source hashes or a manifest before publication.

## Publication boundary

The repository is public. Lane agents still do not post elsewhere, contact the
source author or other people, or announce results externally without explicit
user authorization.

The Git repository uses `main`; remote `origin` is
`github.com/dghelm/dual-curve-schnorr`. Do not change the remote or the
repository's visibility.

## Existing research checkout, before publication

Lane agents do not commit, push, branch, stash or rewrite history in the main
checkout. The parent session commits reviewed results and pushes them to `main`
under the existing private-research authorization. This preserves the running
research workflow; it does not extend that authorization to publication-prep
agents or future contributions.

[LANES.md](../LANES.md) remains authoritative for research file ownership,
interfaces and STATUS updates. Each lane writes only its assigned files and
requests other changes in STATUS. SPEC changes require agreement and the
parent's integration into SPEC §10. The milestone-specific
[security charter](milestone-7-security-proofs.md) also remains operative.
The current setup assigns implementation to Codex agents in Herdr panes and
writing/analysis to Claude agents, as recorded in LANES.md. These are maintainer
coordination choices, not requirements for outside contributors.

Before reporting completion, run `lake build` and the reference tests and
record exact commands and revisions in RESULTS.md. Where ownership reserves
RESULTS.md to the parent, supply the evidence for the parent to record; do not
edit another lane's files. Build only this project, at most 8 jobs, with one
heavy job at a time; do not mutate another project's toolchains or caches.

## Authorized publication preparation

The [publication-prep charter](publication-prep.md) explicitly authorizes its
agents to commit on their assigned branches in separate worktrees, push those
branches and open PRs against `main`. It adopts the PR workflow below while
the repository remains private. It does not change the rules for the running
research lanes in the main checkout.

Keep publication-prep ownership in that charter. Obtain a skeptical Codex review
of the diff and address findings before asking the parent to merge. PRs state
proof/test status and disclose AI assistance. Stop for the parent after opening
the PR; do not push to `main`, merge, change settings/visibility or contact
anyone. User authorizations take precedence over these coordination defaults.

## After publication

**The repository was made public on 2026-12-10.** `main` is protected: changes
land only through PRs with the `core`, `reference` and `source-scan` checks
passing, merges are squash-only, and the protection applies to administrators.
Lane agents never change settings or visibility. Nobody pushes to `main` directly:

- Every change goes through a pull request from a topic branch. Each PR is
  reviewed automatically, and review findings are addressed before merge.
  PRs are **squash-merged**.
- Agents each work in their own `git worktree` on their own branch, never in
  the shared main checkout. File ownership in LANES.md still applies, and one
  PR should normally stay within one lane's files.
- The parent session merges after review. Agents open PRs but do not merge them.
- PR descriptions state the proof and test status of what they change and
  disclose AI assistance. Source handling follows the local-copy/public-link
  policy above.

**Transition for running research lanes.** The Proof and Reference lanes started
Stage 7.2 in the main checkout before publication. They may finish that stage
there, still without committing. The parent integrates their verified results by
creating a topic branch, committing, and opening and merging a PR. New lanes, and
the existing lanes from their next stage on, work in their own worktrees.

**Commit identity.** Commits use the GitHub no-reply address (repository-local
`user.email`), not a personal email.
