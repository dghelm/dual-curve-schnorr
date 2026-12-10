# Publication audit

Audit date: 2026-12-10. Baseline: `7f5b297496d42e53fbbf374fdc4c86e6e6055443`.
This is a decision record for the integrating maintainer (the parent), not approval
to publish. All recommendations below remain unapplied to `sources/`. No rights
holder has been contacted. The repository remains private pending the user's
publication decision.

## Decisions needed before publication

- Decide whether to replace the Delving Bitcoin captures with public links and
  their existing hashes, or obtain permission to redistribute them. Public access
  and the source author's patent disclaimer do not establish a copyright license.
- Decide whether to retain the originating research charter. It discloses a
  workstation path and internal project context. Prefer the maintained
  [charter](charter.md) for public readers; preserve the original privately if it
  is removed from the publication tree. Removing a file in a later commit does
  not remove it from Git history. Review history exposure before any visibility
  change; this audit neither rewrites history nor authorizes that change.
- If retaining the BIP340 vectors, capture the pinned directory's `LICENSE`
  verbatim and add provenance and a hash to the manifest. If retaining the NIST
  PDFs, record the applicable NIST notice and acknowledgment outside the PDFs.
  Identify SEC 2 by its required name in every reference to that document.
- Reconcile coordination prose in the files inventoried below with the public
  contribution process. Keep active research ownership and restrictions operative
  until explicitly superseded. This branch changes only its assigned documents.

## Source inventory and terms

There are **25 tracked files under `sources/`**, including the manifest itself.
All **23 SHA-256 entries** currently recorded in
[MANIFEST.md](../sources/MANIFEST.md) match the captured bytes. The two files
without their own manifest row are `sources/MANIFEST.md` and
`sources/delving-3493/capture.json`; the latter is a capture record, not the files
it describes. Record its own provenance/hash separately if it is retained.

The following terms keys separate observed evidence from recommendations:

| Key | Evidence and interpretation |
|---|---|
| Project | Project-authored metadata/documentation; the user selected MIT for this project's own work. Confirm authority for the inherited charter separately. The project license does not relicense captured third-party works. |
| Forum | [Delving Bitcoin terms, Your Content](https://delvingbitcoin.org/tos#your-content): authors retain their content; the stated minimum license is to the forum operator. No general downstream redistribution license was established by this audit. The original post's patent disclaimer is a different kind of permission. |
| LS | The captured [MIT](../sources/lean-sphincs/LICENSE-MIT) and [Apache-2.0](../sources/lean-sphincs/LICENSE-APACHE) texts, together with the manifest's dual-license record, cover the lean-sphincs documentation/build metadata at `1758c48e152ca22317b8e680242301505db44a19`. Keep notices with the material; selecting MIT avoids implying the project's proofs derive from upstream. |
| API | Public GitHub API commit metadata. No separate license grant was found in the JSON; an upstream code license should not automatically be extended to service-generated metadata. |
| BIP | The pinned [BIP340 directory LICENSE](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340/LICENSE) expressly offers BSD-2-Clause OR MIT OR CC0-1.0 for its directory contents, including the CSV. The [BIP document](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340.mediawiki) has a separate document/code license distinction. Its header alone is insufficient file-level evidence for the CSV. |
| SEC | The cover of [Standards for Efficient Cryptography 2 (SEC 2), version 2.0](https://www.secg.org/sec2-v2.pdf) grants copying subject to identifying the document by that name in all references. Copyright is Certicom Corp., 2010. It is not MIT; document copying permission is not a patent assurance. |
| NIST | [NIST non-SRD data/works terms](https://www.nist.gov/open/copyright-fair-use-and-licensing-statements-srd-data-software-and-technical-series-publications#fair-use-of-other-nist-dataworks) distinguish employee works from SRD and third-party works, provide distribution permission including foreign rights, and request the notice, acknowledgment and disclaimers. These PDFs are linked from [CSRC example values](https://csrc.nist.gov/projects/cryptographic-standards-and-guidelines/example-values); no separate copyright notice was found in their extracted text. Treat them as NIST example data, subject to confirming that classification, not as MIT or universally unrestricted public-domain material. |

Each file has an individual recommendation below. “Keep verbatim” is conditional
on the stated notice/provenance work; none of those additions is made to the
captures by this branch. Original retrieval dates, revisions and hashes remain
in the manifest. Forum snapshots were retrieved on 2026-12-10; the initial
capture was at 17:07Z and the four-post recapture at 18:59Z.

| File under `sources/` | Origin | Terms | Recommendation |
|---|---|---|---|
| `MANIFEST.md` | This project's provenance inventory, initially copied from its research-library record and extended locally | Project | Keep verbatim during this prep; after decisions, update provenance/terms and replace the private-library preamble with self-contained wording. |
| `delving-3493/capture.json` | Original research-library capture record of public forum/GitHub retrievals | Project metadata; linked works retain their own terms | Replace with link plus hash for the public originals and repository-relative provenance; archive this record privately. Its `local_path` entries describe another directory layout, and it also names one uncaptured API response. Do not normalize it in place. |
| `delving-3493/topic.json` | [Topic 3493](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493.json), initial one-post topic JSON | Forum, plus service metadata | Replace with link plus hash; ask rights holders only if the parent elects to redistribute full captures. |
| `delving-3493/post.json` | [Post 9927](https://delvingbitcoin.org/posts/9927.json), Tadge Dryja (`adiabat`), v1 | Forum | Replace with link plus hash, or ask the rights holder for full-copy permission. |
| `delving-3493/post.md` | Raw Markdown of [post 1](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1), v1 | Forum | Replace with link plus hash, or ask the rights holder; retain exact source/version for reproducing comparisons. |
| `delving-3493/topic-2026-12-10T1859Z.json` | [Topic 3493 JSON](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493.json), four-post snapshot | Forum; multiple authors, plus service metadata | Replace with link plus hash; one author's permission would not cover all contributors. |
| `delving-3493/post-9954.json` | [Post 9954](https://delvingbitcoin.org/posts/9954.json), Tadge Dryja, v2 | Forum | Replace with link plus hash, or ask the rights holder. |
| `delving-3493/post-9954.md` | Raw Markdown of [post 2](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2), v2 | Forum | Replace with link plus hash, or ask the rights holder. |
| `delving-3493/post-9954-revision-2.json` | [Post 9954 revision 2](https://delvingbitcoin.org/posts/9954/revisions/2.json), edit history | Forum; includes earlier text and metadata | Replace with link plus hash, or ask the rights holder; permission must include the earlier version. |
| `delving-3493/post-9961.json` | [Post 9961](https://delvingbitcoin.org/posts/9961.json), Pieter Wuille (`sipa`), v1 | Forum | Replace with link plus hash, or ask the rights holder. |
| `delving-3493/post-9961.md` | Raw Markdown of [post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3), v1 | Forum | Replace with link plus hash, or ask the rights holder. |
| `delving-3493/post-9962.json` | [Post 9962](https://delvingbitcoin.org/posts/9962.json), Tadge Dryja, v1 | Forum | Replace with link plus hash, or ask the rights holder. |
| `delving-3493/post-9962.md` | Raw Markdown of [post 4](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4), v1 | Forum | Replace with link plus hash, or ask the rights holder. |
| `lean-sphincs/README.md` | ethereum/lean-sphincs, pinned revision above; original URL in manifest | LS | Keep verbatim with both captured license files and upstream attribution. |
| `lean-sphincs/LICENSE-APACHE` | Same upstream revision, Apache-2.0 text | LS | Keep verbatim alongside the capture. |
| `lean-sphincs/LICENSE-MIT` | Same upstream revision, MIT notice and permission | LS | Keep verbatim alongside the capture. |
| `lean-sphincs/formal/README.md` | Same upstream revision, formal-project documentation | LS | Keep verbatim with notices; upstream-relative links are intentionally unresolved here. |
| `lean-sphincs/formal/lakefile.toml` | Same upstream revision, build metadata | LS | Keep verbatim as documentation; do not execute or import it as this project's configuration. |
| `lean-sphincs/formal/lean-toolchain` | Same upstream revision, toolchain metadata | LS | Keep verbatim as documentation. |
| `lean-sphincs/head.json` | GitHub API commit record for [1758c48e](https://github.com/ethereum/lean-sphincs/commit/1758c48e152ca22317b8e680242301505db44a19) | API | Replace with link plus hash; the manifest already records the revision, and the commit message is incidental. |
| `research-library/charter-2026-12-10.md` | Verbatim originating private research charter, including parallel-lanes addendum; no public original URL | Authority/terms not recorded separately; MIT decision alone does not resolve provenance/privacy | Ask the rights holder/integrating maintainer to authorize retention. Prefer a private archive plus the maintained charter for publication; do not redact or relabel the capture. No public-link replacement is currently available. |
| `secg-sec2-v2/sec2-v2.pdf` | [Standards for Efficient Cryptography 2 (SEC 2)](https://www.secg.org/sec2-v2.pdf), Certicom Research, v2.0 (2010-01-27) | SEC | Keep verbatim with cover notice. Parent must bring references in the manifest and reference README into compliance with the required identification. |
| `nist-sha256-examples/SHA256.pdf` | [NIST CSRC SHA-256 intermediate values](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf) | NIST | Keep verbatim after confirming non-SRD employee-work status and recording the NIST notice/attribution externally; otherwise replace with link plus hash. |
| `nist-sha256-examples/SHA2_Additional.pdf` | [NIST CSRC additional SHA-2 examples](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf) | NIST | Keep verbatim on the same conditions; otherwise replace with link plus hash. |
| `bip340/test-vectors.csv` | bitcoin/bips at `c1adae92e056679a24d0849d46a9909e5f3cbf93`, [original CSV](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340/test-vectors.csv) | BIP | Keep verbatim; capture the directory LICENSE and record the selected terms (CC0 is explicitly offered). Do not infer MIT from this project's root license. |

## Originating-context inventory

The table below inventories all matching tracked text files at the baseline,
with every matching line number. The search includes `DogeOS`, `DogeLib`,
`pq-research`, `research library`/`research-library`, `Herdr`, named agent
handles, `parent`, `lane`/`lanes`, `Claude`, `Codex`, `dghelm` and common
absolute workstation path prefixes. File paths were also inspected, including
`sources/research-library/`. Generic software uses of “library” and public
upstream identities are distinguished from originating private context.

The identifying private-context terms found are `DogeOS69`, `DogeLib`,
`pq-research`, the workstation user component `dgh`, `Herdr`, `dual-curve-lean`,
`dual-curve-ref`, `dual-curve-proof`, `dc-docs` and `dc-infra`. `dghelm` is the
repository owner's public GitHub handle; retain it in canonical repository
links. No other internal person or organization was identified in the tracked
text. Public source authors Tadge Dryja (`adiabat`), Pieter Wuille (`sipa`),
the BIP340 authors, Certicom and ethereum/lean-sphincs are attribution, not
private-context disclosures. Keep that credit. Forum JSON also contains public
user IDs/avatar metadata; link-and-hash replacement avoids republishing that
incidental metadata.

The captured charter's line 7 has an absolute local path; this audit identifies
its location without copying the path into a new file. Capture-record
`local_path` values are relative historical provenance, not dependencies.

| Tracked file | Matching baseline lines | Recommendation |
|---|---|---|
| [.gitignore](../.gitignore) | 9, 10, 11, 42 | Keep: ignored agent state prevents accidental publication of local settings/session IDs. |
| [AGENTS.md](../AGENTS.md) | 3, 32, 34, 39, 40 | Move operative coordination rules to docs/maintainers.md; keep public rules and a short pointer. Applied by this branch. |
| [LANES.md](../LANES.md) | 1, 3, 5, 7, 8, 9, 11, 13, 15, 16, 17, 19, 21, 23, 25, 27, 29, 35, 37, 38, 39, 40 | Keep active ownership/interfaces operative; parent should decide whether to retain this coordination history publicly or replace names with roles after lanes finish. |
| [Proof/Implementation.md](../Proof/Implementation.md) | 1, 69, 129, 131, 132, 135, 160 | Retain check commands and review evidence; owner may replace coordination-only attributions with roles. |
| [Proof/README.md](../Proof/README.md) | 1 | Owner may replace the agent-specific owner line with a directory purpose. |
| [Proof/SpecReview.md](../Proof/SpecReview.md) | 1, 3, 13, 27, 40, 46, 55, 67, 68, 71, 73, 82, 87, 88, 101, 116 | Retain dated review evidence and SPEC decisions; owner may replace coordination-only names with roles. |
| [README.md](../README.md) | 24 | Replace the agent-ownership layout entry with contributor-facing navigation. Applied by this branch. |
| [RESULTS.md](../RESULTS.md) | 5, 29, 56, 62, 64 | Retain evidence and distinctions; parent may replace session-role wording with reproducible verification attribution. |
| [SPEC.md](../SPEC.md) | 3, 11, 43, 138, 161, 167, 168, 169 | Preserve normative rules and change history; parent/owners may clarify reviewer roles without changing the candidate. |
| [docs/charter.md](../docs/charter.md) | 3, 61 | Retain operative scope; parent should replace private-origin prose with self-contained provenance if the original capture is withheld. |
| [docs/milestone-7-security-proofs.md](../docs/milestone-7-security-proofs.md) | 3, 17, 44, 63, 76, 93, 95, 97, 98, 99, 100 | Keep stage gates and current authorization limits operative; parent should relocate agent setup details only after research-owner coordination. |
| [docs/publication-prep.md](../docs/publication-prep.md) | 3, 8, 15, 16, 18, 20, 22, 40, 42, 45, 46, 53, 60, 62 | Retain while prep runs; parent should archive/replace branch, worktree and agent-setup instructions before publication if no longer needed. |
| [docs/security-model.md](../docs/security-model.md) | 3, 15, 32, 142, 184, 186 | Owner may replace ownership prose; preserve evidence labels and the distinction between reported builds and independently recorded results. |
| [docs/security-proof.md](../docs/security-proof.md) | 3, 5, 17, 118, 230, 329, 330, 340 | Owner may replace handle and lane instructions with roles; preserve proof gaps, game definitions and handoff prerequisites. |
| [reference/README.md](../reference/README.md) | 3, 51 | Owner may replace ownership and lane attributions with roles; preserve independent-reference provenance. |
| [security/REPORT.md](../security/REPORT.md) | 3, 14, 15, 150, 217, 229, 242, 246, 256, 259, 261, 262, 269, 270 | Retain exact checks, gaps and authorization gates; owner may replace coordination-only names with roles. |
| [sources/MANIFEST.md](../sources/MANIFEST.md) | 3, 25, 31 | Parent should update private-library wording only after source-retention decisions; preserve hashes and provenance. |
| [sources/research-library/charter-2026-12-10.md](../sources/research-library/charter-2026-12-10.md) | 5, 7, 9, 34, 57, 59, 61 | Ask for retention authorization or archive privately; do not edit the verbatim capture. Includes path at line 7 and DogeLib at line 9. |
| [vectors/README.md](../vectors/README.md) | 3, 66 | Owner may replace ownership prose with roles; preserve independent-generation and transcription requirements. |

## Scope of this branch and follow-up

The audit was written before changing AGENTS or README. The public AGENTS rules
defer to CONTRIBUTING as the canonical process. The new maintainer document
preserves the original AGENTS rules, including the temporary private-research
workflow and the parent's integration role. Its coordination terms are an
intentional exception to the charter's generic private-term scan instruction:
the same charter explicitly requires those operative rules to move there.
README uses public source credit rather than internal agent identifiers.

`LICENSE` and `CONTRIBUTING.md` are provided by the parallel `prep/infra` branch;
their links are integration dependencies until that work merges. No change to
SPEC, RESULTS, LANES, research-owned documents, or any captured source is made
here. The parent must arrange those follow-ups with the owning researchers.
If sources are replaced, update all affected links, provenance and test inputs
in one reviewed change; preserve reproducible versions rather than silently
substituting a live URL. Re-run this inventory against the final integration
commit, and review Git history before changing visibility.
