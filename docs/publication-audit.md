# Publication audit and decisions

Audit and user decision date: 2026-12-10. The original inventory baseline is
`7f5b297496d42e53fbbf374fdc4c86e6e6055443`.

## Publication decision

The user decided to publish the repository **as is**, with the source-handling
changes below and **Git history intentionally left unchanged**. This decision
supersedes the initial audit's retention recommendations, permission requests,
source MANIFEST/SHA-256 requirements and proposed cleanup gates. Publication is
handled by the parent; this branch does not change visibility or contact anyone.

- External documents and captures are untracked. Existing local copies stay on
  disk for agents in the git-ignored `sources/` folder.
- Tracked documentation cites public URLs, collected in [sources.md](sources.md).
  This is an informal, open project; adding a source does not require a manifest,
  retrieval record or SHA-256 checksum.
- SEC 2 and NIST PDFs, forum captures, upstream documentation/API captures and
  the originating research charter are absent from the current tracked source
  tree. They are linked where public originals exist, rather than redistributed
  there. The originating charter has no public original; the maintained
  [charter](charter.md) describes the project.
- **Exception:** the BIP340 CSV is kept as the reference/data fixture
  `reference/data/bip340-test-vectors.csv`. The pinned
  [upstream directory license](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340/LICENSE)
  offers BSD-2-Clause OR MIT OR CC0-1.0 for directory contents. The fixture keeps
  its upstream terms rather than being relicensed by the project's MIT license.
- Historical commits still contain previously tracked captures and the
  originating private-research context. Untracking changes the current tree,
  not those commits; publishing the existing history makes that history
  available too. The user explicitly chose to leave it intact and publish as is.
  No history rewrite, redaction or further source-retention approval is pending.

## Original source inventory and final disposition

The initial audit covered **25 tracked files under `sources/`**. It verified
all 23 checksums then recorded in the old manifest. Those are historical audit
facts, not ongoing requirements. Every former source entry is accounted for
below; its name identifies the original local path, not a link expected to work
in a fresh clone. Public URLs are maintained in [sources.md](sources.md).

| Former file under `sources/` | Origin | Decision |
|---|---|---|
| `MANIFEST.md` | This project's provenance inventory, initially copied from its research-library record and extended locally | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/capture.json` | Original research-library capture record of public forum/GitHub retrievals | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/topic.json` | [Topic 3493](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493.json), initial one-post topic JSON | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post.json` | [Post 9927](https://delvingbitcoin.org/posts/9927.json), Tadge Dryja (`adiabat`), v1 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post.md` | Raw Markdown of [post 1](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1), v1 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/topic-2026-12-10T1859Z.json` | [Topic 3493 JSON](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493.json), four-post snapshot | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post-9954.json` | [Post 9954](https://delvingbitcoin.org/posts/9954.json), Tadge Dryja, v2 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post-9954.md` | Raw Markdown of [post 2](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2), v2 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post-9954-revision-2.json` | [Post 9954 revision 2](https://delvingbitcoin.org/posts/9954/revisions/2.json), edit history | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post-9961.json` | [Post 9961](https://delvingbitcoin.org/posts/9961.json), Pieter Wuille (`sipa`), v1 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post-9961.md` | Raw Markdown of [post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3), v1 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post-9962.json` | [Post 9962](https://delvingbitcoin.org/posts/9962.json), Tadge Dryja, v1 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `delving-3493/post-9962.md` | Raw Markdown of [post 4](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4), v1 | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `lean-sphincs/README.md` | ethereum/lean-sphincs at `1758c48e152ca22317b8e680242301505db44a19`; public links in sources.md | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `lean-sphincs/LICENSE-APACHE` | ethereum/lean-sphincs at `1758c48e152ca22317b8e680242301505db44a19`, Apache-2.0 text | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `lean-sphincs/LICENSE-MIT` | ethereum/lean-sphincs at `1758c48e152ca22317b8e680242301505db44a19`, MIT notice and permission | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `lean-sphincs/formal/README.md` | ethereum/lean-sphincs at `1758c48e152ca22317b8e680242301505db44a19`, formal-project documentation | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `lean-sphincs/formal/lakefile.toml` | ethereum/lean-sphincs at `1758c48e152ca22317b8e680242301505db44a19`, build metadata | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `lean-sphincs/formal/lean-toolchain` | ethereum/lean-sphincs at `1758c48e152ca22317b8e680242301505db44a19`, toolchain metadata | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `lean-sphincs/head.json` | GitHub API commit record for [1758c48e](https://github.com/ethereum/lean-sphincs/commit/1758c48e152ca22317b8e680242301505db44a19) | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `research-library/charter-2026-12-10.md` | Verbatim originating private research charter, including parallel-lanes addendum; no public original URL | Local-only in the current tree; historical commits intentionally retained, including the original context. |
| `secg-sec2-v2/sec2-v2.pdf` | [Standards for Efficient Cryptography 2 (SEC 2)](https://www.secg.org/sec2-v2.pdf), Certicom Research, v2.0 (2010-01-27) | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `nist-sha256-examples/SHA256.pdf` | [NIST CSRC SHA-256 intermediate values](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf) | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `nist-sha256-examples/SHA2_Additional.pdf` | [NIST CSRC additional SHA-2 examples](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA2_Additional.pdf) | Untracked; existing local copy may remain in ignored `sources/`. Cite the public original where applicable. |
| `bip340/test-vectors.csv` | bitcoin/bips at `c1adae92e056679a24d0849d46a9909e5f3cbf93`, [original CSV](https://github.com/bitcoin/bips/blob/c1adae92e056679a24d0849d46a9909e5f3cbf93/bip-0340/test-vectors.csv) | Retained as the test fixture `reference/data/bip340-test-vectors.csv`; removed from tracked `sources/`. |

The initial licensing review distinguished forum content from a general
redistribution grant, SEC 2's copying permission from the project's MIT license,
and NIST employee-work terms from blanket public-domain assumptions. The final
choice is to link these documents in the current tree. The earlier suggestions
to seek permission, capture additional license files, add NIST notices or
normalize SEC 2 references are not outstanding publication conditions.

## Originating-context inventory

The table retains the initial audit's complete matching-file/line inventory at
the baseline above. It searched `DogeOS`, `DogeLib`, `pq-research`,
`research library`/`research-library`, `Herdr`, named agent handles, `parent`,
`lane`/`lanes`, `Claude`, `Codex`, `dghelm` and workstation path prefixes.
Generic software uses of “library” and public upstream identities were
separated from originating context.

The originating terms found included `DogeOS69`, `DogeLib`, `pq-research`,
the workstation user component `dgh`, `Herdr`, `dual-curve-lean`,
`dual-curve-ref`, `dual-curve-proof`, `dc-docs` and `dc-infra`. `dghelm` is the
public repository owner's handle. Public source authors Tadge Dryja (`adiabat`)
and Pieter Wuille (`sipa`), the BIP340 authors, Certicom and
ethereum/lean-sphincs remain credited. No other internal person or organization
was identified in the tracked text.

The originating charter's baseline line 7 contains an absolute workstation
path; this audit identifies its location without copying the path here. The
charter and its history are covered by the explicit as-is publication decision.
Old capture-record `local_path` entries describe historical layout and are not
runtime dependencies.

| Baseline file | Matching baseline lines | Disposition |
|---|---|---|
| [.gitignore](../.gitignore) | 9, 10, 11, 42 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [AGENTS.md](../AGENTS.md) | 3, 32, 34, 39, 40 | Public rules retained; maintainer coordination moved to docs/maintainers.md, with the new source policy. |
| [LANES.md](../LANES.md) | 1, 3, 5, 7, 8, 9, 11, 13, 15, 16, 17, 19, 21, 23, 25, 27, 29, 35, 37, 38, 39, 40 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [Proof/Implementation.md](../Proof/Implementation.md) | 1, 69, 129, 131, 132, 135, 160 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [Proof/README.md](../Proof/README.md) | 1 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [Proof/SpecReview.md](../Proof/SpecReview.md) | 1, 3, 13, 27, 40, 46, 55, 67, 68, 71, 73, 82, 87, 88, 101, 116 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [README.md](../README.md) | 24 | Contributor-facing navigation and public source links replace agent ownership and capture links. |
| [RESULTS.md](../RESULTS.md) | 5, 29, 56, 62, 64 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [SPEC.md](../SPEC.md) | 3, 11, 43, 138, 161, 167, 168, 169 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [docs/charter.md](../docs/charter.md) | 3, 61 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [docs/milestone-7-security-proofs.md](../docs/milestone-7-security-proofs.md) | 3, 17, 44, 63, 76, 93, 95, 97, 98, 99, 100 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [docs/publication-prep.md](../docs/publication-prep.md) | 3, 8, 15, 16, 18, 20, 22, 40, 42, 45, 46, 53, 60, 62 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [docs/security-model.md](../docs/security-model.md) | 3, 15, 32, 142, 184, 186 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [docs/security-proof.md](../docs/security-proof.md) | 3, 5, 17, 118, 230, 329, 330, 340 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [reference/README.md](../reference/README.md) | 3, 51 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| [security/REPORT.md](../security/REPORT.md) | 3, 14, 15, 150, 217, 229, 242, 246, 256, 259, 261, 262, 269, 270 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |
| `sources/MANIFEST.md` | 3, 25, 31 | Untracked in the current tree; history intentionally retained. |
| `sources/research-library/charter-2026-12-10.md` | 5, 7, 9, 34, 57, 59, 61 | Untracked in the current tree; history intentionally retained. |
| [vectors/README.md](../vectors/README.md) | 3, 66 | Retained as is under the publication decision; original coordination/review context is not a publication blocker. |

## Documentation scope

AGENTS.md uses the public contribution process in CONTRIBUTING.md and the
local-copy/public-link source policy. docs/maintainers.md preserves the running
research coordination and authorizations, except where the user's explicit
source-handling and publication decisions supersede them. Its coordination
terms are intentional: the publication-prep charter requires those operative
rules to move there. README credits public sources and points to sources.md.

The parent implements the untracking, fixture relocation and public source
index on main; this branch rebases onto that change. This branch owns only its
four documentation files and does not modify captured local copies, research
code, Git history or repository settings. No source-retention decision from the
initial audit remains pending.
