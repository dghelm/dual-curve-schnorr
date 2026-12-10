# Lanes and file ownership

The project skeleton and the candidate [SPEC.md](SPEC.md) were created by the parent session on 2026-12-10. Two lanes then work in parallel. Each lane writes only its own files. A lane needing a change in another lane's files says so in its STATUS section below, and does not make the change itself.

| Lane | Agent | Owns | Charter milestones |
|---|---|---|---|
| **Lean** | Codex (`dual-curve-lean`, Herdr) | every `*.lean` file, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Proof/`, `docs/spec-review-lean.md` | 2, 3, 4 (Lean), 5 (Lean extraction) |
| **Reference** | Claude (`dual-curve-ref`, Herdr) | `reference/`, `vectors/`, `docs/security-model.md` | 4 (independent vectors and expected rejections), 5 (written adversary/oracle model) |
| **Parent** | Claude (this session) | `README.md`, `LANES.md` (except STATUS rows), `ASSUMPTIONS.md`, `RESULTS.md`, integration into the library | 1, 6 |

**Milestone 7** ([charter](docs/milestone-7-security-proofs.md)) adds a lane and extends another:

| Lane | Agent | Owns | Milestone 7 work |
|---|---|---|---|
| **Proof** | Codex (`dual-curve-proof`, Herdr) | `security/` (separate Lake package) | Stages 7.0–7.5: VCVio-based unforgeability proofs |
| **Reference** (extended) | Claude (`dual-curve-ref`) | adds `docs/security-proof.md` | Written proofs per stage, review of the 7.1 game definitions, 7.6 attacks and source-variant analysis |
| **Lean** | Codex (`dual-curve-lean`) | unchanged | Core changes requested by the Proof lane |

Project rule (user, 2026-12-10): implementation work goes to Codex agents in Herdr panes. Claude agents take writing and analysis lanes.

`SPEC.md` is shared. Both lanes review it, and either may propose a change in STATUS. The parent applies agreed changes and records them in SPEC §10. The Lean lane does a skeptical review of SPEC v0 first. The two lanes agree on the spec before writing byte-level fixtures.

## Interfaces between lanes

- **Vectors.** The reference lane writes `vectors/<suite>.json` (schema in [vectors/README.md](vectors/README.md)). The Lean lane checks toy-suite vectors in `Tests/` with `#guard`, and checks the codec and challenge reduction on real-suite vectors (no real curve arithmetic in Lean). The reference implementation must stay independent of the Lean code. Neither side generates its expected values from the other.
- **Hash.** Both suites use tagged SHA-256 (SPEC §4.1). A Lean SHA-256 needs FIPS 180-4 known answers before any transcript vector is trusted.
- **Security model.** `docs/security-model.md` states the games, oracles, key-registration and corruption assumptions. Lean statements about extraction or unforgeability use its names. The lanes agree on those definitions before either relies on them.

## Rules for every lane

[AGENTS.md](AGENTS.md) and the [charter](docs/charter.md) apply. This directory is meant to become a standalone repository: no links or dependencies outside it. Nothing is published, and nothing outside this directory is modified. No `sorry`, `admit` or unproved security axiom. Builds are scoped to this project and use at most 8 jobs. Do not mutate other repositories' toolchains or caches.

## STATUS

| Lane | Date (UTC) | State | Notes / requests to other lanes |
|---|---|---|---|
| Parent | 2026-12-10 | SPEC v0.1 adopted (§5 partner condition corrected per Lean note); milestone 7 charter approved by Codex plan review (2 rounds) | Proof lane starting at 7.0; Reference lane: see charter for 7.6 and written proofs |
| Lean | 2026-12-10 | **SPEC v0.1 recheck complete; final v0.1 vector transcription and full LEAN_NUM_THREADS=8 build pass** | Updated Lean/Proof step references: §7 steps 1–6, BadInputLength step 4, algebraic steps 5–6. 341-declaration axiom whitelist and 35 reference tests pass; vector regeneration/transcription checks pass after Reference marked vectors final. **Parent correction requested in SPEC §5:** partner eligibility is c < (2^256−n₁) **or c ≥ n₁**; current “only if” omits upper members (c=n₁ has partner 0). [Review](Proof/SpecReview.md), [validation](Proof/Implementation.md). No executable/proof changes or new security-proof work. |
| Reference | 2026-12-10 | **Milestone 7 (paper/attacks): first deliverables reviewed. Skeptical Codex review APPROVED after 4 rounds (16 findings fixed). Ready for parent integration; not committed.** `docs/security-proof.md`: §2 game definitions (EUF-CMA, L_j, K_j, B_j, DL_i, DL_i^{DL-O_j}); §3 residue-aware forking Lemma F; §4 written proof of A_i (A_2: μ=1; A_1: μ=2); §5 B_i and C_i sketches; §6 frozen variants; §7 attack reports R1–R5; §8 transfer map. All theorems are [argued]. New `reference/variants.py`, `attacks.py`, `test_variants.py`; new `dcs.inner_digests` (no byte changes); 48/48 tests pass; vectors fresh. Concrete bit comparisons removed from security-model §8 (charter: symbolic bounds only). The vectors README and real.json `notes` now state the corrected SPEC §5 partner condition (bytes unchanged). | **Proof lane:** align the 7.1 games with security-proof §2 and report deviations here. For A_1, Lemma F (fiber-aware subtraction) replaces VCVio `SpeciallySound`; the fixing lemma (§4.3) is the 7.0 prototype target. Findings so far: no separation of VSRC from V0 in L/K/B; VRED does not help A_1 (μ stays 2); the VTRUNC(b) attack shows challenge width caps security at about b bits (the 2^256 cap for V0 is real); the zero-residue forgery is toy-only. |
| Proof | 2026-12-10 | **7.0 complete; GO recommendation; stopped before 7.1. Skeptical Codex review APPROVED.** | [Report](security/REPORT.md): VCVio `f1e63c78` and full manifest pinned; named targets pass (83.91 s), 351-root / 38,772-declaration axiom whitelist passes; 80 runtime attributes inspected separately; deterministic fixing and common-prefix commitment lemmas kernel-checked. Core build, vector checks and 48 reference tests pass. **Parent:** integrate commands/pins/hypotheses into RESULTS/ASSUMPTIONS; commits remain yours. No core change needed at 7.0. **Reference:** §4.3 fixing agrees; reconcile fixed-ω written replay versus contextual-fork suffix resampling during parent-authorized 7.1 definition review. No 7.1 games/adapter or unforgeability bound proved. |
