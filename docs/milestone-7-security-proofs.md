# Milestone 7: machine-checked unforgeability, and attacks (charter)

**Status: approved, 2026-12-10.** Revision 2 passed skeptical Codex plan review (round 1 NEEDS REVISION, round 2 APPROVED). Public disclosure and contacting the source author are **not** authorized. This extends the [original charter](charter.md), whose milestone 5 left an unforgeability reduction as optional further research. It covers SPEC v0.1, plus the source post's exact variant where noted.

## Purpose

The source post claims that signatures stay unforgeable if either curve is broken, and asks for "some kind of lean proof". The goal is to give that question, and its author, as much **proved or disproved** information as possible.

- Proofs are wanted in both survival directions.
- Attacks and counterexamples are equally useful results.
- Where a direction cannot be finished, the exact gap is documented.
- Useful intermediate results are committed and pushed to the project's (private) GitHub repository as they land (user decision, 2026-12-10).

## Baseline

- [docs/security-model.md](security-model.md) defines the games and a forking sketch, labelled [argued], with gaps in §7.5. SPEC §9 O-8 records unforgeability as unproved.
- [VCVio](https://github.com/Verified-zkEVM/VCVio) at `f1e63c780de398fb62206dd5890f27e1ad64e0e6` has `Schnorr.signature_euf_cma`, a mechanized ROM EUF-CMA proof built from Fiat-Shamir, replay forking, special soundness and perfect HVZK. It pins Lean `v4.36.0` and Mathlib `fc4f59e5`, the same as this project. A read-only parent inspection found no `sorry` under `VCVio/`. Its axioms, `implemented_by`/extern use and build cost are unchecked (Stage 7.0).

Ordinary Schnorr in VCVio differs from this scheme in ways that rule out direct reuse:

- VCVio hashes `(message, commitment)` and transmits `(commitment, response)`. This scheme transmits responses and `e`, reconstructs commitments, and hashes through two inner oracles before a combiner.
- VCVio's `SpeciallySound` requires extraction for **every** pair of accepting transcripts with distinct raw challenges. The secp256k1 residue map `e ↦ int(e) mod n_1` is not injective (`DCS.real_challenge_residue_collision`), so that hypothesis is **false** for component 1.
- VCVio samples keys and nonces from the whole field and needs a bijective generator action and samplers. SPEC excludes zero, and core `Component` supplies only faithfulness.

## Non-goals and forbidden claims

- **Classical ROM only.** No QROM and no quantum claim: both groups are elliptic curves.
- **No concrete security bits.** Bounds stay symbolic in the query counts, `|F_i|` and `2^256`.
- **No real curve correctness.** Groups are abstract.
- **SHA-256 is not proved to be a random oracle.** Three independent oracles `H_1`, `H_2`, `H_c` are an explicit H-ROM idealization of one tagged hash (security-model §3). Domain separation does not prove their independence.
- **No "hybrid security" claim without naming** the model, the game, the assumption and the surviving direction.

## Architecture and acceptance criteria

- **A separate Lake package** `security/` (library `DualCurveSecurity`). It requires VCVio by git URL at the pin above, and the core package at `..` by path. The core library keeps only Mathlib as a dependency. `security/lake-manifest.json` is committed. It must also resolve VCVio's own dependencies (PolyFun, QuantumFoundations and the rest) to recorded revisions.
- **Builds.** Build only named required targets, with `LEAN_NUM_THREADS=8`, and record time and disk use. The core build and reference tests are rerun at every integration.
- **Checks.** `security/AxiomsCheck.lean` and `security/StatementsCheck.lean` are default targets, with warnings as errors. Allowed axioms: exactly `propext`, `Classical.choice` and `Quot.sound`, with no exceptions. `#print axioms` does not reveal `implemented_by` or `@[extern]`. Any such attribute in the transitive closure of a proof-relevant declaration is inspected separately and reported.
- **Complete game adapter (spec-to-proof correspondence).** The core `Construction` accepts arbitrary reductions and transcripts, so equality to *some* instance proves nothing. The security scheme must be tied to SPEC v0.1 by kernel-checked lemmas covering:
  - the exact residue maps;
  - the nested transcript `H_c(ser P_1 ‖ ser P_2 ‖ H_1(…) ‖ H_2(…))` over abstract injective point encodings;
  - the input-length domain and identity rejection;
  - signature-format conversion, including any oracle-query overhead;
  - preservation of signing distributions and forgery success between the core-based scheme and the VCVio game.
- The proof lane does not change core definitions. It requests changes in STATUS. The Lean lane makes them, keeping existing theorems green.

## Modeling decisions

1. **Oracles.** `H_1`, `H_2` and `H_c` are independent lazily-sampled random oracles. Query counts `q_1`, `q_2`, `q_c` and `q_S` are tracked separately, and include the evaluations made by Sign-O simulation and by final verification.
2. **Challenge.** `e` is uniform on `{0,1}^256`, and `c_i = int(e) mod n_i`.
   - The reduction mod `n_2` is injective (`DCS.real_second_reduction_identity`).
   - For component 1, extraction must require **distinct residues**. A fresh unconditioned challenge shares its secp256k1 residue with a fixed one with probability at most `2/M`, where `M = 2^256`, and has *both* a different raw value and the same residue with probability at most `1/M`. These per-fork bounds must not be applied after conditioning on fork success. The loss has to be derived inside the forking argument.
3. **Relation and witness.** The relation for surviving index `i` is `P_i = x_i · G_i` with witness `x_i` only. Companion component `j` is signing state held by the reduction, or by the adversary in the leaked-key games. Extraction returns only `x_i`, matching `DCS.extract_secret`. Treating the scheme as an AND-composition with witness `(x_1, x_2)` is **not** sufficient, because a secp256k1 residue collision would block extraction of the pair even when P-521 extraction succeeds.
4. **Sampling.** Keys and nonces are uniform on `F_i \ {0}`, per SPEC §6, or VCVio's full-field sampling is used with a proved conditioning lemma. Either way, the HVZK error, the commitment-predictability `β` and the DL-instance distribution are re-derived. Perfect-HVZK constants are **not** inherited. Cyclicity (bijective `· • G_i`), finiteness and sampler instances are explicit hypotheses of the abstract theorems.
5. **Games** (security-model §7.1), all defined in 7.1 before any theorem relies on them:
   - **EUF-CMA** (C-0).
   - **L_j (leaked key).** The adversary also receives `x_j`. `P_j` is honest.
   - **K_j (adversarial companion key).** L_j, plus the adversary may output any `P_j*` with its forgery, after adaptive signing and hash queries. It wins if `Verify` accepts under `(P_i, P_j*)` and either `P_j* ≠ P_j` or the message is fresh.
   - **B_j.** K_j plus a discrete-log oracle `DL-O_j` for the companion group. The relativized DL_i experiment is defined explicitly. VCVio's `DLogAdversary` returns `ProbComp F` and exposes no such oracle, so a wrapper is needed.
6. **Reduction cost.** Each theorem comes with an explicit reduction and an efficiency account: oracle tables, replay, sampling and group operations. A probability inequality against an unrestricted solver is not by itself a computational result. Each account states what is preserved and what is resampled across a fork.

## Stages

**7.1 is a hard prerequisite for 7.2–7.5.** Every completed theorem is compared with the written bound in security-model §7.2, and the comparison is recorded. Each stage ends with a report (statements, bound, model gaps) and a skeptical Codex review. Pushing to GitHub happens after review.

- **7.0 Feasibility gate.**
  - Pin VCVio and build the required targets. Record the resolved manifest, build time and disk use.
  - Audit the axioms and any `implemented_by`/extern use of `Schnorr.signature_euf_cma` and the replay-fork modules.
  - Identify the **lower-level** replay/forking interface to reuse, below the `(message, commitment)` Fiat-Shamir wrapper.
  - Prototype the **fixing lemma**: outside named bad events (inner-hash collisions; a late first-evaluation preimage of an `h_i` already fixed in a combiner query), a selected `H_c` query fixes the surviving commitment `R_i` (security-model §7.2 step 4).

  **Go/no-go report.** On no-go, record why and move effort to 7.6 and the written proofs.
- **7.1 Games and adapter.**
  - Define the scheme as a VCVio signature algorithm over the three oracles.
  - Define all four games from modeling decision 5, and the relativized DL experiment.
  - Prove completeness and the full game adapter.
  - The paper lane reviews the definitions before 7.2 starts.
- **7.2 Theorem A_i (leaked key) → DL in 𝔾_i, for each surviving `i`.**
  - The reduction generates component `j` itself and gives the adversary `x_j`. This needs **no discrete-log hardness assumption on 𝔾_j**. It still needs `𝔾_j`'s stated algebra, honest independent key generation (SPEC N-X), sampling, serialization and efficient operations. It does **not** simulate a general `DL-O_j`; that is Theorem C.
  - **A_2 (P-521 survives)** uses the injective residue map, and is the first target.
  - **A_1 (secp256k1 survives)** needs a generalized fork/extraction theorem that requires distinct residues, or the lower-level replay theorem with extraction failures bounded afterwards.
- **7.3 Theorem B_i (adversarial companion key) → DL in 𝔾_i.** Game K_j, including a lemma that combines the `P_j* ≠ P_j` branch with fresh-message forgeries under the honest `P_j`, with its quantitative loss.
- **7.4 Theorem C_i (broken-group oracle).** Game B_j, relative to `DL_i^{DL-O_j}` (SPEC O-7). The reduction forwards oracle queries.
- **7.5 SUF-CMA variants.** Optional.
- **7.6 Attacks and the source-faithful variant** (runs in parallel from the start).
  - Search for attacks and counterexamples against each game, and against parameter or encoding variants: no key binding in the combiner, the source's `e = h(e_2, e_5)`, a challenge reduced to a smaller common domain, and `c_i = 0` handling.
  - Use toy-group experiments in `reference/` where they illuminate. A concrete forgery, or a separation between the source variant and SPEC v0.1, is a result to report. So is a proof that a variant is equivalent.
  - Map which theorems transfer to the source-derived variant and which do not.
  - **Freeze each variant's definition before experimenting.** The post uses a single `h`, gives the inner fields in inconsistent order, and leaves encodings open. Keep its shared-hash model unless a separation lemma justifies replacing it, list every normalization, and describe results as applying to that explicitly defined variant, never to an unspecified "exact" byte construction.
  - **Attack reports** name the variant, the game, the adversary's capabilities, reproducible inputs and how the resources needed scale. A toy-group forgery alone disproves nothing, because toy discrete logs are trivial. A reported attack must show a structural failure that survives beyond toy parameters.

**Deliverable floor:** 7.0, 7.1, A_2 and a precise documented gap (or result) for A_1. **Target:** A_1, A_2, B_1, B_2, and as much of C and 7.6 as can be done. Results are reported per surviving direction.

## Lanes for milestone 7

| Lane | Agent | Owns | Work |
|---|---|---|---|
| **Proof** | Codex `dual-curve-proof` (Herdr, new) | `security/` | 7.0–7.5 in Lean |
| **Paper / attacks** | Claude `dual-curve-ref` | `docs/security-model.md`, `docs/security-proof.md` (new), `reference/`, `vectors/` | Written proofs for each stage: game hops, bad events, bounds, closing security-model §7.5 gaps 1–2 as stages are attempted. Review of the 7.1 definitions. 7.6 attacks and variant analysis with toy experiments. |
| **Lean (core)** | Codex `dual-curve-lean` | core Lean | Core changes requested by the proof lane |
| **Parent** | Claude | this charter, SPEC, LANES, README, ASSUMPTIONS, RESULTS | Integration, reviews, commits and pushes |

**Disagreements.** When the written proof and the mechanization disagree, the formal statements, game definitions and adapter lemmas are reviewed first. A kernel-checked theorem can still formalize the wrong game. Either artifact is then corrected, and the change recorded.

## Rules

[AGENTS.md](../AGENTS.md) applies. VCVio is a pinned dependency, not a copy, except for small attributed adaptations under Apache-2.0. No `sorry`, `admit` or assumed security axiom. Hardness appears only as the success probability of an explicitly constructed reduction in a defined experiment.
