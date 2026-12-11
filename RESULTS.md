# Results

**As of 2026-12-10, SPEC v0.1.** Milestones 2–5 of the [charter](docs/charter.md) are complete: a typed executable construction, honest correctness, codec correspondence, special soundness, and the expected-rejection checks. **Both leaked-key reductions are kernel-checked.** A₁ recovers secp256k1 discrete logs when the P-521 key is leaked. A₂ recovers P-521 discrete logs when the secp256k1 key is leaked. Both bounds use the classical random-oracle model over abstract groups. The attacker-chosen companion key and broken-group oracle cases remain open. That is [milestone 7](docs/milestone-7-security-proofs.md). Its Stage 7.0 feasibility gate passed (GO), and its written proofs and attack analysis are drafted. See *Milestone 7 progress* below.

The parent re-ran the build, the checks and the tests independently. The lane reports have the details: [Proof/Implementation.md](Proof/Implementation.md) (Lean) and [reference/README.md](reference/README.md) (Python).

## Kernel-checked statements

Each statement is pinned in `StatementsCheck.lean`. `AxiomsCheck.lean` checks every exported `DCS` declaration (341) against `{propext, Classical.choice, Quot.sound}`, and fails the build on anything else.

| Theorem | Statement (informal) | Module |
|---|---|---|
| `honest_correctness` | Nonzero nonces: `verifyAlgebraic` accepts `sign`, for any deterministic transcript function | `Statements/Correctness.lean` |
| `honest_byte_correctness` | Nonzero secrets and nonces, inputs inside the length domain: checked signing succeeds and the byte verifier accepts the encoded signature | `Statements/Codec.lean` |
| `signature_roundtrip` | `decode ∘ encode = ok` | `Statements/Codec.lean` |
| `accepted_encoding_canonical` | Any accepted byte string is the encoding of what it decodes to (no malleable encodings) | `Statements/Codec.lean` |
| `byte_algebraic_correspondence` | After a successful decode, with non-identity keys and valid lengths, the byte verifier equals the algebraic verifier | `Statements/Codec.lean` |
| `extract_response`, `extract_secret` | Two response relations sharing one commitment, with challenge residues whose difference is nonzero: `extract_response` computes a scalar that opens the public key, and `extract_secret` recovers the specified `x` when the key is `x · G` | `Statements/Extraction.lean` |
| `toy_extraction_witness` | Those premises are satisfiable (toy groups) | `Statements/Witnesses.lean` |
| `fixed_hash_challenge_unique` | Two signatures that both verify under the same construction, keys, context and message, with equal reconstructed commitments, have equal challenges. So a distinct-challenge transcript pair with those shared inputs and commitments cannot come from two fixed-hash verifier acceptances. Extraction needs externally supplied challenges (forking). | `Statements/Extraction.lean` |
| `real_challenge_residue_collision` | The distinct challenges `0` and `n_1` have the same secp256k1 residue | `Statements/Witnesses.lean` |
| `real_second_reduction_identity` | P-521 reduction is the identity on 256-bit challenges | `Statements/Witnesses.lean` |
| `toy_prime_orders` | The toy group orders 65521 and 4294967291 are prime | `Statements/Witnesses.lean` |

These are algebraic and codec facts. None of them is an unforgeability result.

## Executed checks

The parent re-ran these on 2026-12-10, from the repository root:

```sh
LEAN_NUM_THREADS=8 lake build                                 # pass, warnings as errors in Checks and Tests
python3 -I -m unittest discover -s reference -p 'test_*.py'   # 35 tests pass
```

Toolchain `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All transitive pins are in `lake-manifest.json`. No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `@[extern]` appears in the project's Lean sources (source scan).

| Evidence | Kind | Coverage |
|---|---|---|
| 153 `#guard` checks transcribed from `vectors/` | runtime, inside the build | SHA-256 and tagged-hash known answers; toy suite: 5 valid signatures and all 46 expected rejections; real suite: envelope, codec and challenge reduction (no curve arithmetic in Lean) |
| Independent Python reference (`reference/`) | runtime | Written from SPEC alone. Checked against NIST FIPS 180-4 examples, SEC 2 v2.0 parameters, all BIP340 test vectors, and `openssl` public keys. Generates `vectors/` (toy: 5 positive, 46 negative; real: 5 positive, 55 negative) |
| Additional Lean guards | runtime | Real-order boundary scalars, truncation and extension, substitutions, wrong message/context/key/suite, rejection precedence, the length domain tested by declared length |

Runtime tests and kernel-checked statements are separate evidence. The Lean SHA-256 is tested against known answers, not proved equal to FIPS 180-4.

## Security status

From [docs/security-model.md](docs/security-model.md) (draft, every claim labelled):

- **Hybrid claim** (unforgeable while either curve survives): **open**. A forking-reduction sketch exists [argued], with its gaps listed. It assumes discrete log in the surviving group stays hard even for an adversary that can take discrete logs in the broken group (SPEC O-7), which is unproved.
- **O-1, the 32-byte challenge:** no attack found. With P-521 surviving, challenge guessing costs about 2^256, against discrete log at about 2^260 [argued].
- **Comparison baseline:** two concatenated independent signatures meet the one-curve-broken game only if each signature covers both public keys [argued].

## Milestone 7 progress

**Stage 7.0, feasibility: GO** ([security/REPORT.md](security/REPORT.md); Codex review APPROVED).

- `security/` is a separate Lake package. It pins VCVio `f1e63c78` with the same Lean and Mathlib versions; all 14 manifest entries are recorded.
- The required VCVio targets build in about 84 s with `LEAN_NUM_THREADS=8`. `security/.lake` takes about 7.9 GB, mostly Mathlib and dependency sources.
- The axiom audit walks 351 roots and 38,772 reachable declarations. The union is exactly `{propext, Classical.choice, Quot.sound}`, and this covers `Schnorr.signature_euf_cma` and the replay-fork modules. The 80 runtime attributes found (`extern`/`implemented_by`) are inventoried in [RUNTIME-AUDIT.md](security/RUNTIME-AUDIT.md). None is a VCVio cryptographic backend.
- Kernel-checked deterministic fixing lemmas, over finite traces: `preimage_before`, `selected_query_fixes_input`, `shared_prefix_fixes_commitment` (`security/DualCurveSecurity/Fixing.lean`). Outside named bad events (cache inconsistency, inner collision, late first preimage), a selected combiner query fixes the surviving commitment across a shared prefix. These are **not** yet connected to VCVio oracles, SPEC encodings or game success. No probability bound is proved.
- The parent re-ran `LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks` from `security/`: pass.

**Stage 7.1: games and SPEC adapter** ([security/STAGE71.md](security/STAGE71.md); Codex review APPROVED; Reference definition review: agree, no blocking deviation).

- The scheme is defined as a VCVio `SignatureAlg` over three independent lazily sampled oracles, with nonzero independent keys and nonces.
- The games EUF-CMA, L_j, K_j (companion key chosen after adaptive queries) and B_j (with a companion discrete-log oracle) are defined, together with the plain and relativized DL experiments.
- An exact adapter ties the scheme to the core SPEC v0.1 construction at the real orders, including all four success probabilities.
- Also proved: H-ROM completeness, encoding injectivity, and the nonzero-sampling simulation lemmas.
- Axiom audit: 719 roots and 39,727 declarations, only the three standard axioms.
- **No reduction or security bound yet**: that is Stage 7.2. The replay schedule is agreed: VCVio's contextual fork on fresh, unprogrammed `H_c` misses.

**Scalar-order primality, kernel-checked** ([OrderPrimality.lean](security/DualCurveSecurity/OrderPrimality.lean)).

- `OrderPrimality.prime_n₁` proves `Nat.Prime DCS.RealEnvelope.n₁` for the secp256k1 scalar order. `prime_n₂` proves the corresponding statement for P-521. Mathlib checks the Lucas witnesses recursively against the exact integers in `Scheme/Toy.lean`.
- The six `_certified` corollaries of A₁ and A₂ use these proofs. The central statement checks compare their full types with the original interfaces after supplying both `Fact` arguments. Identifying the modeled point groups with concrete elliptic curves remains open.

**Theorem A₂, kernel-checked** ([security/STAGE72.md](security/STAGE72.md); skeptical Codex review APPROVED; Reference correspondence review AGREE, nothing dropped).

- `SecondReduction.theorem_A₂_queries`: in game L₁ (the secp256k1 secret key is given to the adversary; P-521 survives), with `a = (ε − δ₂)₊`, an explicit solver wins the ordinary P-521 discrete-log experiment with probability at least `a·(a/Qᶜ_A − 2^-256)₊`, for `Qᶜ_A > 0`. `theorem_A₂_zero_queries` gives `ε ≤ δ₂` when there are no adversarial combiner queries.
- `error₂` equals the written `δ₂ = Q_S(1/n₂ + q₂/(n₂−1) + q_c/M) + q₂(q₂−1)/2M + q₂q_c/M + 1/M`, term for term, with `q₂ = Q²_A+Q_S+1`, `q_c = Qᶜ_A+Q_S+1` and `M = 2^256`.
- `theorem_A₂_with_budget`: the solver makes at most `2(7N+6)` bounded integer draws for an adversary bounded by `N`. Its running time is not mechanized; table bookkeeping is polynomial.
- The certified forms supply both scalar-order facts. The structural query bounds, abstract group and encoding laws, and classical three-oracle model still apply.
- At the original A₂ checkpoint, a clean worktree build of `DualCurveSecurity SecurityChecks` passed. The axiom audit covered 1,672 roots and 41,214 dependencies, using only `propext`, `Classical.choice` and `Quot.sound`. The source scan passed.

**Theorem A₁, kernel-checked** ([security/STAGE72-A1.md](security/STAGE72-A1.md), [certified corollaries](security/DualCurveSecurity/FirstCorollariesCertified.lean)).

- `FirstReduction.theorem_A₁_queries_certified` applies to game L₂. The adversary receives the honest P-521 secret, and ε is its forgery probability. For a positive combiner-query bound `Qᶜ_A`, put `a = (ε − δ₁)₊`. The explicit solver wins the ordinary secp256k1 DL experiment with probability at least `a·(a/Qᶜ_A − 2/M)₊`. The fork penalty is `2/2^256` because each secp256k1 residue has at most two raw challenges.
- `error₁` is `δ₁ = Q_S(1/n₁ + q₁/(n₁−1) + q_c/M) + q₁(q₁−1)/(2M) + q₁q_c/M + 1/M`, with `q₁ = Q¹_A+Q_S+1`, `q_c = Qᶜ_A+Q_S+1`, and `M = 2^256`. The structural bounds count adversarial H₁, combiner and signing queries.
- `theorem_A₁_zero_queries_certified` gives `ε ≤ δ₁` for `Qᶜ_A = 0`. `theorem_A₁_with_budget_certified` bounds the solver by `2(7N+6)` bounded integer draws, including failed branches, when the adversary makes at most `N` primitive queries including private draws.
- Both directions use ordinary DL in the surviving group, independent nonzero honest keys, abstract groups with generator and encoding laws, and three independent classical random oracles. The attacker-chosen key and broken-group oracle reductions, SUF-CMA, concrete curve correctness, bit security and quantum security remain open or out of scope.

**Lemma F, kernel-checked** (PR #7, [ResidueFork.lean](security/DualCurveSecurity/ResidueFork.lean); Codex review approved).

- `le_prEvent_residueFork`: VCVio's contextual fork succeeds with distinct residues with probability at least `acc·(acc/q − μ/M)`, where `μ` bounds the residue fibers.
- `secp256k1_fiber_le_two`: each secp256k1 residue has at most two 32-byte challenges, so `μ/M = 2/2^256` (`le_prEvent_secp256k1_residueFork`).
- The fork probability bound uses VCVio's `PathCfReachable` hypothesis, which `FirstReduction.main_pathCfReachable` discharges for the A₁ solver. The axiom audit covers all declarations in the module.

**Written proofs and attacks** ([docs/security-proof.md](docs/security-proof.md); Codex review APPROVED after 4 rounds). This paragraph summarizes the **[argued]** evidence. The kernel-checked counterparts for Lemma F and the leaked-key games appear above.

- Game definitions EUF-CMA, L_j, K_j, B_j and the relativized DL experiments, for Stage 7.1.
- A residue-aware forking lemma ("Lemma F"), which replaces VCVio's every-distinct-challenge special soundness for secp256k1.
- Written proofs of Theorem A_i (leaked companion key ⇒ DL in the surviving group) and B_i (adversarial companion key), with fork term `1/M` for P-521 surviving and `2/M` for secp256k1 surviving (`M = 2^256`).
- Assumption O-7 ([§9](docs/security-proof.md#9-assumption-o-7-what-a-one-curve-broken-claim-needs)): only the broken-oracle game C_i needs the relativized DL assumption. A_i and B_i need only ordinary DL in the surviving group. In the generic-group model a DL oracle for one group gives no advantage in an independent group of a different prime order. A correlated break of both curves remains the realistic open risk.
- Plain reading of the bounds ([§10](docs/security-proof.md#10-plain-reading-of-the-bounds)): the forking loss matches ordinary Schnorr's. With P-521 surviving, the bound is limited by `q²/2^256` terms from the 256-bit hashes, not by the fork. The numbers there are illustrative, not bit-security claims.
- Frozen variants and reproducible attack reports (`reference/attacks.py`, `reference/variants.py`):
  - challenge guessing and companion grinding cost about `2^b` for a `b`-bit challenge, measured on truncated challenges. The 2^256 cap for V0 is real, whichever curve survives;
  - no separation was found between the source-derived variant VSRC and SPEC v0.1 in the L, K and B games (real suite);
  - reducing the challenge to a common domain (VRED) does not help the secp256k1 direction;
  - the zero-residue forgery is toy-only, costing about 2^255 in the real suite.

## Certified A₁ and A₂ integration checks

The central audit covered **2,321 roots and 42,433 type/value dependencies**. Its exact axiom union was `{propext, Classical.choice, Quot.sound}`. The runtime inventory contained 64 `extern` and 26 `implemented_by` entries. The preceding A₁ checkpoint covered 2,311 roots and 42,041 dependencies. [A₁ audit](security/RUNTIME-AUDIT-A1.md)

The integration was validated on base `9f1fe9faecd046649938f78d413f0a8cc0e27d28` with the certified A₁ module, umbrella and check changes in this revision. Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, VCVio `f1e63c780de398fb62206dd5890f27e1ad64e0e6`. Wall times include cached dependencies.

| Directory | Command | Result |
|---|---|---|
| `security/` | `LEAN_NUM_THREADS=8 lake build DualCurveSecurity SecurityChecks` | Passed, 8,249 jobs including cache hits, 41.83 s |
| `security/` | `LEAN_NUM_THREADS=8 lake env lean AxiomsCheck.lean` | Passed, 5.54 s. Same central audit counts as the build. |
| root | `LEAN_NUM_THREADS=8 lake build` | Passed, 6,408 jobs including cache hits, 1.02 s |
| root | `python3 -I -m unittest discover -s reference -p 'test_*.py'` | 54 runtime tests passed in 6.692 s |
| root | `python3 -I reference/gen_vectors.py --check` and `python3 -I Proof/import_vectors.py --check` | Both vector checks passed |
| root | `python3 -I .github/scripts/check_lean_sources.py` | Passed, 152 tracked Lean files |
| root | `python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'` | 4 scanner tests passed |

## Not done

- Attacker-chosen companion key, broken-group oracle and strong-unforgeability reductions (milestone 7).
- Real secp256k1/P-521 arithmetic in Lean.
- A SHA-256 refinement proof.
- Concrete security, constant time, nonce generation.
- Anything quantum: both curves fall to Shor.
