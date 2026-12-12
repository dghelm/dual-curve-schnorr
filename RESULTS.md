# Results

**As of 2026-12-11, SPEC v0.1.** Milestones 2–5 cover the executable construction, honest correctness, codec correspondence, special soundness and expected-rejection checks. **Lean checks the six EUF-CMA reductions and their six SUF-CMA counterparts in Stages 7.2–7.5** over abstract groups in the classical random-oracle model. A₁/A₂ handle a leaked companion key and B₁/B₂ allow the attacker to choose the companion verification key. Both families reduce forgery to ordinary discrete log in the surviving group. C₁/C₂ and SUF-B handle a broken companion group and reduce forgery to DL_i relative to the companion-DL oracle (O-7, [open]). [Milestone 7 progress](#milestone-7-progress)

The build, checks and tests were re-run independently of the agents that wrote them. Details: [Proof/Implementation.md](Proof/Implementation.md) (Lean) and [reference/README.md](reference/README.md) (Python).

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

- **Hybrid claim** (unforgeable while either curve survives) is **open** for the real curves. C₁ and C₂ give kernel-checked reductions to DL_i relative to the companion-DL oracle (O-7, [open]). Whether the surviving discrete log remains hard with access to that oracle is an assumption.
- **O-1, the 32-byte challenge:** no attack found. With P-521 surviving, challenge guessing costs about 2^256, against discrete log at about 2^260 [argued].
- **Comparison baseline:** two concatenated independent signatures meet the one-curve-broken game only if each signature covers both public keys [argued].

## Milestone 7 progress

**Current state.** Every row is kernel-checked in the classical random-oracle model over abstract prime-order groups, in both directions (`i` = surviving curve), for EUF-CMA and SUF-CMA in games L (leaked companion key), K (attacker-chosen companion key) and B (broken companion group). Fork shape: `a·(a/q − μᵢ/2²⁵⁶) ≤ Pr[solver wins]` with `a = ε − δᵢ`, `μ₁ = 2`, `μ₂ = 1`. Only `propext`, `Classical.choice` and `Quot.sound` occur.

| Construction | L, K target | B target | Simulation error `δᵢ` | Lean |
|---|---|---|---|---|
| SPEC v0.1 (nested, keyed combiner) | ordinary DLᵢ | DLᵢ relative to the companion-DL oracle (O-7) | security-proof §4 `δᵢ`; SUF adds `q_j(q_j−1)/2M` | `First*`, `Second*`, `Companion/`, `Broken/`, `Strong/` |
| VSRC (post 1 as written) | ordinary DLᵢ | relative (O-7) | `qs(1/nᵢ + q_h/(nᵢ−1) + q_h/M) + q_h(q_h−1)/2M + 1/M`, `q_h = qa+3qs+3`; SUF the same | `Source/` |
| VFLAT (flat hash, post 5) | ordinary DLᵢ | relative (O-7) | `qs(1/nᵢ + (qa+qs+1)/(nᵢ−1)) + 1/M`; SUF the same | `Flat/` |
| VFLATSRC (post 5 literally) | ordinary DLᵢ | relative (O-7) | same as VFLAT | `FlatSource/` |

The entries below are the chronological record. File and test counts in them are as of each checkpoint.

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
- Both directions use ordinary DL in the surviving group, independent nonzero honest keys, abstract groups with generator and encoding laws, and three independent classical random oracles.

**Theorems B₂ and B₁, kernel-checked.** In game Kⱼ the adversary receives the companion secret and can request signatures under the honest pair. It returns a companion key, message and signature. Verification uses the returned key. A valid forgery wins if that key changed or the message is fresh. [Stage 7.3 report](security/DualCurveSecurity/Companion/REPORT.md)

- `Companion.Second.theorem_B₂_queries_certified` (K₁, P-521 survives) and `Companion.First.theorem_B₁_queries_certified` (K₂, secp256k1 survives) give ordinary DL solvers for the surviving group. If ε is the game advantage, `a = (ε − δᵢ)₊` and the adversarial combiner budget `Qᶜ_A > 0`, success is at least `a · (a/Qᶜ_A − μᵢ/M)₊`. With zero combiner queries, `ε ≤ δᵢ`.
- For both Bᵢ and Cᵢ, let `M = 2^256`, `qᵢ = Qⁱ_A + Q_S + 1` and `q_c = Qᶜ_A + Q_S + 1`. The simulation error is `δᵢ = Q_S(1/nᵢ + qᵢ/(nᵢ−1) + q_c/M) + qᵢ(qᵢ−1)/(2M) + qᵢ q_c/M + 1/M`. The fork penalties are `μ₂/M = 1/2^256` for P-521 and `μ₁/M = 2/2^256` for secp256k1, where Lemma F accounts for distinct raw challenges with the same residue.
- Given a bound N on total adversary queries including private draws, each B solver uses at most `2(7N+6)` bounded integer draws, including failed replay branches. The Stage 7.3 audit covered 2,637 roots and 42,788 type/value dependencies, with only `propext`, `Classical.choice` and `Quot.sound`.

**Theorems C₂ and C₁, kernel-checked.** In game Bⱼ the adversary also gets an oracle for arbitrary companion-group discrete logs. The reduction is to **DL_i relative to the companion-DL oracle (O-7, [open])**. [C₂ statements](security/DualCurveSecurity/Broken/SecondTheorem.lean), [C₁ statements](security/DualCurveSecurity/Broken/FirstTheorem.lean)

- `Broken.Second.theorem_C₂_queries_certified` (B₁, P-521 survives) and `Broken.First.theorem_C₁_queries_certified` (B₂, secp256k1 survives) give the same lower bound `a · (a/Qᶜ_A − μᵢ/M)₊` in `relativeDLExperiment`, with ε measured in `brokenExperiment`. The solvers forward companion-DL calls during the first run and replay. C₁ filters for distinct residues modulo n₁ before extraction. With zero combiner queries, `ε ≤ δᵢ`.
- The certified budget corollaries give at most `2(7N+6)` primitive draws and `2qO` companion-DL calls if N bounds all adversary queries and qO bounds its companion-DL queries. The probability inequality itself is independent of qO.
- All twelve B and C query, zero-query and budget corollaries discharge both order-primality facts. The bounds count oracle calls. Running time, concrete curve and codec correspondence, concrete bit security and quantum security are outside these results. O-7 remains open for the real curves.

**Integration audit for B₂/B₁ and C₂/C₁.** The security umbrella imports both theorem families. The central audit traversed **2,749 roots and 42,911 type/value dependencies** and found exactly `{propext, Classical.choice, Quot.sound}`. The runtime inventory counted 64 `extern` and 26 `implemented_by` attributes. The separate C check covered 121 declaration roots, including private helpers. [Central audit](security/AxiomsCheck.lean), [C checks](security/DualCurveSecurity/Broken/Checks.lean)

Validation used the rebased proof `3c85839` on `9b5cae4` with the umbrella imports in this revision, Lean 4.36.0 and warm caches. From `security/`, with `LEAN_NUM_THREADS=8` and the shared build lock, `lake build DualCurveSecurity SecurityChecks` passed (8,379 jobs including cache hits, 7.35 s) and `lake env lean AxiomsCheck.lean` passed (5.10 s). The root `lake build` passed (6,408 jobs, 3.34 s). The 54 reference tests, both vector checks, the source scan of 217 Lean files and all four scanner tests passed.

**Stage 7.5, strong unforgeability (SUF-CMA), kernel-checked.** Each of L, K and B has two theorem families, with secp256k1 (i = 1) or P-521 (i = 2) surviving. Freshness tests the exact message (including context) and canonical signature bytes against the signing replies. This allows a fresh signature on a previously signed message. K and B also accept a valid forgery under a changed companion key. [Six public statements and certified corollaries](security/DualCurveSecurity/Strong/REPORT.md)

- SUF-L and SUF-K reduce to ordinary DLᵢ. SUF-B reduces to **DL_i relative to the companion-DL oracle (O-7, [open])** and forwards companion-DL queries in both runs.
- For surviving group i and companion j, the simulation error is `δStrong_i = error_i + q_j(q_j−1)/(2M)`, with `M = 2^256`. Here `error_i` is the EUF simulation error given above. SUF additionally bounds companion-inner Hⱼ queries by `qa_j`. The count `q_j = qa_j + qs + 1` includes signing and final verification. [Lean error definitions](security/DualCurveSecurity/Strong/Errors.lean)
- For SUF game advantage ε, let `a = (ε − δStrong_i)₊`. With positive adversarial combiner budget `qaC`, solver success is at least `a · (a/qaC − μᵢ/M)₊`. The fork penalties remain `μ₁/M = 2/2^256` and `μ₂/M = 1/2^256`. At zero combiner queries, `ε ≤ δStrong_i`.
- Each solver uses at most `2(7N+6)` primitive draws if N bounds all adversary queries, including private draws. SUF-B also uses at most `2qO` companion-DL calls if qO bounds the adversary’s service queries. These are pathwise counts, including failed replay branches. Concrete running time and real-curve hardness remain outside the checked statements.

**Central SUF integration audit.** With `DualCurveSecurity.Strong.All` exported by the umbrella, the central audit traversed **3,322 roots and 43,586 type/value dependencies**. Its axiom union was exactly `{propext, Classical.choice, Quot.sound}`. It inventoried 90 runtime attributes. [Central audit](security/AxiomsCheck.lean)

Validation used base `63e7af726c34037af686e1d5c2b31ffcd53788cb` with the umbrella import in this revision, Lean 4.36.0 and cached dependencies. The Lean commands ran serially under the shared lock with `LEAN_NUM_THREADS=8`.

| Directory | Command | Result |
|---|---|---|
| `security/` | `lake build DualCurveSecurity SecurityChecks` | Passed, 8,541 jobs including cache hits, 32.30 s |
| `security/` | `lake env lean AxiomsCheck.lean` | Passed, 5.17 s, same central audit counts |
| root | `lake build` | Passed, 6,408 jobs including cache hits, 0.94 s |
| root | `python3 -I -m unittest discover -s reference -p 'test_*.py'` | 64 runtime tests passed |
| root | `python3 -I reference/gen_vectors.py --check` and `python3 -I Proof/import_vectors.py --check` | Both passed |
| root | `python3 -I .github/scripts/check_lean_sources.py` and `python3 -I -m unittest discover -s .github/scripts -p 'test_*.py'` | Source scan passed for 298 tracked Lean files, and all four scanner tests passed |

**VSRC, the literal post-1 construction: all six games kernel-checked** (PRs #24, #26, #29, #31; [report](security/DualCurveSecurity/Source/Reduction/REPORT.md)). VSRC uses one untagged byte-addressed random oracle for every hash role and the keyless 64-byte combiner `e = h(e₁ ‖ e₂)` (frozen in [attacks-and-variants §2](docs/attacks-and-variants.md#2-frozen-variants)).

- `Source.Reduction.First/Second.theorem_B₁/B₂` (game K) and `Source.Reduction.First/Second.theorem_A₁/A₂` (game L) reduce forgery to **ordinary DLᵢ** in the surviving group. With `q_h = qa + 3qs + 3` counting every shared-oracle call, `δᵢ = qs(1/nᵢ + q_h/(nᵢ−1) + q_h/M) + q_h(q_h−1)/(2M) + 1/M` and `a = (ε − δᵢ)₊`, the solver wins with probability at least `a(a/(qb+1) − μᵢ/M)₊` (μ₁ = 2, μ₂ = 1).
- One combined birthday term covers inner collisions, companion collisions and late preimages. The real point widths keep inner inputs and 64-byte combiner inputs apart, so the argued `+2/M` shared-hash term is not needed.
- Query, zero-query, budget (`2(8N+7)` draws) and `_certified` corollaries in both directions. The central audit covers 4,706 roots and 45,158 dependencies with only `propext`, `Classical.choice` and `Quot.sound`.
- **C and SUF for VSRC, kernel-checked** (PR #31). `Source.Broken.*` C₁/C₂ reduce to **DLᵢ relative to the companion-DL oracle (O-7, [open])**; the solver forwards at most `2qO` companion-DL calls. SUF-L/K/B use the exact signing-reply log and pay the **same** `δᵢ` as L/K: the single shared-oracle birthday term already covers the companion collision that SPEC v0.1's SUF pays separately. SUF-L/K reduce to ordinary DLᵢ, SUF-B to DLᵢ relative to the companion-DL oracle. All eight families have query, zero-query, budget and `_certified` forms in both directions. Central audit: 4,833 roots and 45,307 dependencies, only `propext`, `Classical.choice` and `Quot.sound`.

**VFLAT, the flat challenge from post 5: all six games kernel-checked** (PRs #34, #35, #36; [report](security/DualCurveSecurity/Flat/Reduction/REPORT.md)). VFLAT is SPEC v0.1 with the nested challenge replaced by one tagged hash, `e = H_{SID‖"/flat"}(ser₁R₁ ‖ ser₂R₂ ‖ ser₁P₁ ‖ ser₂P₂ ‖ M)`. It was frozen in [attacks-and-variants §2](docs/attacks-and-variants.md#2-frozen-variants) before any experiment, and its transfer was first argued in [§9](docs/attacks-and-variants.md#9-the-flat-challenge-vflat-post-5).

- `Flat.Reduction.First/Second.theorem_B₁/B₂` (game K) and `theorem_A₁/A₂` (game L) reduce forgery to **ordinary DLᵢ**. With `q_f = qa + qs + 1`, `δ_flat,i = qs(1/nᵢ + q_f/(nᵢ−1)) + 1/M` and `a = (ε − δ_flat,i)₊`, the solver wins with probability at least `a(a/(qb+1) − μᵢ/M)₊` (μ₁ = 2, μ₂ = 1). `qa` counts every adversary flat-hash request, and `qa ≤ qb + 1`.
- The loss has **no inner-collision, late-preimage, programming-conflict or companion term**. A forgery whose flat input was programmed by signing is excluded deterministically: injective parsing of the input plus canonical bytes give the honest keys and an already-logged pair. With P-521 surviving the bound matches single P-521 Schnorr with a 256-bit challenge ([concrete bounds](docs/concrete-bounds.md)).
- `Flat.Broken.First/Second.theorem_C₁/C₂` and `theorem_suf_B₁/B₂` reduce to **DLᵢ relative to the companion-DL oracle (O-7, [open])**, forwarding at most `2qO` companion-DL calls. `Flat.Strong.First/Second.theorem_suf_L/K` reduce to ordinary DLᵢ. Every SUF game has the **same** `δ_flat,i` as EUF.
- All families have query, zero-query, budget (`2(4N+3)` primitive draws; running time argued) and `_certified` forms in both directions. Central audit after PR #36: 5,741 roots and 46,313 dependencies, only `propext`, `Classical.choice` and `Quot.sound`.
- **VFLATSRC, kernel-checked** (PR #39; [report](security/DualCurveSecurity/FlatSource/REPORT.md)). Post 5 read literally: `e = SHA-256(ser₁R₁ ‖ ser₂R₂ ‖ ser₁P₁ ‖ ser₂P₂ ‖ m)`, untagged, `ctx` empty. `FlatSource.{First,Second}` give all six EUF/SUF L/K/B families in both directions, with twelve `_certified` forms. Each reuses VFLAT's `δ_flat,i`, fork term and original `qa`/`qs` through an exact experiment equality (injective routing of every raw hash input, filtered signing log). Only query-bound forms are lifted. Interactions with other protocols that use plain, untagged SHA-256 are outside these games and out of scope. Central audit: 6,025 roots and 46,604 dependencies, only `propext`, `Classical.choice` and `Quot.sound`.
- **Scope.** Real suite only. The toy suite remains **[argued]**. The source author expects nested and flat to be equivalent and gives readability as the reason for nesting ([post 6](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/6), an expert claim). In these results the proved bounds differ. Part of the difference is real but impractical: R8 costs about `2^256/q_S` and wins SUF in L/K/B against both nested forms and VSRC's changed-key K/B games; VFLAT is immune. For v0.1 EUF no attack is known ([attacks-and-variants §10](docs/attacks-and-variants.md#10-o-2-tightness-do-the-nested-birthday-terms-reflect-an-attack)).

**Stage 7.6, attacks and variants [argued].** The study found no break of VSRC, the frozen post-1 variant with range checks, among the strategies examined. Transfers of the SPEC bounds to VSRC and VFLAT were first **[argued]** here; both are now kernel-checked (above). Apart from R8 (below), the only structural attacks found that survive real parameters are on two weakened variants. VTRUNC(b) admits challenge guessing in about `2^b` trials. VNORANGE admits scalar aliases that break SUF only. The later O-2 study (§10) adds R8: a companion-digest hit at about `2^256/q_S` hash evaluations, which wins SUF in L/K/B against v0.1 and VSRC and a changed-key K/B game against VSRC **[argued]**, demonstrated at 16-bit digests **[demo]**. [Attacks and variants](docs/attacks-and-variants.md)

**Lemma F, kernel-checked** (PR #7, [ResidueFork.lean](security/DualCurveSecurity/ResidueFork.lean); Codex review approved).

- `le_prEvent_residueFork`: VCVio's contextual fork succeeds with distinct residues with probability at least `acc·(acc/q − μ/M)`, where `μ` bounds the residue fibers.
- `secp256k1_fiber_le_two`: each secp256k1 residue has at most two 32-byte challenges, so `μ/M = 2/2^256` (`le_prEvent_secp256k1_residueFork`).
- The fork probability bound uses VCVio's `PathCfReachable` hypothesis, which `FirstReduction.main_pathCfReachable` discharges for the A₁ solver. The axiom audit covers all declarations in the module.

**Written proofs and attacks** ([docs/security-proof.md](docs/security-proof.md); Codex review APPROVED after 4 rounds). This paragraph summarizes the **[argued]** evidence. The kernel-checked counterparts for Lemma F and the leaked-key, adversarial-companion and broken-companion games appear above.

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

- Establishing the real-curve hardness assumption O-7.
- Real secp256k1/P-521 arithmetic in Lean.
- A SHA-256 refinement proof.
- Concrete security, constant time, nonce generation.
- Anything quantum: both curves fall to Shor.
