# Written security proofs and attack analysis (milestone 7)

Owner: paper/attacks lane (`dual-curve-ref`). Draft of 2026-12-10, against [SPEC](../SPEC.md) v0.1 and the [milestone 7 charter](milestone-7-security-proofs.md). This file provides:

1. The written game definitions that the Proof lane's Stage 7.1 Lean games should match (§2).
2. A residue-aware forking lemma (§3).
3. Written proofs of Theorem A_2 and Theorem A_1 (§4).
4. Sketches for B_i and C_i (§5), with anticipated Lean-shaped statements in §4.0.
5. The frozen variant definitions, attack reports and a transfer map for Stage 7.6 (§6–§8).

## Labels

- **[proved]** A kernel-checked Lean statement proves it. The statement is cited by name, and its build is recorded in RESULTS.md. Statements not yet recorded there are marked *pending*; none is at present.
- **[argued]** A written argument in this file supports it. No machine has checked that argument. Literature is cited from memory and is not captured in this repository.
- **[open]** Neither of the above.
- **[expert claim]** A published statement by a named expert, quoted verbatim with a link to the post (see [sources](sources.md)). It records an opinion and carries no argument or proof here. It never upgrades another label, and nothing in this document depends on it.

**Nothing in this file is [proved] beyond the cited Lean statements.** Theorem A_2 (§4) is **[proved]**: `SecondReduction.theorem_A₂` and its corollaries, recorded in RESULTS.md (PR #10) with the build record in [security/STAGE72.md](../security/STAGE72.md). Theorem A_1 (§4) is **[proved]**: `FirstReduction.theorem_A₁` and its corollaries, recorded in RESULTS.md (PR #14) with the build record in [security/STAGE72-A1.md](../security/STAGE72-A1.md). Lemma F (§3) is **[proved]** under VCVio's `PathCfReachable` premise: `le_prEvent_residueFork` and `le_prEvent_secp256k1_residueFork` in `security/DualCurveSecurity/ResidueFork.lean` (RESULTS.md, PR #7). Every other theorem in §4–§5 is **[argued]** until the Proof lane mechanizes it. Runtime experiments (§7) are measurements on specific inputs. They are never proofs.

## 1. Setting and notation

- For `i ∈ {1, 2}`: a cyclic group `𝔾_i` of prime order `n_i`, a generator `G_i`, scalars `F_i = ℤ/n_iℤ` and `F_i^× = F_i \ {0}`. The groups are abstract. Real-curve correctness is not claimed.
- `ser_i : 𝔾_i \ {O} → {0,1}^{w_i}` is injective with a fixed width. The **inner input** is `u_i(R, P, ctx, m) = ser_i R ‖ ser_i P ‖ M(ctx, m)`, where `M` is the SPEC §4.2 message block. `u_i` is injective in `(R, P, ctx, m)`, because the point widths are fixed and both variable fields carry length prefixes. **[argued]**
- **Domain** `𝒟`: the `(ctx, m)` allowed by SPEC §4.2. Sign returns `⊥` outside `𝒟`, and Verify rejects there.
- **Oracles** (H-ROM): `H_1`, `H_2` and `H_c` are independent, lazily sampled random functions into `{0,1}^256`. Write `M := 2^256`.
- **Residue maps** `φ_i : {0,1}^256 → F_i`, with `φ_i(e) = int_be(e) mod n_i`. The **maximum fiber** is `μ_i := max_r |φ_i^{-1}(r)|`.
  - Real suite: `μ_2 = 1`, because `n_2 > M` and `φ_2` is injective (`DCS.real_second_reduction_identity`, **[proved]** (RESULTS.md)). `μ_1 = 2`, because `n_1 < M < 2n_1` (`DCS.real_challenge_residue_collision` exhibits a fiber of size 2, **[proved]** (RESULTS.md); the bound `μ_1 ≤ 2` is **[argued]**, by counting). `reference/test_variants.py::TestResidueFibers` checks these inequalities on the real orders.
  - For any fixed `r`, `Pr_{e ← {0,1}^256}[φ_i(e) = r] ≤ μ_i / M`.
- **Transcript** `T(R_1, R_2, P_1, P_2, ctx, m)`: `h_i = H_i(u_i(R_i, P_i, ctx, m))`, then `e = H_c(X)` with **combiner input** `X = ser_1 P_1 ‖ ser_2 P_2 ‖ h_1 ‖ h_2`.

**Sign**`(x_1, x_2, ctx, m)`:

1. If `(ctx, m) ∉ 𝒟`, return `⊥`.
2. Sample `k_i ← F_i^×` and set `R_i = k_i G_i`.
3. Compute `e = T(R_1, R_2, P_1, P_2, ctx, m)` and `c_i = φ_i(e)`.
4. Set `s_i = k_i + c_i x_i` and return `σ = (s_1, s_2, e)`.

**Verify**`(P_1, P_2, ctx, m, σ)` is SPEC §7 steps 1–6. In the abstract setting the keys are already decoded group elements, so step 3 becomes `P_i ≠ O`. Verify accepts iff
- `s_i ∈ F_i` (canonical encoding),
- `(ctx, m) ∈ 𝒟`,
- `R'_i := s_i G_i − c_i P_i ≠ O` for both `i`, and
- `T(R'_1, R'_2, P_1, P_2, ctx, m) = e` as bytes.

**Query accounting** (modeling decision 1). Two different counts are used.

- **Definitions** `q_1`, `q_2`, `q_c` bound the number of *distinct inputs* at which `H_1`, `H_2` and `H_c` are defined at the end of the experiment. That includes points defined by the adversary, by the signing oracle or its simulation (including programming), and by the final verification. All probability bounds use these counts.
- **Evaluations** `Q_1`, `Q_2`, `Q_c ≥ q_1, q_2, q_c` count every oracle call, repeats included. Only the cost account (§4.5) uses them, because repeated queries cost table lookups without defining new points.
- The forking index set is the set of **fresh, unprogrammed** `H_c` definitions. There are at most `q_c` of them, and each consumes one `ρ_t` (§4.1).
- `q_S` (written `Q_S` in §4) bounds the signing queries.

The Lean interface should keep these three notions separate.

## 2. Game definitions (for Stage 7.1)

Throughout, `i` is the surviving index and `j = 3 − i`. In each game the challenger samples `x_1 ← F_1^×` and `x_2 ← F_2^×` independently (SPEC §6, N-X), and sets `P_1 = x_1 G_1` and `P_2 = x_2 G_2`. All oracle tables start empty.

```
Initialize: Q ← ∅;  S ← ∅;  oracle tables empty.

Oracle Sign(ctx, m):                       Oracle DL-O_j(Y):   (game B_j only)
  if (ctx, m) ∉ 𝒟: return ⊥                  return the unique y ∈ F_j with y·G_j = Y
  k_1 ← F_1^×;  k_2 ← F_2^×
  R_1 ← k_1·G_1;  R_2 ← k_2·G_2
  e ← T(R_1, R_2, P_1, P_2, ctx, m)           (evaluates H_1, H_2, H_c)
  s_1 ← k_1 + φ_1(e)·x_1;  s_2 ← k_2 + φ_2(e)·x_2
  Q ← Q ∪ {(ctx, m)};  S ← S ∪ {(ctx, m, (s_1, s_2, e))}
  return (s_1, s_2, e)
```

| Game | Adversary input | Oracles | Output | Win condition |
|---|---|---|---|---|
| **EUF-CMA** | `P_1, P_2` | `H_1, H_2, H_c`, Sign | `(ctx*, m*, σ*)` | `Verify(P_1, P_2, ctx*, m*, σ*)` and `(ctx*, m*) ∉ Q` |
| **L_j** (leaked key) | `P_1, P_2, x_j` | as EUF-CMA | `(ctx*, m*, σ*)` | as EUF-CMA |
| **K_j** (adversarial companion) | `P_1, P_2, x_j` | as EUF-CMA | `(P_j*, ctx*, m*, σ*)`, with `P_j* ∈ 𝔾_j \ {O}` | `Verify` under the pair with `P_i` honest and `P_j*` in slot `j`, and `P_j* ≠ P_j ∨ (ctx*, m*) ∉ Q` |
| **B_j** (broken group) | `P_1, P_2, x_j` | as K_j, plus DL-O_j | as K_j | as K_j |
| **SUF** versions | as above | as above | as above | Replace `(ctx*, m*) ∉ Q` by `(ctx*, m*, σ*) ∉ S`. Optional (Stage 7.5) |

Each game's final Verify evaluates the oracles, and those evaluations count toward `q_1`, `q_2` and `q_c`. If `P_j*` is the identity (or, in byte form, fails to decode), the adversary loses.

**Discrete-log experiments.**

```
DL_i(S):                                   DL_i^{DL-O_j}(S):
  x ← F_i^×;  Y ← x·G_i                      x ← F_i^×;  Y ← x·G_i
  x' ← S(Y)                                  x' ← S^{DL-O_j}(Y)
  win iff x' = x                             win iff x' = x
```

`DL-O_j` is the oracle of game B_j. The relativized experiment is the assumption `DL_i^{DL-O_j}` (SPEC O-7). If a Lean experiment samples `x ← F_i` (VCVio style) instead, the difference is `x = 0`, which has probability `1/n_i`. A solver detects it as `Y = O`, so the two experiments differ by at most `1/n_i` in advantage. **[argued]**

**Relations between games.** An L_j adversary is a K_j adversary that outputs `P_j* = P_j`, and a K_j adversary is a B_j adversary that never calls DL-O_j. An EUF-CMA adversary is an L_j adversary that ignores `x_j`. So `Adv^EUF ≤ Adv^{L_j} ≤ Adv^{K_j} ≤ Adv^{B_j}` for every adversary. **[argued]** (Each is a syntactic restriction of the next.)

**Notes for Stage 7.1 alignment.**

1. The win condition of K_j counts any `P_j* ≠ P_j`, even on a queried message. That is deliberate (security-model §5, K-2).
2. Keys and nonces are sampled from `F_i^×`. If the Lean games sample from `F_i`, the conditioning lemma of modeling decision 4 is needed.
3. Verification compares **raw** `e` bytes. A Lean game that compares residues is a different game (§7, R5).

**Lean correspondence (Stage 7.1, reviewed 2026-12-10).** The Proof lane's definitions in `security/DualCurveSecurity/` (`Parameters`, `Transcript`, `Scheme`, `Games`, `Accounting`) match this section. Lean names a game by the **surviving** index, `side = i`, so `leakedExperiment P .second` is L_1, the game of Theorem A_2. Likewise:

| §2 | Lean |
|---|---|
| EUF-CMA | `eufExperiment` (VCVio `unforgeableExperiment`) |
| L_j | `leakedExperiment side` |
| K_j | `companionExperiment side` |
| B_j | `brokenExperiment side` |
| DL_i | `dlExperiment side` |
| DL_i^{DL-O_j} | `relativeDLExperiment side` |
| definitions and evaluations (§1) | `Accounting.definitions` and `Accounting.evaluations` |
| selector slots `q_F` (§3) | `Accounting.selectorSlots qb = qb + 1` |

One harmless difference: the VCVio signing log also records out-of-domain queries, which return `none`, whereas §2 adds only in-domain messages to `Q`. Verify rejects out-of-domain messages, so the winning probability is unchanged.

## 3. A residue-aware forking lemma

**Replay schedule (agreed with the Proof lane, 2026-12-10).** This document uses the *contextual fork* of VCVio's `OracleComp.contextFork` (pinned at `f1e63c78`). Earlier drafts kept a whole auxiliary tape `ω` fixed and resampled only the `H_c` suffix. Both schedules support the bound below, but only the contextual fork is mechanized, so it is the one used here.

**Setting.** `𝒜(y)` is a randomized oracle computation. One dedicated primitive, *focus*, returns a uniform value in `{0,1}^256`. Every other source of randomness (the adversary's coins, other oracle misses, signing coins) is a separate primitive. `𝒜` returns an output from which a selector reads `J ∈ {0, 1, …, q_F}`: `J ≥ 1` names the `J`-th focus occurrence, and `J = 0` means failure. Define `acc = Pr[J ≥ 1]`.

**Contextual fork** `Fork_𝒜(y)`:
1. Run `𝒜(y)`, giving `J`. If `J = 0`, fail.
2. Keep the **entire execution prefix** strictly before the `J`-th focus occurrence. That includes every answer of every primitive so far, the tables, and the adversary's state.
3. From that point, run a second completion. It **freshly samples** the focused answer `ρ'_J` and **all later randomness** of every primitive. Call its selector output `J'`.
4. Succeed iff `J' = J` and `φ(ρ_J) ≠ φ(ρ'_J)`.

**Lemma F.** For any `φ : {0,1}^256 → F` with maximum fiber `μ`,
`frk := Pr[Fork succeeds] ≥ acc · (acc/q_F − μ/M)`. **[proved]** under VCVio's `PathCfReachable` premise: `le_prEvent_residueFork`, and for secp256k1 `secp256k1_fiber_le_two` and `le_prEvent_secp256k1_residueFork` (`security/DualCurveSecurity/ResidueFork.lean`; RESULTS.md, PR #7). The written proof below remains the explanation.

*Proof.*
- **Replay step.** Fix `t`, and let `s` be the prefix up to the `t`-th focus occurrence, distributed as in an unconditioned first run (not conditioned on `J = t`). On executions with fewer than `t` focus occurrences, set `p_t(s) := 0`; they contribute nothing to either side. Conditional on `s`, the first-run continuation and the second completion are independent and identically distributed. So `Pr[J = J' = t | s] = p_t(s)²`, where `p_t(s) = Pr[J = t | s]`. By Jensen's inequality and then Cauchy–Schwarz over `t`, `Pr[J = J' ≥ 1] = Σ_t E[p_t(s)²] ≥ Σ_t Pr[J = t]² ≥ acc²/q_F`. VCVio's `le_prEvent_isSome_contextFork` proves the version that also subtracts equal focused answers: `acc·(acc/q_F − 1/M)`. Its selector has `qb + 1` slots, so for that statement `q_F = qb + 1`.
- **Residue step.** `frk ≥ Pr[J = J' ≥ 1] − Pr[J ≥ 1 ∧ φ(ρ'_J) = φ(ρ_J)]`. For each `t`, the focused answer `ρ'_t` is uniform and independent of the first run. VCVio's `Cursor.prEvent_answer_completeOccurrence` is the candidate interface for that fact. So `Pr[J = t ∧ φ(ρ'_t) = φ(ρ_t)] ≤ Pr[J = t]·μ/M`. Summing over `t` gives at most `acc·μ/M`. ∎

The fiber term is a joint probability, subtracted before any conditioning on fork success, as modeling decision 2 requires. For `φ = id` this is the VCVio bound.

**Proof-lane note.** One mechanization path is the VCVio bound `acc(acc/q_F − 1/M)`, which already excludes `ρ'_J = ρ_J`, minus `Pr[J ≥ 1 ∧ ρ'_J ≠ ρ_J ∧ φ(ρ'_J) = φ(ρ_J)] ≤ acc·(μ − 1)/M`. That gives the same total. VCVio's `SpeciallySound` takes distinct raw challenges as its premise, so it cannot be used for `i = 1`.

## 4. Theorem A_i: leaked companion key ⇒ DL in 𝔾_i

**Theorem A_i.** **[argued]** Let `A` be an adversary in game L_j (Lean: `leakedExperiment P i`) with success probability `ε`. Suppose `A` makes at most `Q_S` signing queries and at most `Q^A_1`, `Q^A_2`, `Q^A_c` queries to `H_1`, `H_2`, `H_c` on every execution path. These are structural bounds on `A` alone. Write

```
q_i := Q^A_i + Q_S + 1        (bounds H_i definitions: A, one per Sign, one in the final Verify)
q_c := Q^A_c + Q_S + 1        (bounds H_c definitions, programmed points included)
q_F := number of focus selector slots; q_F = Q^A_c suffices (§4.0, item 4)
M   := 2^256,   μ_2 := 1,   μ_1 := 2,   n_i := the SPEC order of 𝔾_i
δ_i := Q_S·(1/n_i + q_i/(n_i − 1) + q_c/M) + q_i(q_i − 1)/(2M) + q_i·q_c/M + 1/M
```

Then the solver `S_A` of §4.0 satisfies

```
ε ≤ acc + δ_i                                   (T1: simulation and bad events)
Adv^{DL_i}(S_A) ≥ acc · (acc/q_F − μ_i/M)        (T2 + T3: fork and extraction)
```

where `acc` is the selection probability of one unforked run of `𝒜_A` (§4.1). Subtraction is truncated at zero, as in VCVio's `ℝ≥0∞` statements.

**A_2** (P-521 survives, Lean `side = .second`) is the case `μ_2 = 1`, where VCVio's fork bound applies without the residue correction. **Mechanized: [proved]** as `SecondReduction.theorem_A₂` and its corollaries (RESULTS.md; [security/STAGE72.md](../security/STAGE72.md); §4.0, "Theorem A_2 in Lean"). The group-operation cost account stays [argued]. **A_1** (secp256k1 survives, Lean `side = .first`) is the case `μ_1 = 2`, and is the residue-aware extraction case. **Mechanized: [proved]** as `FirstReduction.theorem_A₁` and its corollaries (RESULTS.md; [security/STAGE72-A1.md](../security/STAGE72-A1.md); §4.0, "Theorem A_1 in Lean").

No hardness assumption on `𝔾_j` is used. The theorem needs `𝔾_j`'s algebra, honest independent key generation (N-X), samplers for `F_j^×`, and efficient group operations. In the Lean suite these are the explicit primality, cyclicity, encoding and sampler hypotheses.

### 4.0 Statement shape for mechanization

This is the decomposition the Proof lane plans for Stage 7.2. Each step names the written argument and the existing Lean pieces it relies on. **[argued]** throughout. The Lean column says only where a piece already exists.

1. **Objects.**
   - `𝒜_A : A_i → OracleComp Spec Out` is the forkable computation of §4.1. Its oracle spec has `unifSpec` and one **focus** index answering `Challenge` uniformly. A fresh `H_c` miss caused by an adversary query queries focus. Final-Verify misses do not. `H_1`/`H_2` misses and Sign-programmed values use `unifSpec`, so they are not focus occurrences. The tables are kept inside `𝒜_A`'s state.
   - The selector `cf : Out → Option (Fin q_F)` returns the focus ordinal of `X*` when all final checks of §4.1 pass, and `none` otherwise.
   - The solver `S_A(Y)` runs `contextFork 𝒜_A cf` on `Y`. On success with outputs `(R, s_i, e)` and `(R', s'_i, e')`, it returns `(φ_i(e) − φ_i(e'))^{-1}(s_i − s'_i)`, and otherwise `0`.
2. **T1 (simulation and bad events): `ε ≤ acc + δ_i`.** This is a chain of game hops, each an equality or an identical-until-bad step.
   - **H0.** `leakedExperiment` under `runtime` (`rom HashSpec ∅`).
   - **H1.** Replace the built-in ROM with `𝒜_A`'s explicit tables, so `H_c` misses are answered by focus. This is equal in distribution (lazy sampling).
   - **H2.** Embed `Y` as `P_i`. Equal, because the key distribution is uniform on `𝔾_i \ {O}` (`nonzeroActionEquiv`).
   - **H3.** Replace honest signing by the §4.1 simulator, in three sub-hops. The total loss is at most `Q_S(1/n_i + q_i/(n_i − 1) + q_c/M)`.
     - *H3a, restricted-response identity (equality).* Honest `(R_i, s_i)` with `k_i ← F_i^×` has the same distribution as `s_i` uniform on `F_i \ {c_i x_i}` with `R_i = s_i G_i − c_i P_i`. This is `response_uniform` / `nonzero_transcript`.
     - *H3b, identity-abort coupling (loss `1/n_i` per query).* Sampling `s_i` from all of `F_i` and aborting on `R_i = O` differs from H3a only on the abort event, which has probability exactly `1/n_i` (`oneShotSimulator_abort`). `oneShotSimulator_mass` (each valid atom has mass `1/n_i`) describes the full-field sampler. Equality off the abort event comes from the coupling, not from that lemma alone.
     - *H3c, freshness coupling (loss `q_i/(n_i − 1) + q_c/M` per query).* The two parts are `commitment_predictability`, with a union bound over at most `q_i` defined `H_i` inputs, and a fresh uniform `h_i` hitting one of at most `q_c` defined combiner inputs.
   - **H4.** Count as success only the outputs selected by `cf`. The loss is at most `Pr[Coll_i] + Pr[Late_i] + Pr[Unq] ≤ q_i(q_i − 1)/(2M) + q_i q_c/M + 1/M`, plus zero for programmed `X*`, which is excluded by the no-programmed-forgery lemma under `¬Coll_i`.
3. **T2 (fork): `frk ≥ acc(acc/q_F − μ_i/M)`.** This is Lemma F (§3). `le_prEvent_isSome_contextFork` gives `acc(acc/q_F − 1/M)`. For `i = 1`, subtract `Pr[J ≥ 1 ∧ e ≠ e' ∧ φ_1(e) = φ_1(e')] ≤ acc/M`, using `Cursor.prEvent_answer_completeOccurrence`: the second focused answer is uniform, and each residue class mod `n_1` has at most 2 raw preimages. For `i = 2`, `φ_2` is injective (`DCS.real_second_reduction_identity`), so this term is zero.
4. **Selector slots.** `cf` only names adversary-issued focus occurrences, because the final-Verify miss is the excluded `Unq` case, and all of those precede the final Verify. There are at most `Q^A_c` of them.
   - VCVio's `contextFork` takes `cf : Out → Option (Fin (qb focus + 1))` and requires `PathCfReachable`. Here `qb` is the selector's slot parameter, not the total focus-query bound.
   - For `Q^A_c ≥ 1`, choose `qb focus = Q^A_c − 1`, so `q_F = Q^A_c`, and prove reachability: every selected ordinal is an actual adversary-issued focus occurrence.
   - If `Q^A_c = 0`, `A` never queries `H_c`. Then `cf` is always `none` and `acc = 0`, and T1 gives `ε ≤ δ_i` directly. Alternatively, pad the selector to one slot and carry `q_F = 1`.
   - Ordinals: §3's one-based `J = t` corresponds to `some ⟨t − 1⟩`, so `some 0` selects the first occurrence.
5. **T3 (extraction): on fork success, `S_A` wins DL_i.**
   - **Bridge lemma (new, required).** The focus spec hides hash inputs, cache hits and programming inside `𝒜_A`'s state, so the ordinary query log is not a `Fixing.Trace`. The Proof lane needs a correspondence theorem from `𝒜_A`'s state and path to a projected `Fixing.Trace`. It must record every `H_i` evaluation, repeats included, every combiner query with its `h_i` field, and every programming event. It must also prove two things: the selected focus occurrence is the first definition of `X*`, with answer `e`; and the projected traces are `Consistent`.
   - **Common prefix.** Obtain the shared occurrence from `contextFork_success` or `contextForkWitness`. Then prove that the two branches' projected traces agree strictly before the selected combiner event. `contextFork_propertyTransfer` gives per-branch invariants (no bad event, `cf` holds) but does not expose prefix equality by itself.
   - `Fixing.shared_prefix_fixes_commitment` then gives the same surviving inner input `u*` in both branches, hence the same `R'_i` (`Encoding` injectivity of `u_i`).
   - Verification gives the two `ResponseRelation` facts, and fork success gives `φ_i(e) ≠ φ_i(e')`.
   - `DCS.extract_secret` returns `x` with `x G_i = Y`.
   - So `Pr[DL_i win] ≥ frk`.
6. **Efficiency (§4.5).** `isQueryBoundP_contextFork` gives the oracle-query count `2N`. Group and field operations are counted separately: two runs, `O(Q_S)` scalar multiplications per run, and one inversion.

**Lean correspondence for A_2 (reviewed 2026-12-10).** `SecondReduction.solver_bound` (`security/DualCurveSecurity/SecondProbability.lean`) is T2+T3 for `i = 2`:
`sourceAcceptance·(sourceAcceptance/(qb+1) − 2^{−256}) ≤ Pr[dlExperiment .second solver]`, with `q_F = qb + 1` and `μ_2/M = 2^{−256}`. It has no reachability premise.

It agrees with this section:
- the focus primitive covers only adversary-origin `H_c` misses, while Sign programs through `privateSample`, and final-Verify misses also use `privateSample`;
- Sign aborts on `R_2 = O`, on an already-defined `H_2` point, and on an already-defined combiner input;
- the `collision` and `late` flags concern `H_2` only;
- selection excludes programmed and verifier-origin `X*`, and requires a fresh message.

Two presentation differences, neither of which affects the result:
- Lean keeps a sticky `badSim` flag and keeps running the adversary, where §4.1 stops with `J = 0`. Both disable selection.
- Lean's `late` target is `secondField b = b.drop 132`, which also counts malformed combiner inputs. That is conservative, and each combiner input still contributes one target.

**What T1 must still prove** (Theorem A_2's `ε ≤ acc + δ_2`, with `acc = sourceAcceptance P adv qb`):
1. **Selector range.** Take structural bounds on `adv` (`Q_S`, `Q^A_1`, `Q^A_2`, `Q^A_c`) and `qb + 1 ≥ Q^A_c`, and prove every adversary-origin ordinal is below `qb + 1`. Otherwise `selector` silently drops forgeries and `acc` is too small.
2. **Game hops H0–H2.** The rom-runtime `leakedExperiment` equals the managed run. `directNonzero` is uniform on `F_1^×` (for `x_1` and `k_1`). The key `y = x·G_2` with `x ← F_2^×` is the honest key; `solver_bound` already integrates over `x`.
3. **H3 (`badSim`).** Per Sign query, `1/n_2` for the identity abort, then `q_2/(n_2 − 1)` for the `old` check (`commitment_predictability`), then `q_c/M` for `program` failure. The last uses the fact that `h_2` is fresh once `old` is false.
4. **H4.** `collision` is at most `q_2(q_2 − 1)/2M`, `late` at most `q_2 q_c/M`, and a verifier-origin `X*` at most `1/M`. A real win whose `X*` is a `.signing` point implies `collision` (the no-programmed-forgery lemma), so excluding such points costs nothing extra.
5. **Freshness.** The real game tests `log.wasQueried` over every request; the simulator tests `signed`, which holds only successfully programmed messages. These agree off `badSim` for in-domain messages, and out-of-domain forgeries fail verification. A `valid_freshness`-style lemma is needed.
6. **Counts.** `q_2 = Q^A_2 + Q_S + 1` and `q_c = Q^A_c + Q_S + 1` must bound the `second` and `combine` table sizes, including Sign and the final Verify. The local hazard bounds charge `second.values.length` and `combineFields.length`, so T1 also needs prefix invariants: `second.values` counts fresh definitions only, and `combineFields` holds at most one target per defined combiner input. Repeated combiner evaluations update `combineFields`, so the deduplication has to be proved.
7. **Selector completeness.** Existing lemmas go from selection to properties. T1 also needs the reverse: if the output is accepted and fresh, the flags are clear, `X*` has adversary origin and its ordinal is in range, then `select` and `selector` succeed. That covers decoding, `lastCombine`, the cache entry and challenge equality; `verify_success_witness` supplies most of it. Otherwise some wins are rejected without being charged to any term.

The terms match `δ_2` in Theorem A_i exactly, with no term for `H_1`. **[argued]**

**Theorem A_2 in Lean (T1 and top-level review, 2026-12-10): AGREE.** **[proved]**: kernel-checked and recorded in RESULTS.md (PR #10, 86bffb6), with build and audit details in [security/STAGE72.md](../security/STAGE72.md). All in `security/DualCurveSecurity/`:

| Written (§4) | Lean | Correspondence |
|---|---|---|
| `δ_2` | `SelectionBound.error₂ qa₂ qaC qs` | Term-for-term identical: `qs(1/n₂ + (qa₂+qs+1)/(n₂−1) + (qaC+qs+1)/2^256) + (qa₂+qs+1)(qa₂+qs)/(2·2^256) + (qa₂+qs+1)(qaC+qs+1)/2^256 + 2^{−256}`. No `H_1` term. |
| `Q^A_2`, `Q^A_c`, `Q_S` | `IsQueryBoundP (adv.main pk x)` with `secondQuery`, `combineQuery`, `signQuery`, for every `pk, x` | Structural bounds on the adversary's own queries, repeats included. That is at least as strong as counting definitions, so the bound is conservative. No bound on `H_1` is required, matching `δ_2`. |
| T1: `ε ≤ acc + δ_2` | `SecondTheorem.leaked_le_selection` (hypothesis `qaC ≤ qb + 1`) | `ε` is the actual `Suite.advantage (leakedExperiment .second adv)` under the Stage 7.1 runtime. Key generation (`leaked_eq_honest`, with `directNonzero_uniform`), the log and freshness, signing-origin exclusion, final-Verify `1/M` and slot completeness are all inside the proof, not assumed. |
| T2+T3 | `SecondProbability.solver_bound` | Reviewed earlier (AGREE). |
| Composed theorem | `SecondTheorem.theorem_A₂` | With `a = (ε − δ_2)₊`: `a(a/(qb+1) − 2^{−256}) ≤ Pr[dlExperiment .second solver]`. This is a *consequence* of §4's two-part form, by monotonicity, not an equivalent statement: it forgets the actual `acc`. The two-part form itself is `leaked_le_selection` together with `solver_bound`. |
| `q_F = Q^A_c` | `SecondCorollaries.theorem_A₂_queries` (`0 < qaC`, `qb = qaC − 1`) | Matches §4.0 item 4. |
| Zero-query case | `SecondCorollaries.theorem_A₂_zero_queries`: `ε ≤ error₂ qa₂ 0 qs` | Matches §4.0 item 4. `δ_2` keeps its `Q_S + 1` combiner terms. |
| Efficiency (§4.5) | `SecondCorollaries.theorem_A₂_with_budget`: at most `2(7N + 6)` primitive draws if `adv` makes at most `N` queries in total, failed replay branches included | Only the oracle-and-draw count is mechanized. Group-operation and time accounting, and the ordered-map cost of §4.5, stay **[argued]**. Lean's linear tables give polynomial bookkeeping, and no time theorem is claimed. |

Nothing is silently dropped. Three differences in proof route leave the bound unchanged:
- selection stays disabled after a sticky failure, instead of halting;
- the H3 step is proved by a one-shot submeasure domination, paying `1/n₂` once inside the failure term, rather than by the H3a/b/c coupling of §4.0;
- bookkeeping is linear rather than ordered-map.

The remaining hypotheses are explicit and match §1: real-order primality as `Fact`, abstract groups and modules with decidable equality, bijective generator actions (with nonzero generators and faithful actions in `Component`), and injective fixed-width encodings. The samplers are defined instances with proved distribution laws, not caller-supplied assumptions, and independent key generation is part of the game.

**Not covered by this theorem:** A_1, B_i, C_i, SUF, concrete curves, and time bounds.

**Anticipated A_1 statement (secp256k1 survives, Lean `side = .first`).** Written 2026-12-10, before the Proof lane started A_1. **[argued]** It is the A_2 template with these changes:

- **Error term.** `δ_1 = Q_S(1/n_1 + q_1/(n_1 − 1) + q_c/M) + q_1(q_1 − 1)/(2M) + q_1 q_c/M + 1/M`, with `q_1 = Q^A_1 + Q_S + 1` and `q_c = Q^A_c + Q_S + 1`. The hypotheses are structural bounds on `H_1`, `H_c` and Sign, with no `H_2` bound. Since `n_1 < M`, the term `q_1/(n_1 − 1)` is slightly larger than `q_1/M`.
- **Fork term.** `acc(acc/q_F − 2/M)`, with `μ_1 = 2`. This is the VCVio bound `acc(acc/q_F − 1/M)` minus `Pr[J ≥ 1 ∧ e ≠ e' ∧ e ≡ e' (mod n_1)] ≤ acc/M`. For each fixed `e`, at most one other 256-bit value has the same residue, because `n_1 < 2^256 < 2n_1`. That is Lemma F (§3): `le_prEvent_secp256k1_residueFork`, kernel-checked (PR #7). The A_1 reduction discharges `PathCfReachable` (`FirstReduction.main_pathCfReachable`). The composed form is `a(a/q_F − 2/M) ≤ Adv^{DL_1}` with `a = (ε − δ_1)₊`.
- **Simulator.** Sign samples `e` uniform and `s_1 ← F_1`, sets `R_1 = s_1 G_1 − (e mod n_1) P_1`, and aborts on `R_1 = O`, which happens with probability exactly `1/n_1`. It aborts on an already-defined `H_1` point and on a program failure. Component 2 is honest, with `k_2 ← F_2^×` and `c_2 = int(e)`. The residue `e mod n_1` is not uniform on `F_1` (two preimages for small residues), but the real signer derives it from the same uniform `e`, so no extra term arises.
- **Late and collision flags must target `h_1`.** In the combiner input `ser_1 P_1 (33) ‖ ser_2 P_2 (67) ‖ h_1 (32) ‖ h_2 (32)`, the `h_1` field is bytes `[100, 132)`. The A_1 analogue of `secondField b = b.drop 132` must be `(b.drop 100).take 32`. On a well-formed 164-byte input, plain `drop 100` yields 64 bytes, which never equal a 32-byte digest, so the late flag would miss matches against well-formed combiner inputs.
- **Extraction.** A successful fork needs `e mod n_1 ≠ e' mod n_1`, not merely `e ≠ e'`. The extractor divides by `(e − e') mod n_1`. `DCS.real_challenge_residue_collision` shows the residue condition is strictly stronger than the raw one. This is the reason VCVio's `SpeciallySound` cannot be used.

**Not in this statement.** Bounds on running time beyond the query count, multi-user security, SUF, and tightness.

**Theorem A_1 in Lean (T1 and top-level review, 2026-12-10): AGREE.** **[proved]**: recorded in RESULTS.md (PR #14, db234c1), with build and audit details in [security/STAGE72-A1.md](../security/STAGE72-A1.md). The statement matches the anticipated A_1 statement above, row for row with the A_2 table:

| Written | Lean (`security/DualCurveSecurity/First/`) |
|---|---|
| `δ_1` | `FirstReduction.error₁ qa₁ qaC qs` (file `First/SelectionBound.lean`), term for term, with no `H_2` term |
| hypotheses | `IsQueryBoundP` on `firstQuery`, `combineQuery` and `signQuery`, plus `qaC ≤ qb + 1` |
| T1 | `FirstReduction.leaked_le_selection` against the actual `Suite.advantage (leakedExperiment .first adv)` |
| T2+T3 | `FirstReduction.solver_bound`: `acc(acc/(qb+1) − 2/2^256)`, with no reachability premise (`main_pathCfReachable` is proved) |
| composed and corollaries | `FirstReduction.theorem_A₁`, `theorem_A₁_queries` (`qb = qaC − 1`), `theorem_A₁_zero_queries` and `theorem_A₁_with_budget` (`2(7N+6)` draws, a draw count only). The last three have `_certified` forms in `FirstCorollariesCertified.lean`, which supply the primality `Fact`s; the composed `theorem_A₁` has none |
| the *simulated* Sign evaluates `H_2` before `H_1` (`Suite.sign` keeps the `H_1`-first order) | `FirstManaged.inner_commute` (file `First/InnerCommute.lean`): equal joint replies and full managed state after interpretation |

The time account stays **[argued]**, as for A_2.

#### Anticipated B_i and C_i statements (Stages 7.3 and 7.4)

Written 2026-12-10, before the Proof lane started B_i and C_i. **[argued]** throughout. Each statement below is the A_i statement with the changes listed; anything not listed is meant to carry over unchanged, including the T1 hop structure, the managed oracle, the solver and the extractor.

**Definition review (Stage 7.1 `Games.lean` at db234c1): AGREE.** Neither game, as defined, makes B_i or C_i unprovable or weaker than §5.
- `companionExperiment P side adv` is K_j. The adversary gets `pk` and `companionSecret side sk` (`x_j`) and the honest signing oracle. It outputs `(other, msg, sig)` with `other : CompanionPoint` (a group element of `𝔾_j`). The final Verify runs under `withCompanion side pk other`, and the win condition is `(other ≠ honestCompanion side pk ∨ ¬ log.wasQueried msg) ∧ verified`. That is §2's `P_j* ≠ P_j ∨ (ctx*, m*) ∉ Q`.
- An identity `other` loses: `earlyValid` requires `pk.1 ≠ 0 ∧ pk.2 ≠ 0` before any hash call. §2's byte-level "fails to decode" case has no Lean analogue: K_j is stated as the already-decoded abstract game, with `other` a group element. `PointEncoding` supplies an injective fixed-width encoder but no decoder, so equivalence with a concrete byte-level game would need a codec-correspondence lemma. That does not affect the abstract B_i and C_i reductions.
- `brokenExperiment` is `companionExperiment` with the adversary's `DLSpec` queries answered by `companionLog side`. That is the total inverse of `x ↦ x·G_j` (it maps the identity to 0), deterministic and stateless, which matches DL-O_j. `relativeDLExperiment` answers the solver's `DLSpec` queries with the same function.
- As for L_j, the VCVio signing log also records out-of-domain messages, and this is harmless (§2).

##### Theorem B_i (game K_j, Lean `companionExperiment P i`)

Notation as in Theorem A_i. `adv : CompanionAdversary i`.

```
(T1)     Suite.advantage (companionExperiment P i adv) ≤ acc^K + δ_i
(T2+T3)  acc^K · (acc^K/(qb+1) − μ_i/2^256) ≤ Pr[dlExperiment P i (solver^K P adv qb)]
(composed) a · (a/(qb+1) − μ_i/2^256) ≤ Pr[dlExperiment P i (solver^K P adv qb)],  a = (ε − δ_i)₊
```

- **Hypotheses.** Exactly those of A_i: `IsQueryBoundP (adv.main pk x)` for `H_i` (`secondQuery` for B_2, `firstQuery` for B_1), `combineQuery` and `signQuery`, for every `pk, x`, and `qaC ≤ qb + 1`. There is no `H_j` bound and no hypothesis on `other`.
- **Error term.** `δ_i` is `error₂` (B_2) or `error₁` (B_1), unchanged. **No `q_j` term.** The final Verify's `H_j` evaluation at an input containing `P_j*` is not charged, although the draw-budget corollary must allow for it.
- **Fork penalty.** Unchanged: `μ_2 = 1` and `μ_1 = 2`, giving `2^{−256}` (B_2, by `solver_bound`'s form) and `2/2^256` (B_1, by Lemma F).
- **Corollaries.** `_queries` (`qb = qaC − 1`), `_zero_queries` (`ε ≤ δ_i`), `_with_budget` (a draw count only) and `_certified` forms, mirroring A_i.

Changes from A_i:

1. **Final step.** The managed run takes `(other, msg, sig)` and runs Verify under `withCompanion i pk other`. Sign is unchanged and always signs under the honest pair.
2. **Selection predicate.** In `select`, replace the freshness test ("reject if `msg` was signed") by the K predicate: reject only if `other = honestCompanion i pk` **and** `msg` was signed. The real-game side of the freshness lemma changes in the same way. All other selection checks (decoding, `lastCombine`, the cache entry, challenge equality, adversary origin of `X*`, no flags, ordinal in range) are unchanged.
3. **Signing-origin exclusion (Lemma B, §5.2), as a pointwise case split.**
   - *Changed key* (`other ≠ P_j`). Every programmed combiner cell is `combineInput enc₁ enc₂ P_1 P_2 h_1 h_2` with the honest keys. `X*` has `other` in slot `j`. The slot-`j` field is fixed-width: bytes `[0, 33)` for `j = 1` (B_2), and bytes `[33, 100)` for `j = 2` (B_1), the latter because `enc₁ P_1` has length 33 when `P_1 ≠ 0`. `PointEncoding.injective` on nonidentity points then gives `X* ≠` every programmed cell, so its origin is never `.signing`. This uses neither freshness nor `¬Coll_i`.
   - *Honest key* (`other = P_j`). The K predicate gives freshness, and the A_i no-programmed-forgery argument applies verbatim.
   - The needed injectivity already exists: `Encoding.combineInput_injective` (all four fields equal when both key pairs are nonidentity, which `earlyValid` and keygen supply). Its key-equality conclusion gives the changed-key exclusion directly.
4. **Branch combination: no loss.** The case split is inside one event inclusion: on every run with `¬bad_sim ∧ ¬Coll_i ∧ ¬Late_i ∧ ¬Unq`, a K win implies that `select` succeeds, whichever case holds. `Unq` (a verifier-origin `X*`, `1/M`) must be in that list: the Lean flags can all be clear while Verify wins on a cell first defined by the final Verify, and `First/SelectionComplete.lean` accordingly concludes "selection or `VerifierCell`". So `Pr[win ∧ ¬bad_sim ∧ ¬Coll_i ∧ ¬Late_i ∧ ¬Unq] ≤ acc^K` is a single inclusion, `δ_i` already contains the `1/M`, and the A_i selection-bound proof is reused. Bounding each case separately by `acc_b + δ_i` and adding would give `2δ_i`, or a factor of 2 in the fork. That would be **weaker than §5.2** and is not the intended statement.
5. **Fixing and extraction.** These are unchanged. The inner input `u* = innerInput enc_i R'_i P_i msg` contains only the honest `P_i`. `X*` is shared by both fork branches (the common prefix ends with its first definition), so both branches carry the same slot-`j` field and hence **the same `other`**. Extraction uses only component `i`.
6. **Flags and counts.** `Coll_i`, `Late_i` and `Unq` are unchanged: `secondField b = b.drop 132` for B_2, and `firstField b = (b.drop 100).take 32` for B_1. The field positions do not depend on the key fields, because both widths are fixed. `q_i` and `q_c` are unchanged: the final Verify adds one `H_i` evaluation and one `H_c` evaluation, as in A_i.
7. **What T1 adds beyond A_i.** A K-game adapter (the companion analogue of `leaked_eq_honest`: `companionExperiment` equals the managed run), the predicate change in the freshness lemma, the slot-`j` injectivity lemma, and the completeness direction of selection under the new predicate.

**Weaker than written, so to be flagged if it appears:**
- any `q_j`, `H_j` or `𝔾_j` term or hypothesis;
- a factor of 2 or `2δ_i` from the case split;
- a selection that also requires freshness when `other ≠ P_j`;
- a hypothesis that `other ≠ honestCompanion`, since that excludes the honest-key case;
- a solver that is not the explicit `contextFork` construction.

##### Theorem C_i (game B_j, Lean `brokenExperiment P i`)

`adv : BrokenAdversary i`. The solver is an oracle algorithm `solver^B : SurvivingPoint i → OracleComp (unifSpec + DLSpec i) (SurvivingScalar i)`, run in `relativeDLExperiment`.

```
(T1)     Suite.advantage (brokenExperiment P i adv) ≤ acc^B + δ_i
(T2+T3)  acc^B · (acc^B/(qb+1) − μ_i/2^256) ≤ Pr[relativeDLExperiment P i (solver^B P adv qb)]
```

- **Hypotheses, error term and fork penalty.** Those of B_i. There is no term for DL-O_j queries. An optional bound `q_O` on the adversary's `DLSpec` queries gives a budget corollary in which the solver makes at most `2q_O` `DLSpec` queries (the prefix once, two completions). **[argued]**
- **Reduction.** As B_i. The adversary's `DLSpec` queries are forwarded unchanged to the solver's own `DLSpec` index. They are not answered internally.
- **The fork with a deterministic oracle.** `le_prEvent_isSome_contextFork` and Lemma F (`le_prEvent_residueFork`) assume an `AnswerMeasure` that is uniform **only at the focus index**. So the forked spec may contain `DLSpec` with the Dirac answer measure at `companionLog i t`. A bridge lemma is then needed: evaluation under that measure equals `simulateQ` with the `companionLog` handler, which is the semantics of `relativeDLExperiment`. Under `contextFork` the oracle's prefix answers are preserved and the second completion re-queries it, getting the same function values. **[argued]**
- **Trap: a correct but weaker statement.** `brokenExperiment P i adv` is literally `companionExperiment P i adv'`, where `adv'` evaluates `companionLog` inline. So Theorem B_i applied to `adv'` already yields a formally valid bound on `dlExperiment` (ordinary DL_i). Its solver, however, evaluates the ideal, noncomputable `companionLog` itself. Lean's `dlExperiment` places no efficiency constraint on solvers, so that bound type-checks, but it is not a reduction to plain DL_i. It is the relativized reduction with the oracle hidden. It must be reported as `DL_i^{DL-O_j}` (O-7), never as "C_i from plain DL_i". The intended C_i is the `relativeDLExperiment` statement above, with every use of the ideal oracle visible as a `DLSpec` query. It may be derived from B_i if a lemma shows `relativeDLExperiment P i solver^B = dlExperiment P i (solver^K P adv' qb)`, that is, that `solver^K` reaches `companionLog` only through the adversary's lifted queries. **[argued]**
- **What C_i does not say.** Whether `DL_i^{DL-O_j}` holds for secp256k1 and P-521 is O-7, **[open]** (§9).

**Not in these statements.** Running time beyond the query and draw counts, SUF (§5.4), multi-user security and tightness.

### 4.1 The algorithm 𝒜 to be forked

`𝒜(Y)` sets `P_i := Y`, samples `x_j ← F_j^×` and sets `P_j = x_j G_j`. It runs `A(P_1, P_2, x_j)` and answers oracles as follows.

- **`H_1`, `H_2`.** Lazy tables. A miss is answered by its own sampling primitive, not by *focus*.
- **`H_c`.** A lazy table. A miss caused by an **adversary query** is answered by the next **focus** occurrence `ρ_t`, and `𝒜` records the ordinal `t` for that point. Points programmed by Sign (below), and misses during the final Verify, use private randomness and are not focus occurrences. A Verify-time miss is never selectable anyway, since it is the `Unq` case. Cache hits are not occurrences at all.
- **Sign(ctx, m)** (simulated without `x_i`). Outside `𝒟`, return `⊥`.
  1. Sample `e ← {0,1}^256` (a signing primitive, not *focus*), and set `c_i = φ_i(e)` and `c_j = φ_j(e)`.
  2. Sample `s_i ← F_i` and set `R_i = s_i G_i − c_i P_i`. If `R_i = O`, set **`bad_sim`** and stop with `J = 0`. This happens with probability `1/n_i`. Aborting instead of resampling keeps the running time worst-case bounded.
  3. Sample `k_j ← F_j^×`, set `R_j = k_j G_j` and `s_j = k_j + c_j x_j`.
  4. Evaluate `h_i = H_i(u_i(R_i, P_i, ctx, m))` and `h_j = H_j(u_j(R_j, P_j, ctx, m))` normally. Let `X = ser P_1 ‖ ser P_2 ‖ h_1 ‖ h_2`.
  5. If the `H_i` point evaluated in step 4 was already defined before this query, or `H_c(X)` is already defined, set **`bad_sim`** and stop with `J = 0`.
  6. Otherwise program `H_c(X) := e`, add `(ctx, m)` to `Q` and `(ctx, m, (s_1, s_2, e))` to `S`, and return `(s_1, s_2, e)`.
- **Final step.** When `A` outputs `(ctx*, m*, σ*)`, `𝒜` runs Verify, which evaluates the oracles. Let `X*` be the combiner input that Verify used. `𝒜` returns `J = t(X*)` and `out = (R'_i, s_i*, e*)` if all of the following hold, and otherwise `J = 0`:
  - Verify accepts;
  - `(ctx*, m*) ∉ Q`;
  - `X*` is not a programmed point;
  - `X*` was first defined by an adversary query, not during this final Verify;
  - none of the bad events of §4.3 occurred.

  `𝒜` can check all of these from its tables and the order of evaluations.

### 4.2 Simulation is perfect up to `bad_sim`

In the real L_j game, Sign uses `k_i ← F_i^×` and `e = H_c(X)`. If `X` is fresh, `e` is uniform and independent. If `X` was already defined, `e` is the earlier value. Then `s_i = k_i + c_i x_i`.

In the simulation:
- `e` is uniform.
- Conditional on passing step 2 (only that check), `s_i` is uniform on `F_i \ {c_i x_i}`. The excluded value is exactly the `s_i` for which `R_i = O`, and the simulator detects it without knowing `x_i`.
- That is the same conditional distribution as `k_i + c_i x_i` for `k_i ← F_i^×`.
- The pair `(R_i, s_i)` matches the real one, `R_i` is uniform on `𝔾_i \ {O}`, and component `j` is computed honestly.

The argument has two hops. **[argued]**
- **Identity abort, by coupling.** The real signer never aborts. Compare it with an intermediate simulator that resamples `s_i` on `R_i = O`. That simulator has exactly the real conditional distribution above, and it differs from the aborting simulator only on the abort event. That costs `1/n_i` per query.
- **Freshness checks, identical until bad.** Between the resampling simulator and the real game, the step-5 freshness checks are the bad event. Both games behave identically until a Sign query's `H_i` point or combiner point is already defined, and that event has the same probability in both.

The freshness checks restrict `s_i` further when they *pass*, so the uniformity statement above is deliberately only about step 2.

Per query:
- `R_i` is uniform over `n_i − 1` points and independent of `A`'s view, so `Pr[H_i point already defined] ≤ q_i/(n_i − 1)`.
- If that point is fresh, `h_i` is a fresh uniform value, so `Pr[X already defined] ≤ q_c/M`.

Hence `Pr[bad_sim] ≤ q_S · (1/n_i + q_i/(n_i − 1) + q_c/M)`, where the first term is the identity abort in step 2. **[argued]**

### 4.3 Bad events and the fixing lemma

The events below concern the surviving index `i` only. Write `u* = u_i(R'_i, P_i, ctx*, m*)` for the inner input recomputed by the final Verify.

- **`Coll_i`.** Two distinct `H_i` inputs have equal outputs. The `t`-th fresh definition, whether adaptively chosen or not, collides with one of the earlier `t − 1` outputs with probability at most `(t − 1)/M`. Summing over at most `q_i` definitions gives `Pr[Coll_i] ≤ q_i(q_i − 1)/(2M)`.
- **`Late_i`.** At the first evaluation of some new `H_i` input, the output equals the `h_i` component of an `H_c` point that was already defined at that time, whether queried or programmed. Each new `H_i` input is compared with at most `q_c` earlier combiner points, so `Pr[Late_i] ≤ q_i·q_c/M`. A repeated evaluation of an input already in the table is not a first evaluation, so `A` cannot trigger `Late_i` by placing a known digest in a combiner query and repeating the inner query. This corrects the round-2 review finding on security-model §7.2.
- **`Unq`.** Verify accepts, and `X*` was first defined during the final Verify. In that case `e* = H_c(X*)` is a fresh uniform value that must equal bytes fixed beforehand, so `Pr[Unq] ≤ 1/M`.

**Lemma (no programmed forgery).** Suppose `A` wins L_j, `X*` is a programmed point, and `¬Coll_i` holds. Then `X*` equals the combiner input of a Sign answer for some `(ctx, m) ∈ Q`, so the `h_i` values are equal and `H_i(u*) = H_i(u_i(R_i, P_i, ctx, m))`. By `¬Coll_i` the two inner inputs are equal, and since `u_i` is injective, `(ctx*, m*) = (ctx, m) ∈ Q`, which contradicts the win. **[argued]**

**Fixing lemma.** Suppose `J ≥ 1`, which means none of the excluded events occurred. Then the input `u*` was first evaluated *before* `X*` was first defined. Otherwise its first evaluation would produce the `h_i` component of an already-defined `X*`, which is `Late_i`. Under `¬Coll_i`, `u*` is the unique `H_i` input with output `h_i*`. **[argued]**

Hence `acc = Pr[J ≥ 1] ≥ ε − Pr[bad_sim] − Pr[Coll_i] − Pr[Late_i] − Pr[Unq]`, which is the expression in the theorem. **[argued]**

### 4.4 Forking and extraction

Apply Lemma F to `𝒜` with `φ = φ_i` and `q_F` the number of focus selector slots (§4.0, item 4). The instance distribution of `Y` is uniform on `𝔾_i \ {O}`, which is the DL_i instance distribution and also the honest key distribution.

Suppose `Fork` succeeds. By the contextual fork, both runs share the whole execution prefix before the `J`-th focus occurrence: `x_j`, `A`'s choices and coins so far, every Sign answer so far, and all three tables as they stood. That occurrence is the first definition of `X*`, made by an adversary query (since `¬Unq`), and the second run asks the same query because the prefix is identical. Therefore:

1. The `X*` of both runs is the same string. In particular `h_i*` is the same in both. **[argued]**
2. In each run, `u*` was first evaluated before `X*` (fixing lemma), so it lies in the common prefix of the `H_i` table. If the two runs' `u*` differed, run 1's table would hold two inputs with output `h_i*`, which is `Coll_i` in run 1. So both runs have the same `u*`. Since `u_i` is injective, they also have the same `R'_i`, `P_i` and `(ctx*, m*)`. **[argued]**
3. Verify accepted in both runs, and `e* = H_c(X*)` is `ρ_J` in run 1 and `ρ'_J` in run 2. So `s_i G_i = R + φ_i(ρ_J) P_i` and `s_i' G_i = R + φ_i(ρ'_J) P_i`, with the same `R = R'_i` and the same `P_i`.
4. Fork success gives `φ_i(ρ_J) ≠ φ_i(ρ'_J)`. Then `x = (φ_i(ρ_J) − φ_i(ρ'_J))^{-1}(s_i − s_i')` satisfies `x G_i = P_i = Y`. This is `DCS.extract_secret` / `DCS.extract_response` in `Statements/Extraction.lean`: **[proved]** (RESULTS.md). Its premises are exactly the `ResponseRelation` facts of step 3 and `c − d ≠ 0`.

So `Adv^{DL_i}(S) ≥ frk ≥ acc(acc/q_F − μ_i/M)`. ∎ **[argued]**

### 4.5 Efficiency account (modeling decision 6)

`S` runs `𝒜` at most twice. Each run costs:
- `A`'s own running time;
- `q_S` simulated signatures, each with 2 scalar multiplications in `𝔾_i`, 1 in `𝔾_j` and `O(1)` field operations, with no retry loop;
- the final Verify, with 4 scalar multiplications;
- lazy tables with at most `q_1 + q_2 + q_c` entries, accessed `Q_1 + Q_2 + Q_c` times (evaluations, §1), so `O(Q log q)` operations with ordered maps;
- bad-event detection: one comparison of each new `H_i` output against a hash set of combiner `h_i` components and of `H_i` outputs.

Extraction costs one inversion in `F_i`.

Across the fork (contextual fork, §3):
- **Preserved:** the entire prefix before the `J`-th focus occurrence. That covers `x_j`, `A`'s state and the coins it has used, every Sign answer already given, and all three tables.
- **Resampled:** the focused answer `ρ'_J` and every later random choice: later focus answers, later `H_1`/`H_2` misses, later Sign coins and `A`'s later coins.

Conditional on the prefix, the second completion is a fresh continuation. The unconditional per-run bad-event bounds do not by themselves transfer to the continuation of a *selected* prefix, and the proof does not need them to: Lemma F needs only `J' = J`, and every bad event in run 2 is already folded into `J' = 0`. The cost bound above is worst-case per run, if `A` has a worst-case time bound, so no expected-runtime argument is used. VCVio's `isQueryBoundP_contextFork` gives the matching oracle-query count: a source bound `N` becomes `2N` for the fork, rejected forks included. **[argued]**

### 4.6 Comparison with security-model §7.2

The proposed shape there was `ε'(ε'/q_h − 2^−256) − 2^−256` with `δ ≈ q_s q_h/2^256 + q_s/n_i + q_h²/2^256 + 2^−256`. Theorem A_i refines it in four ways:

1. The simulation term is `q_S(1/n_i + q_i/(n_i − 1) + q_c/M)` rather than `q_s/n_i`: the identity abort plus the freshness terms. The `R_i`-freshness event is weighted by the number of defined `H_i` points.
2. `Late_i` is bounded by `q_i q_c/M`, using the first-evaluation definition.
3. The residue term is `μ_i/M` inside the fork bound, not a separate `2^−256` per fork.
4. Proof-to-proof: §7.2 step 5 corresponds to Lemma F, and step 4 to the fixing lemma.

No disagreement remains with the security-model's §7.2 as corrected in review. Its gaps 1 (the precise forking instantiation) and 2 (the collision case analysis) are addressed by §3–§4 **at the written level**. The security model keeps them [open] until the Proof lane mechanizes them.

## 5. Beyond L_j

### 5.1 EUF-CMA (C-0)

This follows from Theorem A_i for either `i`, since `Adv^EUF ≤ Adv^{L_j}` (§2). **[argued]**

### 5.2 Theorem B_i: adversarial companion key (game K_j)

The Lean-shaped statement for Stage 7.3 is in §4.0, "Anticipated B_i and C_i statements".

**Theorem B_i.** **[argued]** Let `A` be an adversary in game K_j with success probability `ε`, under the query bounds of §1. The final Verify runs under the adversary's pair, so its `H_j` and `H_c` evaluations at `P_j*` count toward `q_j` and `q_c`. Then there is a DL_i solver `S`, running `A` twice, with **the same bound as Theorem A_i**:

```
Adv^{DL_i}(S) ≥ acc · (acc/q_F − μ_i/M),
ε ≤ acc + δ_i                (δ_i, q_i, q_c, q_F as in Theorem A_i)
```

No term in `q_j` appears, and no hardness assumption on `𝔾_j` is used.

**Algorithm `𝒜^K`.** This is `𝒜` of §4.1, with the oracle simulation (including Sign, which still signs under the honest pair `(P_1, P_2)`) unchanged. Only the final step differs. `A` outputs `(P_j*, ctx*, m*, σ*)`. If `P_j*` is the identity, or fails to decode in byte form, return `J = 0`. Otherwise run Verify under the pair with `P_i` in slot `i` and `P_j*` in slot `j`, and let `X* = ser_1 P'_1 ‖ ser_2 P'_2 ‖ h_1* ‖ h_2*` be the combiner input it used, where `P'_i = P_i` and `P'_j = P_j*`. Return `J = t(X*)` and `out = (R'_i, s_i*, e*)` if all of the following hold, and otherwise `J = 0`:
- Verify accepts;
- **the K_j predicate** `P_j* ≠ P_j ∨ (ctx*, m*) ∉ Q` holds;
- `X*` is not a programmed point;
- `X*` was first defined by an adversary query, not during this final Verify;
- none of `bad_sim`, `Coll_i`, `Late_i` occurred.

Every check uses only `𝒜`'s own tables, `Q` and the order of evaluations.

**Simulation (as §4.2).** The Sign oracle of K_j is the Sign oracle of L_j. The adversary's later choice of `P_j*` does not change any answer, so §4.2 and its bound `Pr[bad_sim] ≤ q_S(1/n_i + q_i/(n_i − 1) + q_c/M)` apply unchanged. **[argued]**

**Bad events (as §4.3).** `Coll_i`, `Late_i` and `Unq` are defined and bounded exactly as in §4.3. `Late_i` compares each new `H_i` output with the `h_i` field of every defined combiner point, whatever key fields that point carries, so combiner queries containing adversarial companion keys are already covered by the count `q_c`. **[argued]**

**Lemma B (no programmed forgery in K_j).** If `A` wins K_j and `¬Coll_i`, then `X*` is not a programmed point. **[argued]**

*Proof.* Every programmed point has the form `ser_1 P_1 ‖ ser_2 P_2 ‖ h_1 ‖ h_2` with the honest keys. The widths of `ser_1` and `ser_2` are fixed, so the slot-`j` field occupies the same byte range in every combiner input.
- *Case `P_j* ≠ P_j`.* `ser_j` is injective, so the slot-`j` field of `X*` differs from that of every programmed point. Hence `X*` is not programmed. This case uses neither `Q` nor `¬Coll_i`.
- *Case `P_j* = P_j`.* The K_j predicate then requires `(ctx*, m*) ∉ Q`. `X*` is a combiner input under the honest pair, so the no-programmed-forgery lemma of §4.3 applies verbatim. ∎

**Fixing (as §4.3).** The recomputed inner input `u* = u_i(R'_i, P_i, ctx*, m*)` contains only the honest `P_i`. The fixing lemma involves only `H_i`, the `h_i` field of combiner points, and the bad events above, so it holds unchanged: under `J ≥ 1`, `u*` was first evaluated before `X*` was first defined, and it is the unique `H_i` preimage of `h_i*`. **[argued]**

**Forking and extraction (as §4.4).** Apply Lemma F to `𝒜^K` with `φ = φ_i`. If the fork succeeds:
1. Both runs share the prefix before the `J`-th focus occurrence, which is the first definition of `X*`. So `X*` is the same string in both runs. Its slot-`j` field is fixed, so **both runs output the same `P_j*`**. In particular both runs fall in the same case of Lemma B. **[argued]**
2. Steps 2–4 of §4.4 apply verbatim. They use only `u*`, `R'_i`, `P_i` and the `i`-th response relation, and `P_j*` appears in none of them. `DCS.extract_secret` gives `x` with `x G_i = Y`. **[proved]** (RESULTS.md) for the extraction step, and **[argued]** for the rest.

Hence `Adv^{DL_i}(S) ≥ frk ≥ acc(acc/q_F − μ_i/M)`, with `acc` bounded as stated. ∎ **[argued]**

**Efficiency.** As §4.5, plus decoding `P_j*` once per run. Verify under `(P_i, P_j*)` costs the same four scalar multiplications. **[argued]**

**Remarks.**
- A forgery that reuses an honest `σ` on a queried message with `P_j* ≠ P_j` is an instance of the first case: `X*` is fresh, so the reduction forks on it like any other forgery. The attack cost in §7 R4 is the generic side of the same fact.
- The proof uses the key-bound combiner. Under VNOKEY the first case of Lemma B fails: `X* = h_1* ‖ h_2*` can equal a programmed point if `h_j* = h_j`, which needs an `H_j` collision between inputs that differ in the key field. That is the extra `q_j²/(2M)` in §8. **[argued]**

### 5.3 Theorem C_i: broken companion group (game B_j)

The Lean-shaped statement for Stage 7.4, including the fork with a deterministic oracle, is in §4.0.

Use `𝒜^K` with access to DL-O_j, forwarding `A`'s queries. DL-O_j is deterministic. Under the contextual fork, its answers in the prefix are preserved, and its answers in the second completion are the same function of the queries. No probability above changes, so `S` is a solver for `DL_i^{DL-O_j}` with the bound of Theorem B_i. It makes at most `2q_O` oracle calls if `A` makes `q_O`. **[argued]** Whether `DL_i^{DL-O_j}` holds for secp256k1 and P-521 is SPEC O-7: **[open]**.

### 5.4 SUF variants

In the no-programmed-forgery lemma, replace the `Q` contradiction with the §7.4 argument in security-model: with equal `X*`, `¬Coll_i`, `¬Coll_j` and canonical scalars, `σ* = σ`. That adds `q_j²/(2M)`. In SUF-K_j the first case of Lemma B is unchanged. **[argued, sketch]**

### 5.5 Tightness

Theorems A_i and B_i are non-tight, losing a factor of about `q_F`, as the forking lemma does for Schnorr. No tight or algebraic-group-model version is attempted. **[open]**

## 6. Frozen variants (Stage 7.6)

These definitions were frozen on 2026-12-10, before any experiment. Each variant differs from SPEC v0.1 in exactly the listed points, and keeps v0.1 for everything else: groups, `ser_i` and key decoding, scalar widths and canonical ranges, the domain `𝒟`, signing, and Verify steps 1–6. A variant may add a `ChallengeInvalid` check after step 2. The executable definitions are in `reference/variants.py`.

| Id | Changes from SPEC v0.1 |
|---|---|
| **V0** | None |
| **VSRC** (source-derived) | One untagged hash `h = SHA-256` for all three roles: `e_1 = h(ser_1 R_1 ‖ ser_1 P_1 ‖ m)`, `e_2 = h(ser_2 R_2 ‖ ser_2 P_2 ‖ m)`, `e = h(e_1 ‖ e_2)`. There is no tag, suite ID, context or length prefix, and no key in the combiner. `ctx` must be empty, otherwise `ContextUnsupported`. |
| **VNOKEY** | The combiner is `H_c(h_1 ‖ h_2)`, so the keys appear only in the inner hashes |
| **VRED** | The transmitted challenge is `e := int(H_c(X)) mod n_1`, as 32 bytes, with `c_1 = c_2 = int(e)`: one common challenge domain `[0, n_1)`. Verify adds `ChallengeInvalid` if `int(e) ≥ n_1` |
| **VTRUNC(b)** | The challenge is `c = ⌊int(H_c(X)) / 2^{256−b}⌋`, sent as a 32-byte integer, with `c_i = c mod n_i`. Verify adds `ChallengeInvalid` if `c ≥ 2^b` |
| **VZREJ** | Sign refuses, and Verify returns `ChallengeInvalid`, when `c_1 = 0` or `c_2 = 0` |

**VSRC normalizations** relative to the [source post](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/1). Item (a) corrects an apparent typo. Items (b)–(e) are choices this variant makes where the post is silent or inconsistent. Item (f) keeps the post as written.

- (a) Typo correction: `R_5 = k_5 G_5`, not `x_5 G_5` (SPEC §1 item 2).
- (b) The inner field order is `(R, P, m)`. That is how the post's shared-`e` section defines `e_2` and `e_5` and writes verification. Its expanded signing line writes `(P, R, m)`.
- (c) Encoding choice (this variant's, not the post's): tuples are plain concatenation, points are SEC1 compressed with fixed width, `m` is a raw suffix, and the combiner takes the 64-byte `e_1 ‖ e_2`. The post gives no encoding. This one parses uniquely, because every field before `m` has a fixed width.
- (d) The tuple order `(s_2, s_5, e)` follows the post. The scalar widths 32, 66 and 32 are this variant's choice. The post leaves the P-521 ("BIP340.521") encoding open.
- (e) Range, key and identity checks follow v0.1. The post is silent on them.
- (f) The post's single shared `h` is kept, as the charter requires, so the three roles share one oracle.

A result about VSRC is a result about this defined variant. It is not about any other byte construction the post might be read as describing.

## 7. Attack reports

Each report names the variant, the game, the adversary's capabilities, how to reproduce it, and how its cost scales. Reproduction: `python3 -I reference/attacks.py --scaling --seeds 32` (20 s; 2026-12-10, Python 3.14.8), and the tests in `reference/test_variants.py`.

| Attack | Variant | Game | Mean trials | Expected |
|---|---|---|---|---|
| R1 `challenge_guess` | VTRUNC(4) | EUF-CMA | 20 | 16 |
| R1 `challenge_guess` | VTRUNC(8) | EUF-CMA | 217 | 256 |
| R1 `challenge_guess` | VTRUNC(12) | EUF-CMA | 3661 | 4096 |
| R1 `challenge_guess` | VTRUNC(16) | EUF-CMA | 71151 | 65536 |
| R2 `companion_grinding` | VTRUNC(4) | L_1 | 15 | 16 |
| R2 `companion_grinding` | VTRUNC(8) | L_1 | 259 | 256 |
| R2 `companion_grinding` | VTRUNC(10) | L_1 | 1052 | 1024 |
| R3 `zero_residue`, toy | V0 | L_2 | 58830 | 65521 |

Each mean is over 32 seeds. Under the geometric approximation of R1 and R2, which holds over the measured range, the relative standard error is about 18%.

**R1. Challenge guessing.** VTRUNC(b), game EUF-CMA. The adversary has no key and makes no signing query. It needs only the public keys and hash evaluations. Real secp256k1 and P-521 arithmetic is used.
- Method: fix `(s_1, s_2, c)` and set `R_i = s_i G_i − c_i P_i`. Vary the message until the truncated combiner output equals `c`.
- Success probability after `t` **fresh** combiner definitions is `1 − (1 − 2^{−b})^t ≤ t/2^b`. Distinct messages give distinct inner inputs, but their digest pairs `(h_1, h_2)` can repeat. A repeat gives no fresh combiner input, and among `t` trials that happens with probability at most `t(t − 1)/(2M²)`. So the per-trial success probability is `2^{−b}` up to that allowance, and the expected cost is about `2^b` trials, plus two scalar multiplications per curve in total. **[argued]** The measured scaling below is consistent with this approximation.
- **Measured:** only the truncated instances `b ∈ {4, 8, 12, 16}` (table above). The forgery is accepted by VTRUNC(b) and rejected by V0 (test `test_challenge_guess_real_curves`).
- **Extrapolated to V0** (`b = 256`, not run): the same strategy succeeds with probability about `t/2^256` after `t` evaluations, in EUF-CMA and hence in every game of §2. Every security statement for V0 is therefore bounded by a term of order `t/2^256`, whichever curve survives. **[argued]** This is a statement about one strategy's success probability, kept symbolic per the charter. It does not settle whether the 32-byte challenge is adequate (O-1, O-2 stay [open]), and it disproves nothing about V0. For comparison, [Delving post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3) states that "a 256-bit $e$ hash suffices". **[expert claim]** Nothing here depends on it.
- Matching side: the `q_c/M`-type terms and the fork term `μ/M` in Theorem A_i. **[argued]**

**R2. Companion grinding.** VTRUNC(b), game L_1. The adversary knows `x_1` (secp256k1 broken). The message is fixed, and only the broken component's nonce `k_1` varies.
- Cost: about `2^b` trials, with one secp256k1 point addition per trial. That is a geometric approximation: distinct nonces `k_1` can give the same `h_1` (an `H_1` collision, probability at most `t²/(2M)` among `t` trials), and then the combiner input repeats. The nonce enumeration cycles only after `n_1 − 1` trials. The approximation is claimed only for `t ≪ min(√M, n_1)`, which covers the measured range. **[argued]**
- Meaning: with this strategy, adaptive control of the broken component's combiner contribution gives one fresh challenge per combiner evaluation, as security-model §8 argues. The measurements show no advantage beyond that for this strategy. **[argued]**
- This is evidence about one strategy. It is not a proof that no better strategy exists (O-1 stays [open]). Theorem A_2 is the proof-side statement for V0.

**R3. Zero residue.** V0, game L_2. The adversary knows `x_2` and does not use `x_1`.
- Method: grind messages until `c_1 = 0`. Then `s_1 = k_1` satisfies component 1.
- Cost: `M / |φ_1^{-1}(0)|`. That is about `n_1 = 65521` in the toy suite, as measured, and `2^255` in the real suite, where `φ_1^{-1}(0) = {0, n_1}` (`test_real_zero_residue_set`).
- **A toy forgery alone disproves nothing.** Toy discrete logs are trivial, and the real-suite cost is far beyond the DL cost on secp256k1. Its value is to show why VZREJ and V0 differ only by a term of order `μ_1/M` per combiner evaluation.

**R4. Heuristic analysis of attacks that were considered and not found.** No reproducible searches were run for these. They are generic estimates in H-ROM. **[argued, heuristic]**
- **Key substitution under V0.** Fix an honest `σ = (s_1, s_2, e)` on `(ctx, m)`. A different key pair under which `σ` verifies needs a new combiner input `X' ≠ X` with `H_c(X') = e`. Each fresh `H_c` evaluation hits the fixed `e` with probability `1/M`, so `t` evaluations succeed with probability at most `t/M`.
- **Companion-key reuse under VNOKEY and VSRC (game K_j).** The adversary knows `x_j`, has a fixed honest `σ` on a queried message, and has `t` hash evaluations. It wants acceptance under `P_j* ≠ P_j`. Since `R'_i` and `c_i` are fixed by `σ`, acceptance needs **either** the inner digest to match, `h_j* = h_j`, which is a second preimage on a fixed target, **or** a different combiner input `h_i ‖ h_j*` whose output equals the fixed `e`. Both have probability at most `t/M`.
- **Cross-role reuse in VSRC.** See §8.
- **Cross-suite reuse.** The signature lengths differ, so it is rejected at step 1.

**R5. Residue-comparing verifier (separation, toy only).** This is a hypothetical verifier that accepts when the recomputed residues `(c_1, c_2)` match, instead of the bytes.
- In the toy suite it accepts vector `toy-hashed-e-partner-minus-n1n2`, a second signature for the same message, so it breaks SUF.
- In the real suite the joint map `e ↦ (c_1, c_2)` is injective, because `c_2 = int(e)` (`DCS.real_second_reduction_identity`, **[proved]** (RESULTS.md)). So that verifier is equivalent to V0's.
- The separation therefore does **not** survive real parameters. **[argued]** Byte comparison (SPEC §7 step 6) avoids the question entirely.

## 8. Transfer map

Bounds are relative to Theorem A_i in §4, with `q` the total of the relevant oracle evaluations.

| Variant | A_i (L_j) | B_i (K_j) | C_i (B_j) | Notes |
|---|---|---|---|---|
| V0 | §4 | §5, same bound | §5, relative to O-7 | Baseline |
| VZREJ | Transfers with an extra `2q_c/M`. Couple VZREJ and V0 on a common oracle. The games differ only if some fresh `H_c` output lands in `{0, n_1}`, the raw outputs with a zero residue in the real suite. Any such output is a fresh uniform value, so the bound covers adaptively chosen signing messages that revisit exposed points. In the toy suite the set is larger (`μ`-weighted), and the term is `q_c·|{e : c_1 = 0 ∨ c_2 = 0}|/M` | Same | Same | Equivalent up to that term. **[argued]** |
| VRED | Transfers with three changes. (i) The simulator samples a uniform **raw** output `u ← {0,1}^256`, transmits `e = u mod n_1` and programs `H_c(X) := u`. (ii) The composed residue maps `φ_i(u) = (int(u) mod n_1) mod n_i` have maximum fiber 2 **for both** `i`, so the fork term is `2/M` in A_1 and in A_2. (iii) `Unq ≤ 2/M`, since a fresh raw output reduces to a fixed transmitted value with probability at most `2/M`. A_2 loses its injectivity, and A_1 gains nothing | Same | Same | Signs identically to V0 unless `int(H_c) ≥ n_1`, probability about `2^−127.7` per point (`test_variants_are_distinct`). Moving the reduction into the challenge does not remove the residue issue. **[argued]** |
| VTRUNC(b) | Transfers with a raw-oracle adapter. The simulator samples a uniform raw `u ← {0,1}^256`, transmits `c = ⌊u/2^{256−b}⌋` and programs `H_c(X) := u`, so `H_c` answers stay full-width and indistinguishable. Lemma F is applied to the composed map `ψ_i(u) = (⌊u/2^{256−b}⌋) mod n_i`. Its maximum fiber is `μ_i^{(b)} = 2^{256−b} · ⌈2^b/n_i⌉`, so the general fork term is `μ_i^{(b)}/M = ⌈2^b/n_i⌉/2^b`. Only when `2^b ≤ n_i` does it simplify to `2^{−b}`. For `b = 256`, VTRUNC is V0 and A_1 keeps `2/M`; toy orders leave that range at small `b`. The programming-conflict term stays `q_c/M`, because the simulator aborts on an already-defined combiner **input**. `Unq ≤ μ_i^{(b)}/M` in general, which is `2^{−b}` in the injective range. The inner-hash `Coll_i` and `Late_i` terms keep `M = 2^256` | Same | Same | R1 shows a matching `2^b`-trial strategy. **[argued]** |
| VNOKEY | Unchanged (keys honest) | Extra `q_j²/(2M)`: a programmed `X*` with `P_j* ≠ P_j` now requires an `H_j` collision | Same as B_i | **[argued]** |
| VSRC, **real suite only** | Transfers with one oracle `h`, `q_h` = all definitions. Replace `q_i, q_c` by `q_h` in every term | Extra `q_h²/(2M)`, as VNOKEY | Same | The combiner and inner domains are disjoint in the real suite (below). No separation from V0 found in these games. No `ctx` binding, by definition. **[argued]** |
| VSRC, toy suite | **[open]**. The combiner and inner roles overlap, so §4.1's replay adapter does not apply as written | — | — | Needs shared-table indexing and new simulation, bad-event and selection lemmas |

**Out of scope: an other-scheme output as the challenge.** Delving post 2 ([post-9954](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2)), retracted by its author, uses a hash of the SHRINCS signature as the P-521 challenge. Post 3 ([post-9961](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3)) calls it a reinvention of Birds-of-Prey 2, and post 4 ([post-9962](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4)) agrees that its assumption (an information-theoretic commitment to `e`) is strong. That is a **different construction**. In every variant above, each component's contribution to the combiner is a hash of that component's own transcript, never another scheme's output. None of the theorems or transfers here apply to it, and it is not analysed.

**VSRC role domains.** Combiner inputs are exactly 64 bytes. In the real suite, inner inputs are at least 66 bytes (component 1) and at least 134 bytes (component 2). So the combiner role is disjoint from both inner roles, and programming `h` at a combiner point never fixes an inner value. The two inner roles do overlap: a component-1 input of length at least 134 can also parse as a component-2 input. The reduction never programs inner points, though. The overlap only merges the inner tables, which `Coll` and `Late` already cover with the total count `q_h`.

In the toy suite, inner inputs can be 64 bytes long (`|m| = 60` for component 1), so combiner and inner roles overlap. An inner evaluation, including one made during Sign, can then define a future combiner input, and programming a combiner point can define an inner value. §4.1 assigns `ρ` indices only to fresh `H_c` definitions, so it does not cover these cases. A toy-suite transfer would need shared-table indexing and new simulation, bad-event and selection lemmas. It is **[open]**. Toy VSRC has no security anyway, so this matters only for consistency checks. Domain separation from other protocols that use plain SHA-256 is outside these games. **[open]**, and out of scope.

## 9. Assumption O-7: what a "one curve broken" claim needs

### 9.1 Which theorem needs which assumption

| Game | What the adversary gets about 𝔾_j | Theorem | Assumption on 𝔾_i |
|---|---|---|---|
| L_j | the honest `x_j` | A_i (§4) | DL_i only |
| K_j | `x_j`, and it may choose its own `P_j*` | B_i (§5.2) | DL_i only |
| B_j | `x_j`, `P_j*`, and an oracle DL-O_j solving any `𝔾_j` instance | C_i (§5.3) | `DL_i^{DL-O_j}` (SPEC O-7) |

A_i and B_i use only the plain DL_i assumption. **[argued]** O-7 enters only through C_i, the game where the adversary can solve discrete logarithms in `𝔾_j` on points of its choosing.

**When O-7 is plain DL_i (a classical break).** Suppose the break of `𝔾_j` is a classical algorithm `D_j` that takes time `T_D` per instance and errs with probability at most `η` per call. Replace each DL-O_j call of a relativized solver `S` (time `T_S`, `q_O` calls) by a run of `D_j`. The result is an ordinary DL_i solver with time about `T_S + q_O·T_D` and success at least `Adv(S) − q_O·η`. So, for a classical break, **`DL_i^{DL-O_j}` at budget `(T_S, q_O)` follows from ordinary DL_i hardness at the combined budget `T_S + q_O·T_D`**, with the same setup, storage and advice available in both experiments. **[argued]** Oracle access is not free at the original budget. The reduction is a statement at the combined cost, so asymptotically (for efficient `D_j`) it needs no new kind of assumption, while concretely the DL_i budget must include `q_O·T_D`. The error term `q_O·η` assumes that the error bound holds for each adaptively chosen call. In particular, an adversary that already holds an efficient secp256k1 algorithm is covered by Theorem B_i plus ordinary DL hardness in P-521 against algorithms of the combined cost.

O-7 is genuinely stronger than DL_i only when DL-O_j is a capability that the DL_i experiment does not also grant. Examples:
- a device that is not an efficient classical algorithm, such as a quantum computer large enough for 256-bit curves but not for 521-bit ones;
- precomputation or advice tied to secp256k1, **if** the plain DL_i experiment is taken not to grant the same advice;
- an idealized oracle.

Two cases need to be kept apart:
- **Classical access to a quantum device.** A classical adversary that queries a stateless device through a classical interface, receiving only logarithms in `𝔾_j`, fits the relativized classical experiment exactly. A quantum implementation of the device does not by itself break the classical replay argument.
- **General quantum adversaries.** Superposition hash queries (QROM) and the replay of quantum state are outside this document. That case is out of scope (charter: no quantum-security claims), and **[open]**.

**Two different ways the hybrid premise can fail.** In each direction (`i = 1` or `i = 2`), keep apart:
- **An O-7 separation.** Standalone DL_i stays hard, but DL_i *with* the DL-O_j capability becomes easy at comparable resources and success probability. This is exactly the gap between the two assumptions. §9.2 argues against it, and §9.3 describes what it would have to look like.
- **A correlated break.** Whatever breaks `𝔾_j` also breaks `𝔾_i` on its own. Then the surviving-hardness premise DL_i itself has failed, and no hybrid assumption helps. This is not an O-7 separation. "DL_i is hard" is a conjecture about each curve, and whether breaks of the two curves are correlated is a judgement about where breaks come from. No proof can settle it. **[open]**

### 9.2 Justification

**(a) Generic-group statement.** **[argued]**
- **Model.** `𝔾_i` and `𝔾_j` are two generic groups of prime orders `n_i ≠ n_j`, with independent representations. We use the **handle-based** formulation, in the style of Maurer: the adversary refers to group elements only through handles it has been issued, so it never submits an unissued label. The adversary gets a group-operation oracle for each group and an oracle DL-O_j that returns the discrete logarithm of any issued `𝔾_j` handle. It receives a handle for `x·G_i`, with `x` uniform in `F_i^×`. (In Shoup's random-encoding model, an unissued string is a valid label with probability that depends on `n_j` and the label-space size. An exact simulation would sample validity and the logarithms of new labels lazily. The handle model avoids that bookkeeping.)
- **Claim.** Any such adversary making `t_i` group-operation queries in `𝔾_i`, and any number of queries to the `𝔾_j` oracles, succeeds with probability `O((t_i + 1)²/n_i)`. That is the generic DL bound; the precise constant is not asserted here.
- **Proof sketch.** The `𝔾_j` encoding and its oracles are independent of `x` and of the `𝔾_i` encoding. So a simulator `B` with access only to the `𝔾_i` oracle can sample its own random encoding of `ℤ/n_jℤ` and answer every `𝔾_j` operation and every DL-O_j query itself. It knows the logarithm of every `𝔾_j` handle it issues, so these simulated answers have exactly the right distribution. `B` then has the same success probability while making only `t_i` queries in `𝔾_i`, and Shoup's bound applies to `B`.
- **Coprimality.** If the pair is instead modelled as a single generic group, the product group has order `n_i n_j`. With `n_i ≠ n_j` prime it is cyclic and splits into its two prime-order parts (Pohlig–Hellman), and the generic lower bound for the `n_i` part is `O((t + 1)²/n_i)`, where `t` counts all product-group operations.
- **Group theory.** Since `n_i ≠ n_j` are prime, every homomorphism `𝔾_i → 𝔾_j` or `𝔾_j → 𝔾_i` is trivial. So no **direct group-homomorphic transfer** of a DL instance between the two groups exists. **[argued]** This is elementary group theory. It does not exclude non-homomorphic or indirect connections (§9.3).

**(b) Limits of the idealization.** The generic model treats point encodings as random labels. Real curves have explicit coordinates, and every successful non-generic ECDLP attack uses them. So (a) rules out only attacks that ignore the representation of `𝔾_i`. **[argued]**

**(c) How secp256k1 and P-521 relate to the idealization.** These are standard public facts about the two curves. This lane has not checked them, apart from the orders and fields that `reference/test_curves.py` verifies.

| Property | secp256k1 | P-521 | Relevance |
|---|---|---|---|
| Base field | `p_1 = 2^256 − 2^32 − 977` | `p_2 = 2^521 − 1` | different prime characteristics. This rules out nothing by itself; it is listed because standard transfer methods work within one field |
| Group order | prime `n_1 < 2^256` | prime `n_2 ≈ 2^521` | distinct primes, so no non-trivial direct homomorphism. An isogeny defined over a common finite field preserves its rational-point count. These curves have different characteristics, so no elliptic-curve isogeny links them |
| Special structure | `j = 0` (`a = 0`): an order-6 automorphism and the GLV endomorphism | `a = −3`; no small-CM structure is known to be exploitable | the best-known secp256k1-specific speedup is a constant factor in Pollard rho (about √3 from the automorphism, beyond negation), which has no analogue on P-521 |
| Pairing transfer (MOV/Frey–Rück) | embedding degree huge | embedding degree huge | neither curve's discrete log maps to a small finite field |
| Anomalous (Smart); Weil descent through a proper subfield | not anomalous; prime field, no proper subfield | not anomalous; prime field, no proper subfield | these standard attacks do not apply |

None of these is a proof. They record that the **named** standard routes (direct homomorphic transfer, low-embedding-degree MOV/Frey–Rück transfer, anomalous-curve attacks, and Weil descent through a proper subfield) are either inapplicable to both curves or specific to secp256k1. **[argued, standard facts not checked here]**

### 9.3 What a counterexample to O-7 would have to look like

By §9.2(a), any algorithm that breaks `DL_i^{DL-O_j}` while DL_i stays hard must be **non-generic in `𝔾_i`**: it has to use the coordinate representation of P-521 (or secp256k1) points. The routes it could take:

1. **A transfer map.** There is no direct homomorphic transfer, by distinct prime orders. A transfer would have to be some non-homomorphic or indirect correspondence that still carries logarithms, and none is known for any pair of unrelated curves.
2. **A shared third structure.** Both discrete logarithms could map into a common group where the DL-O_j answers help. Low-embedding-degree pairing transfer is excluded by the embedding degrees, and standard Weil descent needs a proper subfield, which prime fields lack. Other indirect constructions are not excluded by any fact recorded here.
3. **DL in 𝔾_j as a subroutine.** An index-calculus-style method for P-521 could use secp256k1 logarithms in its relation-finding or linear-algebra step. Known elliptic-curve index-calculus attempts, such as summation polynomials over prime fields, do not use logarithms in another group, and none is sub-exponential for these parameters.
**An O-7 separation report** would name, for one direction `i`, an algorithm that solves DL_i with DL-O_j access at resources and success probability where standalone DL_i is believed hard. It is not enough to beat the generic `√n_i` cost: an algorithm faster than generic can still be infeasible. None is known in either direction. **[argued]** for "none known", and **[open]** for the assumption itself.

**Correlated breaks are a separate risk** and are not an O-7 separation. A break of secp256k1 could come from an idea that also breaks P-521 on its own, for example a general advance in ECDLP, or the reverse. Then DL_i itself fails and neither component survives, so the hybrid argument has nothing to say. Shor's algorithm is the extreme case: it breaks both curves, and only the resource gap between 256-bit and 521-bit instances separates them. **[open]**

## 10. Plain reading of the bounds

**Charter note.** The charter allows only symbolic bounds, with no concrete security bits. This section evaluates the symbolic bound at stated hypothetical inputs, as illustrative arithmetic. The DL advantage it plugs in is a hypothesis (the generic bound), not a claim about the real curves. Nothing here is a bit-security claim.

**Inverting the bound.** From Theorems A_i and B_i, `acc² ≤ q_F·Adv_DL + q_F·acc·μ_i/M`, so `acc ≤ √(q_F·Adv_DL) + q_F·μ_i/M`. Hence **[argued]**

```
ε ≤ √(q_F · Adv^{DL_i}(S)) + q_F·μ_i/M + δ_i.
```

Here the solver's time `T_S` is about `2T_A` (two runs of the adversary, of time `T_A`) plus `O(Q_S)` group operations and table work.

**Ordinary Schnorr, for comparison.** The textbook forking reduction for single-curve Schnorr in the ROM (Pointcheval–Stern, Bellare–Neven) has the same shape: `ε ≲ √(q_h·Adv^{DL}) + q_h/n + q_S·q_h/n + …`. **The leading forking term `√(q·Adv)` matches ordinary Schnorr's textbook reduction in each surviving direction** (comparing with full-field challenges for the `q_h/n` terms). **[argued]** The full bounds differ in:
- the residue term `q_F·μ_i/M`, which is about `2q_F/2^256` for A_1;
- inner-hash collision and late-preimage terms of order `q²/2^256`, which come from the 256-bit inner digests and challenge;
- simulation terms that use `n_i − 1` rather than `n_i`.

**Illustrative arithmetic.** Inputs (hypothetical):
- `Q^A_c = q_F = 2^64` combiner queries, `Q^A_i ≤ 2^64` inner queries, and `Q_S = 2^30` signatures. So `q_i, q_c ≈ 2^64`.
- A generic-operation budget for the solver of `t_S = 2^65`, stipulated directly: about two runs of an adversary with `T_A = 2^64`. This illustration assumes the simulation's table work, `O(Q log q)` in §4.5, fits within that budget. It is a simplifying assumption, not a derived fact.
- Generic DL advantage `Adv^{DL_i} ≈ t_S²/n_i`, as a hypothesis.

| Term | secp256k1 survives (A_1, `n_1 ≈ 2^256`) | P-521 survives (A_2, `n_2 ≈ 2^521`) |
|---|---|---|
| `√(q_F·Adv)` | `√(2^64·2^130/2^256) = 2^−31` | `√(2^64·2^130/2^521) ≈ 2^−163.5` |
| `q_F μ_i/M` | `2^−191` | `2^−192` |
| `q_i(q_i−1)/2M + q_i q_c/M` | `≈ 2^−127.4` | `≈ 2^−127.4` |
| `Q_S(1/n_i + q_i/(n_i−1) + q_c/M)` | `≈ 2^−161` | `≈ 2^−162` |
| **Dominant term** | the forking term, `2^−31` | the 256-bit hash terms, `≈ 2^−127.4` |

How to read the table:
- **With secp256k1 surviving,** the leading term matches ordinary secp256k1 Schnorr's textbook forking bound. Its looseness (`2^−31` with these inputs) is the familiar square-root loss of the forking lemma. This looseness alone demonstrates no attack, but a loose reduction also cannot show that the construction has no weakness in that range. Tighter Schnorr analyses use other models, such as the algebraic group model or one-more DL. They are not attempted here.
- **With P-521 surviving,** the forking term is negligible, and the bound is limited by terms of order `q²/2^256`, which come from the 256-bit inner digests and challenge. This is the quantitative face of O-2. Whether those terms reflect a real attack is **[open]**. §7 R1 found only a `q/2^256` generic strategy, and post 3's expert view is that 256 bits suffices **[expert claim]**.
- **Changing the inputs:** every term scales polynomially. With the DL advantage held fixed, doubling `q_F` multiplies the forking term by `√2`. If the solver's time also doubles under the quadratic generic hypothesis, the forking term grows by `2√2`. Doubling every hash-query count multiplies the quadratic hash terms by about 4.

## 11. Open items and requests

1. **Proof lane (7.1).** Please align the Lean games with §2, including the notes for Stage 7.1 alignment. Report any deviation in STATUS so this file can be updated, or so the disagreement can be recorded (charter "Disagreements").
2. **Proof lane (7.2).** Lemma F's fiber-aware subtraction is the one non-VCVio ingredient for A_1. The fixing lemma (§4.3) is the 7.0 prototype target.
3. **Security model.** Gaps 1–2 in security-model §7.5 now have written arguments here. They stay [open] there until mechanized, and that file will point here.
4. **Not attempted.** SUF in full detail, multi-user bounds, tight or algebraic-group-model bounds, and QROM (out of scope). O-7 is analysed in §9 but stays **[open]**.

## References

These were cited from memory. Check them before relying on any specific bound.

- M. Bellare, G. Neven. "Multi-signatures in the plain public-key model and a general forking lemma." ACM CCS 2006.
- V. Shoup. "Lower bounds for discrete logarithms and related problems." EUROCRYPT 1997.
- D. Pointcheval, J. Stern. "Security arguments for digital signatures and blind signatures." *J. Cryptology* 13(3), 2000.
- VCVio at `f1e63c780de398fb62206dd5890f27e1ad64e0e6`: https://github.com/Verified-zkEVM/VCVio (pinned by the Proof lane, not captured here).
