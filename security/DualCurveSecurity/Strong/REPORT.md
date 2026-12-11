# Stage 7.5: SUF-CMA variants

## Result and scope

**Kernel-checked:** SUF reductions for L_j, K_j and B_j in both survival directions,
for canonical SPEC v0.1 signature bytes over abstract decoded companion points
and the classical ROM used in Stage 7.1.
`Strong/All.lean` exports this stage; `Strong/Checks.lean` checks its dependencies
and certified theorem types. Shared exports and reports are reserved to the parent.

The source baseline is `9b5cae4`; the explicit B-oracle forwarding reuses Stage 7.4
from PR [#17](https://github.com/dghelm/dual-curve-schnorr/pull/17), reviewed at
`b70a2df` and squash-merged into main as `93be252`. The final topic branch
is based on `93be252`; rebasing preserved both reviewed SUF patches unchanged.
Only the new files under `Strong/` belong to this change. The final code revision
and dependency integration are recorded in the PR validation record.

Theorems are about abstract cyclic components and injective point encodings.
They do not establish concrete curve/decoder correctness, production nonce
security, constant time, concrete bit security or QROM security. Running time
remains argued; the resource theorems count draws and oracle calls.

**SUF-B reduces to DL_i relative to the companion-DL oracle. SPEC O-7 remains
open.** Its actual solver has type `OracleComp (unifSpec + DLSpec)`, forwards
queries in the initial run and replay, and never evaluates `companionLog`.
That total deterministic function occurs only in the game and the proof-side
interpretation. SUF-L and SUF-K reduce to ordinary nonzero-instance DL_i.

## Games and loss

`Games.lean` records every actual signing reply, including repeated requests and
`none`. A forgery is fresh when its exact `(Message, Envelope)` pair is absent;
Message includes context, and Envelope is `Option Bytes`. `none` cannot verify.
K/B retain `other ≠ honestCompanion ∨ freshPair`, including the changed-key win
on returned bytes. L is the syntactic honest-companion restriction of K.

Let M = 2^256, q_i = qa_i + qs + 1, and q_c = qaC + qs + 1. The original error is

```
error_i = qs (1/n_i + q_i/(n_i-1) + q_c/M)
          + q_i(q_i-1)/(2M) + q_i q_c/M + 1/M.
```

This stage proves

```
deltaStrong_i = error_i + q_j(q_j-1)/(2M),  j ≠ i,
a = (epsilon - deltaStrong_i)_+,
a (a/(qb+1) - mu_i/M)_+ ≤ Pr[DL solver wins],
mu_1 = 2, mu_2 = 1.
```

Lean's ENNReal subtraction is truncated. Positive-query corollaries use
`qb = qaC-1`, hence denominator qaC. Zero-query corollaries give
`epsilon ≤ deltaStrong_i` at qaC = 0.

The hypotheses are structural bounds on H1, H2, Hc and Sign for every adversary
public-key/leaked-scalar input, plus `qaC ≤ qb+1`. The companion H_j bound is
new; there is no companion late-preimage, zero-residue, encoding or branch-split
term. For B the predicates use `ordinary`, so companion-DL calls do not enter
the probability loss. The birthday term sharpens the older §5.4 sketch's q_j²/(2M)
and matches the Reference lane's anticipated statement.

## Kernel-checked path

- `Canonical.lean` proves response uniqueness for equal reconstructed points
  and raw challenge, including c_i = 0. Accepted bytes re-encode exactly by the
  core codec theorem. This is conditional uniqueness, not per-message uniqueness.
- `Recorded.lean` binds each signing-origin combiner cell to an actual returned
  canonical signature, both inner lookups and its actual reply-log entry.
  `signing_cell_replay` proves equal keys and exact pair membership outside both
  inner collisions. It excludes both K branches in one pointwise argument.
- `ReturnedProgram`, `ReturnedSign` and `ReturnedRun` preserve those witnesses
  through adaptive runs, failed signing calls and subsequent sticky-failure
  continuations. `Logging`, `SigningLog` and `SessionROM` identify the projected
  adversary query log with the actual game's signing-reply log and erase it
  without changing the source.
- `CompanionAccumulation` bounds non-Nodup companion-table values unconditionally
  by q_j(q_j-1)/(2M). Only H_j and Sign consume its slots; final Verify contributes
  the +1. Cache hits are free. There is no conditioning on fork success.
- `RawGame` and `SelectionBound` combine the entire SUF-K success event with
  badSim, the original collision/late flags, companion collision and the final
  `VerifierCell` guess exit. Each loss is paid once. The original nonzero-sampling
  simulator comparison applies to the logged continuation without another TV term.
- The actual source relaxes the B selector's eligibility gate. Selection requires
  successful final Verify, clear original flags and an adversarial-origin Hc cell;
  freshness is needed only to exclude programmed cells. Extra selections help T1.
  Reachability, fixing and extraction are proved for this source, with no external
  reachability or extraction premise. Replay focuses only on fresh unprogrammed
  Hc misses and resamples the suffix as agreed in Stage 7.1.
- The secp256k1 fork retains the distinct-reduce1 filter before erasure and reuses
  residue-aware Lemma F with penalty 2/M. P-521 uses the injective residue map
  and penalty 1/M. Both branches fix the full combiner input and companion key.
- `BrokenFirst`/`BrokenSecond` forward the companion service using Stage 7.4's
  generic source and fork. `resolve_main`, `resolve_solver` and
  `relative_experiment` connect this actual oracle solver to the resolved K
  solver only inside proofs.

## Public results

| Game | Surviving group | Headline | Solver target |
| --- | --- | --- | --- |
| SUF-L | secp256k1 | `Strong.First.theorem_suf_L₁` | ordinary DL₁ |
| SUF-L | P-521 | `Strong.Second.theorem_suf_L₂` | ordinary DL₂ |
| SUF-K | secp256k1 | `Strong.First.theorem_suf_K₁` | ordinary DL₁ |
| SUF-K | P-521 | `Strong.Second.theorem_suf_K₂` | ordinary DL₂ |
| SUF-B | secp256k1 | `Strong.BrokenFirst.theorem_suf_B₁` | DL₁ relative to DL-O₂ |
| SUF-B | P-521 | `Strong.BrokenSecond.theorem_suf_B₂` | DL₂ relative to DL-O₁ |

All names above have prefix `DualCurveSecurity`. Each family has `_queries`,
`_zero_queries` and `_with_budget`; the three have `_certified` versions with
prime facts discharged by `OrderPrimality`. L additionally has a certified
headline. `Checks.lean` checks the exact certified types.

L/K solver draws are bounded by 2(7N+6). B has the same primitive draw bound and
at most 2qO companion-DL calls. N structurally bounds all adversary queries,
including private draws and, for B, service queries. qO bounds service queries.
Failed replay branches are included. These are draw/call counts, not time bounds.

## Validation and reviews

Lean 4.36.0; VCVio is unchanged at
`f1e63c780de398fb62206dd5890f27e1ad64e0e6`; both manifests and core remain unchanged.
All heavy builds used LEAN_NUM_THREADS=8 and the shared build lock, one at a time.
With warm caches:

- `lake build` at the repository root passed: 6,408 jobs, 1.12 seconds,
  peak RSS 918,148 KiB after rebasing.
- In `security/`, `lake build DualCurveSecurity SecurityChecks DualCurveSecurity.Strong.Checks`
  passed after adding B: 8,541 jobs, 11.38 seconds, peak RSS 3,978,232 KiB.
  The unchanged proof tree passed again on `93be252`: 1.28 seconds,
  peak RSS 928,004 KiB, with all 8,541 jobs cached/replayed.
- `python3 -I .github/scripts/check_lean_sources.py` (298 tracked Lean files) and all four scanner tests passed.
- `python3 -I -m unittest discover -s reference -p 'test_*.py'` passed all 54 tests.
- `python3 -I reference/gen_vectors.py --check` and
  `python3 -I Proof/import_vectors.py --check` passed. These are runtime/vector
  checks, not evidence for the probability theorems.
- Disk: approximately 8.5 GiB for the security Lake workspace and 236 MiB for
  root Lake outputs; dependencies/build logs are untracked.

The final PR records exact validated code revision and any later integration reruns.
Reference returned **AGREE** on the plan, Games/Canonical, both K families and
corollaries, both L restrictions, and both relativized B families. Skeptical Codex
approved the plan, the L/K implementation and the final whole-stage artifact
with no required correctness revisions (2026-12-11).
No structural malleability was found in SPEC v0.1. Dropping range checks or
comparing only residues is a different verifier, outside these theorems.

## Dependency and runtime audit

The legacy-mode audit in `Strong/Checks.lean` loads private proof bodies and
traverses types and values, including cyclic dependencies and constructors. It
covers all project declarations, the pinned Schnorr headline and replay modules.
It traversed **3,322 roots and 43,586 dependencies**, finding exactly
`propext`, `Classical.choice` and `Quot.sound`. There are no new axioms or unchecked
proof declarations. Certified types retain the original structural budgets.

It inventories **64 extern and 26 implemented_by attributes**. The set of all 90
rows is identical to the central C-stage audit in the same build; none is new to
Strong. Runtime overrides are separate from kernel proof axioms and do not
certify an executable cryptographic implementation. Full inventory:

```text
extern Array.emptyWithCapacity
extern Array.getInternal
extern Array.mk
extern Array.push
extern Array.size
extern Array.toList
extern ByteArray.data
extern ByteArray.emptyWithCapacity
extern ByteArray.mk
extern ByteArray.push
extern ByteArray.size
extern Char.ofNatAux
extern Int.add
extern Int.decEq
extern Int.decLe
extern Int.decLt
extern Int.decNonneg
extern Int.divExact
extern Int.ediv
extern Int.emod
extern Int.mul
extern Int.natAbs
extern Int.neg
extern Int.negSucc
extern Int.ofNat
extern Int.sub
extern Int.tdiv
extern Int.tmod
extern Nat.add
extern Nat.beq
extern Nat.ble
extern Nat.decEq
extern Nat.decLe
extern Nat.decLt
extern Nat.div
extern Nat.divExact
extern Nat.gcd
extern Nat.gcd._unary
extern Nat.land
extern Nat.log2
extern Nat.mod
extern Nat.modCore
extern Nat.mul
extern Nat.pow
extern Nat.powMod
extern Nat.powMod._unary
extern Nat.pred
extern Nat.shiftLeft
extern Nat.shiftRight
extern Nat.sub
extern String.Internal.append
extern String.ofByteArray
extern String.ofList
extern String.toByteArray
extern String.utf8ByteSize
extern UInt32.ofBitVec
extern UInt32.toBitVec
extern UInt32.toNat
extern UInt8.ofBitVec
extern UInt8.ofNat
extern UInt8.toBitVec
extern UInt8.toNat
extern getObjTagNat
extern panicCore
implemented_by Array.foldlM => Array.foldlMUnsafe (unsafe=true)
implemented_by Bool.ctorIdx => Bool.ctorIdx._impl (unsafe=true)
implemented_by DCS.Reject.ctorIdx => DCS.Reject.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Accounting.Role.ctorIdx => DualCurveSecurity.Accounting.Role.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Fixing.Event.ctorIdx => DualCurveSecurity.Fixing.Event.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Origin.ctorIdx => DualCurveSecurity.Managed.Origin.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Spy.ctorIdx => DualCurveSecurity.Managed.Spy.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Table.ctorIdx => DualCurveSecurity.Managed.Table.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Survivor.ctorIdx => DualCurveSecurity.Survivor.ctorIdx._impl (unsafe=true)
implemented_by Except.ctorIdx => Except.ctorIdx._impl (unsafe=true)
implemented_by FiatShamir.Stateful.CmaQuery.ctorIdx => FiatShamir.Stateful.CmaQuery.ctorIdx._impl (unsafe=true)
implemented_by Int.Internal.Linear.Poly.ctorIdx => Int.Internal.Linear.Poly.ctorIdx._impl (unsafe=true)
implemented_by Lean.Grind.AC.Seq.ctorIdx => Lean.Grind.AC.Seq.ctorIdx._impl (unsafe=true)
implemented_by Lean.Grind.CommRing.Expr.ctorIdx => Lean.Grind.CommRing.Expr.ctorIdx._impl (unsafe=true)
implemented_by Lean.Grind.CommRing.Mon.ctorIdx => Lean.Grind.CommRing.Mon.ctorIdx._impl (unsafe=true)
implemented_by Lean.Grind.CommRing.Poly.ctorIdx => Lean.Grind.CommRing.Poly.ctorIdx._impl (unsafe=true)
implemented_by Lean.Grind.Linarith.Poly.ctorIdx => Lean.Grind.Linarith.Poly.ctorIdx._impl (unsafe=true)
implemented_by Lean.Name.anonymous => Lean.Name.anonymous._override (unsafe=true)
implemented_by Lean.Name.num => Lean.Name.num._override (unsafe=true)
implemented_by Lean.Name.str => Lean.Name.str._override (unsafe=true)
implemented_by List.attachWith => _private.Init.Data.List.Attach.0.List.attachWithImpl (unsafe=true)
implemented_by List.ctorIdx => List.ctorIdx._impl (unsafe=true)
implemented_by Nat.repr => Nat.reprFast (unsafe=false)
implemented_by Option.ctorIdx => Option.ctorIdx._impl (unsafe=true)
implemented_by Ordering.ctorIdx => Ordering.ctorIdx._impl (unsafe=true)
implemented_by Sum.ctorIdx => Sum.ctorIdx._impl (unsafe=true)

```
