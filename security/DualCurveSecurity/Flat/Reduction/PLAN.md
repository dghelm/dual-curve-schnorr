# VFLAT Phase 2: L/K reductions

Baseline: main `9967cb4`. This lane owns `Flat/Reduction/`, both survival
directions, and the security umbrella/central audit imports in its PR. Astra
owns Phase 1 `Flat/{Parameters,Scheme,Games,Adapter,...}` and the subsequent
C/SUF transfers. Implementation begins only after the Phase 1 PR merges.
This document is a plan, not a completed security theorem. Reference correspondence
and architecture review: AGREE; skeptical Codex plan review: APPROVED.
Scope is the real tagged suite; VFLATSRC and
toy-width transfers remain outside this implementation.

## Statement and exact loss

Use Astra's `DualCurveSecurity.Flat` suite and the actual `leakedExperiment`
and `companionExperiment`. For surviving index i, companion j = 3-i,
M = 2^256, qa adversarial H_f requests and qs signing requests, define

```
q_f = qa + qs + 1,
delta_flat,i = qs(1/n_i + q_f/(n_i-1)) + 1/M,
a = (epsilon - delta_flat,i)_+.
```

Prove `a(a/(qb+1) - mu_i/M)_+ <= Pr[ordinary DL_i solver wins]`, with
mu_1 = 2 and mu_2 = 1. The structural hypotheses are hashQuery <= qa and
signQuery <= qs for every key/leak input, and qa <= qb+1. Actual focused
fresh adversary misses are at most qa. Every successful program and the ONE
final verification count in q_f; Sign performs no hash evaluation apart
from installing its fresh programmed cell. Hits may be counted conservatively.

Deliver positive-query (`qb = qa-1`), zero-query, primitive-draw-budget and
OrderPrimality `_certified` corollaries for both L and K directions. At qa=0,
no selected adversarial origin exists and epsilon <= delta_flat,i(0,qs).
All statements target ordinary DL with no companion-DL oracle. C and SUF
remain Astra's scope, not consequences asserted by this PR.

## Frozen definition correspondence

The flat role is tagged by `SID ++ ascii "/flat"`; its one random-oracle
cache is shared by adversary, signing simulation and final verification.
Use Phase 1's `Flat.flatInput P R1 R2 P1 P2 m`, in that order, with
`m : Message = (ctx, bytes)` and the v0.1 length-prefixed message block.
`Flat.inDomain` uses InputLengthsValid 276 at real widths. Byte decoding,
scalar range checks, nonidentity keys/nonces, raw challenge comparison and
accepted zero residues remain Phase 1's semantics. No SPEC or game edits.

`Flat.flatInput_injective` directly fixes both reconstructed commitments,
both public keys and the complete message. `Flat.canonical_bytes_at_input`
identifies exact accepted byte envelopes at equal raw challenge. These are
encoding facts, not hash injectivity assumptions. Keep all inherited abstract
Suite/encoding hypotheses explicit; certified forms discharge scalar primality.

## What carries over and what disappears

| VSRC machinery | Flat transfer |
|---|---|
| One persistent byte table, origins and actual reply log | Keep |
| Concrete focus provenance and PathCfReachable | Keep, prove for flat handler |
| Contextual replay; independent suffix resampling | Keep unchanged |
| First's residue-distinct filter and Lemma F | Keep, penalty 2/M |
| Full-response/nonzero-nonce comparison; identity atom | Keep, 1/n_i per Sign |
| Monotone terminal definition cap and key averaging | Keep with q_f |
| Typed occurrence's same-prefix input | Keep; full flat input suffices |
| Nested fixing lemma and inner-trace safety | Drop |
| Inner collision and late-preimage flags/probabilities | Drop |
| Separate challenge-uniform combiner conflict q/M | Drop |
| Companion collision term (K or SUF) | Drop |
| Inner-call reorder and cross-role-length arguments | Drop |

Administrative reuse may use `Source.Reduction.State`, `FocusSpec`, primitive
interpretation, canonical table lemmas and `LocatedFocus`. Its trace/origin
bookkeeping is reusable at arbitrary inputs. Any inherited collision/late
fields stay inert and are NEVER selection hypotheses or error events. The
fork argument will compare the complete spy-marked flat input in the typed
occurrence's strict prefix, not the old digest projection or fixing lemma.
The nested StoredReply/input registry is unused; a flat-specific invariant
records actual returned canonical replies at programmed inputs.
No 64-byte query-shape guard applies to flat focus: every fresh adversarial
H_f miss is eligible. If a clean smaller state is preferable after the API
review, retain the same concrete provenance property and one actual cache.

## Simulation and accepted-game T1

Check inDomain before any random draw or program. On a valid Sign request,
draw e uniformly and s_i from the full scalar field;
form R_i = s_i G_i - reduce_i(e) P_i. Abort on identity. Draw the honest
companion nonce directly from nonzero scalars. Construct the one flat X,
abort if X is already defined, otherwise program H_f(X)=e and log the actual
canonical returned bytes. Domain failures return/log none without badSim.

For a fixed pre-state, reparameterize s_i as k_i + reduce_i(e) x_i.
Off identity, k_i is uniform nonzero; the one identity atom costs 1/n_i.
For every fixed companion nonce, flatInput injectivity makes the map from
k_i to X injective. The table-hit bound is therefore definitions/(n_i-1).
The programming conflict is exactly this event; do not charge q_f/M again.
The challenge is pre-drawn, but X in this normalized view is independent of
it. Do not condition a uniformity claim on successful signing or selection.

An honest proof-side signer uses the actual cached answer when X is old,
and the pre-drawn challenge when fresh. Off badSim it dominates the full
simulator on complete replies/states. Project to the actual Phase 1 signer,
ROM cache and exact byte reply log, then lift through adaptive adversaries.
Use a monotone terminal definition cap q_f and charge only qs signing calls.
The identity atom is charged once, not again as an extra TV game-hop loss.

## Clean classification and T2+T3

Factor classification BEFORE EUF or SUF freshness. Accepted final verification
has exactly three possible origins for its flat input:

1. Signing program: flatInput injectivity and canonical bytes give the honest
   companion key and the exact (message, byte envelope) in the actual reply log.
2. Adversary miss: select it if badSim is clear.
3. Final verification miss: a fresh raw challenge guess, charged 1/M.

Both K branches (changed companion OR fresh message) are excluded pointwise
in case 1. Retain the replay disjunct for Astra's strong variants. Combine
all K wins in ONE event inclusion; no branch-split factor or extra delta.
There are no hash-collision hypotheses in this deterministic exclusion.

Prove source PathCfReachable from the actual cache-origin/focus log invariant.
At the same selected occurrence, the full administrative marker in the common
prefix fixes X in both completions. flatInput injectivity fixes the surviving
commitment and key directly, even if arbitrary other hash answers collide.
P-521 uses raw-distinct challenges; secp256k1 uses the existing residue filter.
Extract with the existing component special-soundness lemmas. Average over
actual nonzero keygen in its accepted order, replacing only the companion
sampler by its proved direct law. Derive L by the honest-companion restriction.

## Resource account, integration and review

Expected conservative source bound: 4N+3 FocusSpec requests, if N bounds all
adversary requests including randomness. Sign uses at most 4 (three private
draws and one program spy), a hash miss 2, final Verify 2, and companion setup 1.
Replay then costs at most 2(4N+3); primitive interpretation consumes at most one
integer draw per request, and spies consume none. Prove this against the actual
source, including abort paths. This is an upper-bound draw count; running time
remains argued. Revise the number if concrete implementation requires it.

After the Phase 1 merge, implement under `Flat/Reduction/`, coordinate concrete
handler/selector/probability interfaces with Astra, obtain Reference statement
correspondence and skeptical Codex review, and wire All/Checks into the security
umbrella and central AxiomsCheck in this PR. No other shared edits or RESULTS /
README / ASSUMPTIONS edits. Run scoped builds with LEAN_NUM_THREADS=8 under
the shared heavy-build lock, audit types and values plus runtime attributes,
then core/reference/vector/source checks. Record exact revisions, commands,
time, disk, scope and any failed §9 claim in REPORT/PR; disclose AI assistance.
Open PR and stop for the parent, without merging or pushing main.
