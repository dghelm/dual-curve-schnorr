# VSRC Phase 2: L/K reductions

Baseline `be337a2`. Proof owns new `Source/Reduction/`; Astra owns new
`Source/Strong/` and `Source/Broken/`. Phase 1 definitions remain unchanged.

The source keeps ONE persistent byte-addressed table of answers/origins. Trace,
flags, a focus counter, signing records and the actual signing-reply log are
metadata, not independent oracle caches. The analytical `innerTable` projection
filters out 64-byte keys from that one cache; both inner roles share it.

Real widths permit these choices (Reference: VALID):

- Only fresh adversarial 64-byte queries are eligible focus calls. Sign's inner
  inputs have length at least 66/134, Sign programs a nonfocus 64-byte cell, and
  final Verify's 64-byte miss is private. Thus focus count ≤ qa_h and there is
  no final-inner +2/M exit in this real-width theorem. All cache hits reuse the
  same global table regardless of caller. No toy-suite claim is made.
- One sticky collision flag covers ALL fresh non-64 answers, including arbitrary
  adversary inputs, Sign-internal inputs and final verification. Its birthday
  bound covers both actual inner preimages. K and SUF need no second companion
  collision charge with this selector: this sharpens the written separate-event
  accounting, rather than silently omitting its companion event.
- A single late flag watches the surviving digest field of every earlier
  64-byte evaluation/program. TargetCount bounds the union of prior non64
  values and prior surviving fields by the number of earlier trace events.
  One weighted adaptive telescope therefore bounds Coll OR Late together by
  q_h(q_h-1)/(2M), including cached evaluations and successful programs.
  Every source branch selected by the fork clears both
  flags, so bad events are inside the fork argument, not subtracted from a
  selected-prefix continuation afterward.

The structural total-definition budget is q_h = qa_h + 3 qs + 3, with programmed
cells included. Selector slots are qb+1, where qa_h ≤ qb+1. The kernel-checked bound is

```
delta_i = qs (1/n_i + q_h/(n_i-1) + q_h/M)
          + q_h(q_h-1)/(2M) + 1/M,
a = (epsilon - delta_i)_+,
a (a/(qb+1) - mu_i/M)_+ ≤ Pr[ordinary DL_i solver wins],
mu_1=2, mu_2=1, M=2^256.
```

`First/Second.Theorem.theorem_B₁/B₂` prove this for the actual VSRC K games.
`First/Second.Leaked.theorem_A₁/A₂` give the actual L games by the honest-companion
restriction, with the same error. Query-count, zero-query and `_certified`
corollaries are in `Corollaries`, `Leaked` and `TheoremCertified`.
`Budget.solver_budget` gives the conservative upper bound 2(8N+7) on primitive
integer draws. Source and replay accounting also count deterministic spy events;
the result is an upper bound, not an exact draw count. Running time is argued.
C and SUF transfer belong to Astra's separate files and are not asserted here.

Implementation order:

1. Shared state/oracle and erasure to the Phase 1 single ROM. Define `innerTable`
   as a projection, prove cache persistence, trace consistency, collision/late
   safety and quantitative local charges. Source.Sign logs actual replies,
   including failures, and signing-origin cells retain canonical signature,
   both digests, message, validity/lookups and actual reply-log membership.
2. P-521 signing simulator, handler, transparent setup→adversary→Verify source,
   relaxed selector (verified, clear flags, focused origin), contextual fork,
   and extraction. Classification is factored before freshness: selection,
   final-verifier guess or an actual returned pair under the honest keys.
   This allows K and SUF to share the same global collision charge.
3. Nonzero-sampling simulation error and game comparison. The target input's
   old-cache check uses the whole cache. In one Sign call the two valid inner
   inputs have different lengths with the same message, so the companion call
   cannot define the target input. Reparameterizing the response as k_i+c_i x_i
   makes the surviving nonce independent of the pre-drawn raw challenge. Only
   then commute that challenge past inner evaluations; never assume it is fresh
   uniform conditional on a state that has already exposed it.
4. Derive adaptive signing, collision, late and verifier-guess bounds, exact
   accepted-game T1, PathCfReachable and T2+T3. Keyless X fixes digest fields;
   the DL instance fixes the surviving key, and raw inner-input injectivity fixes
   its commitment. Do not assume companion-key equality across fork branches.
5. Derive L by the honest-companion restriction of K. Mirror secp256k1 with the
   residue-distinct filter and merged Lemma F. Discharge scalar primality in
   `_certified` corollaries with OrderPrimality.

Obtain Reference correspondence and skeptical Codex reviews; run named security
checks, root/reference/vector/source checks under the shared build lock with
LEAN_NUM_THREADS=8. Record bounds, model scope, time/disk and axiom/runtime audit
in the PR. Stop for the parent after opening PR(s); structural transfer failures
are results and will be reported without adding security premises.
