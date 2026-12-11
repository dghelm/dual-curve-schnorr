# VSRC mechanization: definitions first

Baseline: `1514f49`. Phase 1 defines the frozen VSRC of
[attacks-and-variants §2](../../../docs/attacks-and-variants.md#2-frozen-variants),
its VCVio games and an exact core adapter. Only new files under `Source/` are
changed. No unforgeability transfer is claimed in this phase.

1. **One shared oracle.** `Source.HashSpec = Bytes →ₒ Challenge`, with
   `Source.Base = unifSpec + Source.HashSpec` and one empty-cache ROM runtime.
   Adversary, Sign and final Verify all address that same byte-indexed table.
   Role labels are not oracle indices or prefixes. The inner inputs are exactly
   `ser(R) ++ ser(P) ++ msg`; the combiner is exactly the 64 bytes `e1 ++ e2`.
   No tag, suite identifier, context or length prefix is hashed. Messages retain
   the public `(ctx,msg)` interface, but nonempty ctx is rejected. The original
   input-length domain is retained, as in the frozen variant.

2. **Algorithms and games.** Reuse the real scalar orders/codecs, independent
   nonzero key/nonce distribution, abstract cyclic components and fixed-width
   point encodings. Define the new effectful signature and the corresponding
   pure core construction under one total hash. Prove exact signing and
   accepted-byte-verifier correspondence, including context rejection and raw
   challenge comparison. Define EUF, L, K, B and strong forms with the existing
   game conventions. K/B keep the changed-key-or-freshness predicate. B and its
   relative-DL target share the total deterministic companion-log semantics;
   any eventual B solver must forward an explicit DLSpec service.

3. **Phase 2 ownership.** Proof lane: L and K reductions (A_i and B_i), both
   directions. Astra: B-game C_i and SUF. The Phase 1 PR freezes the common
   definitions. Subsequent common-interface changes require coordination through
   the PR status/parent; no shared repository-file edits are made here.

4. **Transfer obligations, not assumptions.** Replace the managed three-table
   execution by one table and track q_h across every role, including Sign,
   programming and final Verify. A conservative structural definition budget is
   `qa_h + 3 qs + 3`; cache hits do not consume fresh-definition slots. Replay
   must focus on every eligible unprogrammed miss, including inner calls inside
   Sign, not just calls labelled combiner. Programming stays nonfocus. Prove the
   mapping from definition positions to actual focus occurrences and discharge
   PathCfReachable. Preserve the full prefix and resample the focused answer and
   suffix, as in the approved contextual replay schedule.

   Adapt nonzero-sampling simulation with the original 1/n_i loss, existing-input
   probability q_h/(n_i-1) and programming-conflict probability q_h/M. Programmed
   challenges are sampled before their cells are installed: their distribution
   must be justified by a coupling/draw-order argument, not assumed uniform
   conditional on the later complete state. Reprove collision/late bounds for
   the shared table, including programmed points and cross-role queries.

5. **Selection and keyless fixing.** The fixed combiner bytes determine only
   the two digest fields, not either key. The surviving key is fixed by the DL
   instance; injectivity of its raw inner input plus collision/late exclusion
   must fix the surviving commitment/message. Do not reuse V0's keyed-combiner
   injectivity or claim that both replay branches have the same companion key.
   In K/B, exclude a changed-key programmed-cell forgery using the companion
   inner collision argument. Combine branches inside one inclusion.

   Retain the final-combiner guess exit and account for the two possible earlier
   final-Verify inner evaluations defining the eventual combiner input: the
   written general allowance is +2/M. In this real-width interface, nonidentity
   inner inputs are at least 66/134 bytes and combiners are 64 bytes, so that
   particular overlap is impossible. A conservative first bound may retain the
   allowance; removing it needs the length-separation lemma. Inner roles can
   still overlap with each other, so their tables are never made independent.

6. **Expected losses.** With M=2^256, target the original error with q_i,q_c
   replaced by a proved q_h budget, plus at most 2/M for the final-inner exits.
   K/B add one companion birthday term q_h(q_h-1)/(2M); strong forms need the
   same companion-collision event, with any duplicate charge justified/removed.
   The precise late-event counting and q_h convention must be stated in the
   proved theorem, rather than inferred by syntactic substitution. Fork penalties
   remain mu_1/M=2/M and mu_2/M=1/M; component 1 must keep the distinct-residue
   filter and Lemma F. B targets DL_i relative to DL-O_j (O-7 remains open).
   Draw and service-call budgets must be rederived for the new source.

7. **Gate.** Reference reviews the definitions/adapter and this plan before
   Phase 2. A skeptical Codex session reviews plan and implementation. Phase 1
   ends with a small PR, exact validation/audit evidence and notification to
   Astra; it does not start a transfer proof. A structural failure of an argued
   transfer is reported as a result, without adding a premise that assumes it.

Scope: the existing real-order abstract group interfaces and canonical signature
bytes over already-decoded points. Toy-suite transfers, concrete curve/decoder
correctness, SHA-to-ROM refinement, running time, concrete security levels and
other protocols sharing SHA-256 are not proved by these definitions.
