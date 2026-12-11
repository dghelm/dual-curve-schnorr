# Stage 7.5 plan: strong unforgeability

Baseline `9b5cae4`, branch `proof/suf`. All implementation and reports stay under
`Strong/`; existing sources and shared files remain unchanged. C is being
integrated separately and will be consumed after its interface is available.

1. **Games.** Define SUF forms of L_j, K_j and B_j in both survival directions,
   using their existing adversary interfaces and honest signing distributions.
   Record every signing reply. Replace fresh-message freshness by freshness of
   the exact `(Message, Envelope)` pair among all signing-query/reply pairs.
   Message already includes context. K/B retain the disjunction
   `other ≠ honestCompanion ∨ freshPair`; changing key counts even if the bytes
   were returned under the honest pair. A failed `none` reply cannot verify.
   B retains the explicit deterministic companion-DL interface and relativized
   surviving-DL target; it must not hide an ideal log in an ordinary solver.

2. **Canonicality and the possible obstruction.** SPEC signatures are randomized,
   so uniqueness per message is not assumed. Prove instead that equal raw e and
   both reconstructed nonce points under one key pair force equal scalar
   responses, including when either residue is zero. Prove accepted byte strings
   re-encode exactly from their decoded signature: 130-byte width, canonical
   scalar ranges and fixed raw challenge bytes exclude encoding aliases. If
   these facts fail, report an actual malleability rather than assume uniqueness.

3. **Programmed-cell exclusion.** Use a proof-side log of actual signing replies and witnesses binding each
   signing-origin cell to one reply. The actual source selects every verified
   adversary-origin combiner cell outside its existing flags, omitting the
   weaker K/message freshness gate. Extra selected outcomes are harmless: T1
   needs a lower bound on selection, and extraction does not use freshness.
   Logging and the companion-collision event need not run inside the solver.
   Retain the existing surviving-inner collision/late-preimage analysis.
   Additionally bound collisions in the companion inner oracle. Equal final
   and programmed combiner inputs identify both keys/digests. Outside both
   inner collisions, the actual signing/verification inputs give equal nonce
   points; canonicality then forces the same bytes, contradicting freshPair.
   The changed-key branch still uses existing key binding with no collision
   premise. Combine the branches inside one event inclusion, retaining the
   verifier-origin guess exit and charging losses once.

4. **Expected bound.** With M=2^256 and q_j=qa_j+qs+1, expect
   deltaStrong_i = error_i + q_j(q_j-1)/(2M), matching and sharpening the
   written sketch's conservative q_j^2/(2M). This requires an additional
   structural companion-inner query bound. Expect no new late-preimage term,
   zero-residue penalty or encoding loss. The contextual fork remains
   acc(acc/(qb+1) - mu_i/M), with mu_2=1 and mu_1=2. B_1 retains the merged
   distinct-residue filter. These are targets to prove, not current results.

5. **Reuse and delivery.** Prove SUF-K first, derive SUF-L by returning the honest
   companion, and adapt explicit C-style forwarding for SUF-B after C integration.
   Reuse the A/B signing, oracle, fixing, sampling and residue-fork lemmas.
   Log/extra collision checks are deterministic; account for their work and
   preserve draw/oracle budgets where proved. Provide positive/zero-query and
   certified corollaries. Reference reviews the definitions, anticipated loss
   and final correspondence; skeptical Codex reviews plan and implementation.
   Run named security checks, core/reference/vector/source checks with the
   shared heavy-build lock and LEAN_NUM_THREADS=8; record time/disk and full
   proof/runtime audits in Strong. Open reviewed PR(s), then stop for parent.
