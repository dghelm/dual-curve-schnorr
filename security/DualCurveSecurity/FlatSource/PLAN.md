# Literal post-5 VFLATSRC transfer

Base: main `5166920`. Preserve every existing Flat definition and theorem
statement. New files belong to `FlatSource/`; only umbrella and central audit
imports are shared edits. The plan was approved by a skeptical Codex review and
Reference correspondence review before the transfer implementation.

The literal scheme uses one untagged byte-addressed random oracle, four encoded
nonidentity points (33, 67, 33, 67 bytes), then the raw message suffix. Context
must be empty. Keep the frozen Flat length domain with conservative overhead
276, range-checked canonical scalar encodings, nonzero keys/nonces, raw challenge
comparison, and accepted zero residues.

Translate every raw oracle address by an injective total function: inputs shorter
than 200 bytes are unchanged; otherwise retain the first 200 bytes and frame the
remaining suffix as `messageBlock [] suffix`. The image of the latter branch has
length at least 212. Dropping bytes [200,212) is a left inverse on that image.
No valid-point or message-domain assumption is used for this global injection.
For honest or verifier-valid points, their fixed widths make this exactly the
existing Flat address. The target Flat role's tag is part of its concrete
interpretation, not its ROM address. This gives a transfer in the isolated ROM,
not equality of concrete tagged and untagged SHA-256.

Prove the one-cache pullback and whole adaptive-program routing law, including
private samples. Translate adversaries by forwarding hash queries through the
injection, forwarding supported-context signing queries, answering unsupported
contexts with `none` locally, and forcing unsupported final candidates to reject.
Forward empty-context out-of-domain signing queries too: those actual `none`
replies must remain in the log. Couple full signing logs by filtering only
unsupported contexts. On every accepted forgery the context is empty, so both
message freshness and exact returned-pair freshness are preserved. Keep the K/B
changed-key disjunction unchanged.

Derive EUF and SUF L/K/B in both directions from existing Flat reductions, with
explicit translated solvers and the original budgets `qa,qs`. The exact loss is
`qs(1/n_i + (qa+qs+1)/(n_i-1)) + 1/2^256`, with fork penalty `mu_i/2^256`
(`mu_1=2`, `mu_2=1`). Broken-game solvers forward the companion-DL service and
remain relativized; companionLog is interpreted only at the experiment boundary.
Provide certified forms using existing OrderPrimality certificates.

Get final Reference correspondence and skeptical Codex review. Wire the complete
tree into the umbrella and central AxiomsCheck. Build with LEAN_NUM_THREADS=8,
one heavy build under the shared lock; run core, central security, source,
reference and vector checks. Record exact scope, commands, revision, time and
disk in REPORT/PR for the parent to integrate. Commit/push only this topic branch,
open a PR and stop. If any frozen claim fails, report the failure.

Scope: real widths and one isolated classical ROM. The toy suite, concrete
SHA-256 refinement/security, and domain separation from other protocols sharing
plain SHA-256 remain outside these theorems. The last issue stays [open].
