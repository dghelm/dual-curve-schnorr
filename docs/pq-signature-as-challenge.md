# A PQ signature as a Schnorr challenge: a separate study

Owner: Astra. Definitions frozen 2026-12-10. This is a side study of
[Delving #3493 posts 2–4](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2),
separate from [SPEC](../SPEC.md) and milestone 7. It changes neither.

**[argued]** The literal post-2 equations do not give honest correctness.
Their natural repair is close to the forum description of BoP2. That repaired
construction does **not** meet an unrestricted “either signature survives any
failure of the other” goal: a PQ signature accepted for arbitrary messages
gives an immediate forgery with the EC key still secret. Ordinary PQ forgery
or PQ key exposure alone does not imply that capability. BoP2 separates these
failures with additional, explicit properties of the PQ verification relation.

## 1. Evidence and labels

Definitions, modeling choices and algorithms below are stipulations, not
security claims. Every substantive conclusion uses one of these labels:

- **[proved]** means a cited, kernel-checked repository theorem. There are no
  new such theorems in this study.
- **[argued]** means a written argument, including elementary algebra and
  source comparisons; no machine-checked security proof is claimed.
- **[open]** means a question not resolved here.
- **[expert claim]** records an attributed source assessment or theorem claim,
  without importing its proof into this repository.

Runtime checks in §8 illustrate specified finite models. They do not upgrade
any security claim to **[proved]**. There are no bit-security claims.

### 1.1 Source snapshot

**[argued, source comparison]** The following versions were inspected via the
public discussion JSON and the full paper. Optional local copies are ignored
under `sources/`; neither this document nor tests require them. Public links
are indexed in [sources.md](sources.md).

| Source | Inspected version | Relevant content |
|---|---|---|
| [#3493/2](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/2), Tadge Dryja | version 2, updated 2026-12-10T18:40:23.166Z | SHRINCS/P-521 idea, displayed equations, retraction |
| [#3493/3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3), Pieter Wuille | version 1, 2026-12-10T18:39:54.292Z | identifies the idea with BoP2 |
| [#3493/4](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/4), Dryja | version 1, 2026-12-10T18:46:54.326Z | agrees and questions commitment assumption |
| [#2514/1](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514/1), Wuille | version 6, updated 2026-05-22T21:44:03.896Z | Schnorr/PQ specialization of BoP2 |
| [Janneck, *Bird of Prey*](https://opencryptology.org/2025/1844/versions/20260428T172000Z.pdf) | full version identified by URL timestamp 20260428T172000Z; Figure 6, Definitions 2/6/14, Theorem 6, Appendix D.1 | exact construction and theorem dependencies |
| [SHRINCS discussion #2158/1](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/1), Jonas Nick | version 1, 2025-12-11T08:40:59.575Z | hash-based stateful path and stateless recovery |

**[expert claim]** Wuille calls the second idea “a reinvention of Birds-of-Prey
2” in [post 3](https://delvingbitcoin.org/t/shorter-combined-secp256k1-p-521-signatures/3493/3).
Dryja retracts the idea on a preimage concern in post 2 and calls the commitment
assumption strong in post 4. These are source assessments, not universal
implications from PQ forgery to EC forgery. Their precise interpretation is
the subject of §4–§5.

## 2. Frozen syntax and normalizations

Let `G` generate an abstract prime-order additive group of order `n`;
`x != 0`, `P = xG`. The independent PQ scheme has public key `Q`, secret key
`z`, possibly state `st`, and algorithms `Sign_q`, `V_q`. A hybrid key is
`(P,Q)`. A signing nonce `k` is fresh, independent and nonzero; `R = kG`.

Let `Enc` be an injective, length-delimited tuple encoding. Fix

```text
T(R) = Enc(suite, context, P, Q, message, R)
H_t : bytes -> E                   transcript hash, E = {0,1}^ell
H_s : bytes -> {0,1}^b             signature hash, a separate domain
phi(v) = int_be(v) mod n
C(tau) = phi(H_s(Enc(tau)))        EC scalar challenge
```

The **PQ-signed digest** is `e = H_t(T(R))`; the **EC scalar challenge** is
`c = C(tau)`. These are different variables. This distinction matters even
when `ell = b`. Unless expressly changed, hashes are independent classical
random oracles, with bounded queries; this is a model, not a fact about a
concrete hash. All encodings of scalars, signatures and keys are canonical.
Reject invalid keys, noncanonical scalars and reconstructed `R = O`.

### 2.1 Literal post 2: L

For fidelity, write `T0(R) = (R,P,m)` with the source's unspecified encoding
and one hash `h`. The source says to sign the transcript with SHRINCS, then
uses these equations:

```text
Sign:   tau = Sign_q(z, T0(kG)); c = h(tau); s = k + c*x
Output: (s,tau)
Verify: R' = sG - h(tau)P
        accept iff h(tau) = h(T0(R'))
```

Here hash outputs become scalars where group arithmetic requires it. L has
no explicit `V_q` call. This is a transcription, not the scheme we recommend
analyzing as the intended hybrid.

**[argued]** For an honest signature, `R' = kG`, but the signer's operations
do not ensure `h(Sign_q(z,T0(R))) = h(T0(R))`. Thus the displayed verifier
need not accept honest signatures. Adding a `V_q` check while retaining this
equality does not repair the mismatch. Rejecting all honest signatures is a
correctness failure, not evidence of security. The toy fixture in §8 makes
the mismatch explicit.

### 2.2 Repaired direct-transcript interpretation: D

Our deliberate repair replaces the equality test with PQ verification:

```text
Sign:   R = kG; tau = Sign_q(z, T(R)); c = C(tau); s = k + c*x
Output: (s,tau)
Verify: c = C(tau); R' = sG - cP
        accept iff V_q(Q, T(R'), tau)
```

State updates, if any, belong to `Sign_q`; the verifier is a fixed predicate.
D is not claimed to be the literal source. The attacks below apply to D by
replacing “PQ message e” with “PQ message T(R)”.

### 2.3 BoP2 specialization: B

The normalized Schnorr specialization of the
[forum BoP2 description](https://delvingbitcoin.org/t/bird-of-prey-2-non-malleable-schnorr-pq-signatures/2514/1)
is:

```text
Sign:
  R = kG
  e = H_t(T(R))
  tau = Sign_q(z, e)
  c = C(tau)
  s = k + c*x mod n
  output (s,tau)

Verify:
  c = C(tau)
  R' = sG - cP
  e' = H_t(T(R'))
  accept iff V_q(Q, e', tau)
```

**[argued]** Honest correctness of D and B follows by substitution:
`sG - cP = (k+cx)G - cxG = kG`, followed by PQ correctness. This uses
neither unforgeability nor a commitment assumption. It is a written argument,
not a new Lean result about either hybrid.

### 2.4 Exact paper correspondence and deviations

**[argued, source comparison]** Figure 6 of the
[paper](https://opencryptology.org/2025/1844/versions/20260428T172000Z.pdf)
is an identification/signature combiner. Its signer computes
`(com,st_ID) = Com(sk_ID)`,
`m' = H1(pk_ID || pk_Sig || m || com)`,
`sigma2 = Sgn2(sk_Sig,m')`, `chl = H2(sigma2)`, then
`rsp = Rsp(sk_ID,com,chl,st_ID)`. It returns `(rsp,sigma2)`. Verification
recovers `com = ExtCom(pk_ID,chl,rsp)` and verifies `sigma2` on the
recomputed `m'`. For Schnorr the correspondence is
`(com,chl,rsp,ExtCom) = (R,c,s,sG-cP)` and `(sigma2,m') = (tau,e)`.
Commitment extraction here recovers an **ID commitment**, not a PQ secret.

Our normalization inventory, relative to the sources:

| Choice | Classification and consequence |
|---|---|
| Keep L's hash equality | Literal transcription; expose its correctness gap |
| Replace that equality with `V_q` in D | Deliberate repair; substantive change |
| PQ-sign `H_t(T)` in B instead of `T` in D | Explicit prehash variant; adds transcript-hash dependency |
| Separate `e` and `c` | Notation clarification; forum uses `e` for the PQ-signed digest |
| Bind both keys, suite, context; use tuple encoding | Our analysis choice; post 2 lacks these details |
| Transcript order `(suite,context,P,Q,m,R)` | Our choice; paper uses `(pk_ID,pk_Sig,m,com)`, forum writes `(R,P,m)` with `P` the full hybrid key |
| Distinct `H_t`, `H_s` domains, explicit residue map | Our model; paper's `H2` directly ranges over the ID challenge set |
| Full points, key/identity/range rejection | Our abstract interface; no x-only BIP340 parity or byte interoperability claim |
| Fresh EC nonces independent of PQ key, coins and state | Explicit prerequisite; §5.3 explains a repeated-message pitfall |

**[argued]** These variants share a structural idea, not a specified wire
format. The post's illustrative `324 + 132 = 456` versus `324 + 66 = 390`
arithmetic compares P-521 `(s,R)` with a scalar-only EC overhead. Against a
P-521 `(s,e)` baseline with a separately chosen `ell/8`-byte challenge, B
removes that challenge field, not an entire point field. For a 32-byte
challenge that comparison is `|tau| + 98` versus `|tau| + 66` bytes.
The 324-byte SHRINCS example is historical source arithmetic, not a current
size guarantee; no concrete SHRINCS instantiation is defined here.

## 3. Security target and corruption experiments

Fix honestly generated, independent `(P,Q)` throughout this study. No
adversarial registration or cross-key claim is made. The challenger offers
adaptive hybrid `Sign(m)` queries, with fresh independent EC nonces and the
declared PQ state transition. Hash queries are public. Context and suite are
part of each message input.

An **EUF** win is an accepted signature on a message never queried to hybrid
Sign. A **SUF** win is an accepted `(m,signature)` pair not returned by Sign,
even if `m` was queried. Honest PQ verification is not replaced merely because
a key is leaked. We distinguish these capabilities:

| Model | Additional adversary capability |
|---|---|
| `PQ-E` | A successful existential PQ forger: some new `(e,tau)` after PQ signing queries; success may be selective |
| `PQ-U` | Forward universal forgery: for any chosen `e`, obtain some valid `tau`; no constraint on `C(tau)` |
| `PQ-K` | Learn PQ secret key and state, with the same verifier and hashes; can normally implement `PQ-U` within the scheme's signing domain |
| `PQ-W` | Produce a fixed `tau0` that verifies for every `e` (or a specified large set of them) under the honest `Q` |
| `PQ-T` | For chosen `(e,c)`, produce valid `tau` with `C(tau)=c`; includes simultaneous target control of the outer signature hash |
| `PQ-S` | Reset/reuse PQ state; specify separately whether EC state/entropy is affected |
| `EC-K` | Learn `x`; PQ remains unforgeable under the modeled auxiliary access |
| `HASH` | A specified failure of `H_t`, `H_s` or internal PQ hashes, rather than an unspecified “hash broken” event |

The claimed robust EUF goal must name which of `PQ-E/U/K/W/T/S/HASH` is
allowed while EC survives. The unrestricted version includes `PQ-W` and
fails (§4.1). Restricted goals can be meaningful (§5–§6).

**[argued]** These are capabilities, not a simple ordered ladder. In
particular `PQ-U` need not imply `PQ-W` or `PQ-T`. Forward generation of a
signature on a chosen message is not inversion of `H_s` and is not finding a
message accepted by a previously fixed signature. The ambiguous word
“preimageable” in the retraction must be replaced with one of these tasks.

**[open]** All positive security sketches here use classical random-oracle
reasoning. A quantum adversary, quantum queries, state-reset signing games
and a QROM theorem for a concrete instantiation require separate treatment.
The classical algebraic counterexamples remain counterexamples without
invoking quantum computation. PQ survival must always mean survival under
the other component's allowed break, not standalone security in isolation.

## 4. What actually fails

### 4.1 A fixed signature with broad message acceptance

For B define the acceptance set

```text
A_Q(tau) = {e in E : V_q(Q,e,tau)}.
rho_Q(tau) = |A_Q(tau)| / |E|.
```

**[argued: EUF attack in PQ-W]** Given `tau0` with `A_Q(tau0)=E`, fix a fresh
message `m*`. Choose a scalar `s` without using `x`, compute

```text
c = C(tau0)
R = sG - cP
e = H_t(T(R))
output (s,tau0)
```

Avoid the single `s` yielding `R=O`. The verifier reconstructs that same
`R`; its PQ check accepts whatever `e` it gets. No hash inversion, collision,
EC discrete log, signing query or real PQ implementation is needed. This
disproves both EUF and SUF robustness in this model. For D, a signature
accepted for every full transcript gives the same attack.

**[argued]** More generally, after `tau` and its acceptance set are fixed,
each **fresh** `H_t(T(R))` evaluation lands in the set with probability
`rho_Q(tau)` in the independent-oracle model. Thus `t` fresh inputs hit with
probability `1-(1-rho)^t`. Count only distinct available inputs; there are
finitely many `s` for a fixed message, and fresh messages can supply more.
This is a conditional calculation for an acceptance set independent of that
fresh answer, not a universal bound for adaptive, hash-dependent verifiers.
For D there is no uniform digest experiment: one instead needs broad
acceptance of the particular transcripts `T(sG-cP)`.

**[argued]** A verifier that ignores the message entirely is a concrete
abstract countermodel. A real implementation bug that makes the PQ check
vacuous has the same consequence if the rest of the hybrid verifier still
follows B. This does not assert that any SHRINCS verifier has such a bug.

### 4.2 Existential and universal forgery are insufficient premises

**[argued]** A `PQ-E` output `(e0,tau0)` gives `c0=C(tau0)`. To reuse it for
a chosen fresh message, the attacker still needs an `s` for which
`H_t(T(sG-c0P))` lies in `A_Q(tau0)`. If that set is just `{e0}`, the
attacker has a target hash problem, not an immediate EC forgery.

**[argued]** `PQ-U` and `PQ-K` allow a different ordering: choose `R=kG`,
compute `e`, obtain `tau` on `e`. But responding with `s=k+C(tau)x` still
needs `x`. Alternatively choose `s,c`, set `R=sG-cP` and sign its digest;
the returned `tau` need not have `C(tau)=c`. Forward signing does not close
this loop. These observations refute an automatic implication; they are
not, alone, a security reduction for every scheme in these models.

**[argued, countermodel to that implication]** Consider a deliberately
unauthentic PQ relation: `tau=(e,r)` and `V_q(Q,e',tau)` accepts iff
`e'=e`. Anyone universally forges it, yet every fixed signature accepts only
one digest. With intact independent `H_t,H_s`, the two preceding generic
strategies still face a hash constraint. This relation also illustrates why
unforgeability and message binding are separate properties. It is not a
candidate PQ signature. The toy tests check the ordering constraint, not
unforgeability of this countermodel.

### 4.3 Targeted inversion, equivocation, and hash failures

**[argued: EUF attack in PQ-T]** Choose `s,c`, set `R=sG-cP != O`, and
compute `e=H_t(T(R))`. Ask `PQ-T(e,c)` for `tau`. Then `(s,tau)` accepts.
This works even when each `tau` binds a unique `e`: the adversary has also
solved the constraint on `H_s(tau)`. An oracle granting this power is not
compatible with an intact query-bounded independent random oracle for
`H_s` unless its success/work is charged to that oracle experiment.

**[argued]** Mere failure of message binding (one `tau` accepts two
different digests) is weaker than `PQ-W` or `PQ-T`. If the set has only two
elements in a large `E`, the §4.1 method still needs a hit on that small set.
Likewise an arbitrary collision in `H_s` changes no accepted message by
itself. Neither event alone is a generic efficient EUF attack. A proof may
exclude them with conservative terms without demonstrating an attack for
every occurrence.

**[argued: specified HASH attacks]** If `H_s` becomes the constant scalar
`c0` and `PQ-U` is available, choose `s`, set `R=sG-c0P`, sign its digest
with PQ, and output `(s,tau)`. If `H_t` becomes a constant `e0`, any PQ
signature on `e0` works for arbitrary reconstructed `R` and fresh `m`.
One hybrid signing query supplies such a `tau` even with an otherwise
unbroken PQ component. Arbitrary collision-finding capability is weaker
than either constant-function countermodel. A chosen second preimage
mapping a reconstructed transcript for a fresh message to an already signed
digest would also suffice; an unrelated collision would not.

## 5. Which assumptions remain when PQ is broken?

### 5.1 Message binding and random-message validity

For fixed `Q`, define **perfect message binding** by

```text
for every tau: |A_Q(tau)| <= 1.
```

For every accepted `tau`, there then exists a unique associated `e`, possibly
with no efficient recovery algorithm. Statistical or computational binding
instead bounds a specified adversary's probability of finding two accepted
messages for one signature. State the adversary's auxiliary access and key
model in that probability.

**[argued]** Perfect binding means that the same bytes cannot be opened to
two digests even by an unbounded adversary holding the signing key. It need
not hide `e`; “commitment” here concerns binding, not hiding. It does not
prevent signing any chosen `e`, and it does not protect against an adversary
that can invert the independent challenge hash (§4.3).

**[argued, source comparison]** The paper's MBS (Definition 6) is a
**chosen-key** game: the adversary produces `(pk,m1,m2,sigma)` with
`m1 != m2` and both verifications true. It is not merely uniqueness of
honestly generated signatures. Its RMV (Definition 14) asks an adversary to
fix `(pk,sigma,a)` before an independent random `u` is sampled, and bounds
acceptance of `sigma` for `u || a`. Our fixed-key density calculation is
the empty-suffix instance. The full paper properties are stronger than just
assuming our fixed honest key.

**[argued]** Perfect message binding gives random-message acceptance at
most `1/|E|` for a fixed signature in our empty-suffix game. Computational
MBS/RMV can also be meaningful after a signing-key leak, because their
adversaries can choose and know keys already. Their preservation after an
additional cryptanalytic oracle still needs to be stated. A statistical
argument with bounded ideal-hash queries is not perfect, unbounded binding
of a finite concrete hash implementation.

**[expert claim]** The paper's Theorem 6 and §5.2 give a classical-ROM SUF
bound whose main alternative is PQ SUF-CMA **or** ID parallel-impersonation
security plus PQ MBS and RMV. It also includes ID unique-response failure,
a PQ signature spreadness term `q_S(q_H+q_S) gamma_q`, and a challenge-space
term. Definition 2 specifies `gamma_q` as a maximum signature point
probability over key generation/signing. These are theorem dependencies,
not a theorem about unrestricted PQ failure or this document's exact byte
variant. [Full paper](https://opencryptology.org/2025/1844/versions/20260428T172000Z.pdf)

**[argued]** In particular, the forum's information-theoretic-commitment
phrase should not be read as “an arbitrary SUF-CMA scheme has all needed
properties.” Nor must all additional properties be independent new number
theoretic assumptions. They may have statistical ideal-oracle arguments
that remain meaningful after a lattice or state-management failure. The
failure model decides whether they actually survive.

### 5.2 Why those properties enter a proof

**[argued, proof sketch]** To extract an EC response, a classical reduction
wants a fixed `R` **before** answering the query `H_s(tau)` that supplies
`c`. If a valid `tau` can be selected first and opened to a later random
`H_t(T(R))`, the attacker can choose `s` and reconstruct `R` afterwards
(§4.1). RMV bounds this late-acceptance event. If a signature can refer to
two earlier transcript digests, MBS bounds that ambiguity. Outside these
events and transcript-hash collisions, a valid `tau` identifies an earlier
transcript, hence a fixed `R`. A fork with different challenge residues then
gives `x=(s-s')/(c-c')`. Signing simulation additionally needs control of
oracle programming conflicts, the reason to track spreadness/freshness.

**[proved, existing lemma only]** The last algebraic step is the response
extraction pattern formalized by `DCS.extract_secret` in
[Statements/Extraction.lean](../Statements/Extraction.lean), under its
explicit same-commitment and nonzero-residue-difference premises. No theorem
in this repository establishes those premises for B. A difference of raw
hash outputs is not necessarily a difference of scalar residues.

**[open]** A complete reduction for our normalized B, with explicit
key-exposure or state-corruption oracles, query counts and programming
losses, is not supplied. The paper's ID-based theorem is evidence for the
conditional approach, not permission to omit those hypotheses or import a
quantum claim. No novel stronger combiner theorem is claimed here.

### 5.3 State misuse and correlated hash breaks

**[argued, source comparison]** The
[SHRINCS source](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/1)
combines hash-based stateful signatures with a stateless fallback. A state
rollback can invalidate the intended one-time usage discipline. That is a
different failure mechanism from inverting the underlying hash or making a
fixed signature acceptable for every message.

**[argued]** If only PQ state is reset and the EC nonces remain fresh,
the consequences for B depend on the resulting PQ capabilities: selective
forgery, universal forgery, acceptance density, or targetable equivocation.
State misuse alone does not logically grant the last two. Analyze the
unchanged verifier under the signatures actually exposed. The security of
B for a concrete reset SHRINCS implementation is **[open]** here; no such
implementation is modeled or tested.

**[argued: EC key recovery if its nonce repeats]** If a reset also repeats
an EC nonce, or a deterministic rule `k=F(x,m)` repeats it while randomized
or stateful PQ signing produces different `tau`, the same `R` can receive
different `c`. Two honest outputs then give
`x=(s1-s2)/(c1-c2)` when the residues differ. This can happen on repeated
queries to the **same message**, even without a PQ break. Deterministic
Schnorr nonce rules cannot be transplanted without checking this dependency.
The toy test uses explicit repeated fixed nonces and changing PQ salts;
it does not assess any real nonce generator.

**[argued]** SHRINCS is hash-based, so a cryptanalytic cause of PQ failure
may also damage `H_t`, `H_s`, or their modeled independence. Domain tags
separate uses in an ideal-oracle model; they do not prove resistance to a
shared primitive's failure. Conversely a state bug need not damage those
hashes. “SHRINCS broken” neither implies nor rules out the specified HASH
attacks of §4.3. An independent hash family would change that correlation
assumption but would not cure `PQ-W`.

### 5.4 The other direction: EC broken, PQ survives

**[argued: EUF reduction sketch]** Under `EC-K`, simulate hybrid signatures
using the known EC key and a PQ signing oracle on `e=H_t(T(R))`. From a
hybrid EUF forgery, extract the accepted `(e*,tau*)`. If `e*` was never
submitted to that PQ oracle, this is a PQ EUF forgery. Otherwise a fresh
hybrid message has produced a transcript-hash collision with an earlier
signed transcript. Charge that event to `H_t` in its stated model. Thus EC
key exposure by itself is not the attack of §4.1; the PQ signature still
authenticates a message-dependent transcript.

**[argued: SUF qualification]** To lift this sketch to SUF, require PQ SUF
and account for transcript collisions. If the exact earlier `(e,tau)` is
reused without a collision, `T`, `R` and `c` coincide; in a prime-order group
the canonical scalar response is unique. New encodings or responses cannot
be accepted for those same inputs. This is a conditional sketch, not a
proof for quantum EC-breaking algorithms or malicious companion keys.

## 6. Refinements, savings and limitations

### 6.1 Keep a separately transmitted Schnorr challenge

Define a comparison construction N. Let `M=Enc(suite,context,P,Q,m)`:

```text
tau = Sign_q(z,M)
R = kG
v = H_N(Enc(R,M,tau)); c = phi(v)
s = k + c*x
output (s,v,tau)

Verify: R' = sG - phi(v)P
        check V_q(Q,M,tau) and v = H_N(Enc(R',M,tau))
```

**[argued]** If PQ is universally forgeable, including `PQ-W`, this still
requires a Schnorr signature on the encoded `(M,tau)`. If EC is broken, PQ
EUF still protects a fresh `M`. The two reductions respectively generate
the PQ key and use a Schnorr signing oracle, or generate the EC key and use
a PQ signing oracle. They assume the surviving primitive and its hash
remain secure with the allowed companion-break access. This avoids requiring
the broken PQ relation itself to bind `R`. Its signature costs
`|s|+|v|+|tau|`: no saving over concatenation with an already compact
`(s,v)` EC signature. Hashing `tau` into `v` does not eliminate `v`.

**[argued]** N only targets robust EUF in both directions. Under `EC-K`,
one can re-sign `(M,tau)` with a different EC nonce and keep the PQ signature,
yielding another hybrid signature for an already signed message. Thus N
does not offer unrestricted robust SUF. Saving bytes and preventing
same-message malleation are different goals.

### 6.2 Keep BoP2's additional properties

**[argued]** B keeps the scalar-only EC overhead by deriving `c` from bytes
already sent as `tau`. The conditional route is to state that PQ MBS/RMV
and the required simulation terms survive the allowed authenticity break,
then apply or adapt the paper's proof. This can be a useful hedge against
particular failures, including possible state or algebraic failures. It
does not hedge against arbitrary loss of those same verification properties.
The structural requirements are **open** for a concrete SHRINCS variant in
this study, rather than assumed from its name or hash-based design.

### 6.3 Binding, extractability, and explicit wrappers

**[argued]** A PQ scheme with a public `Recover(Q,tau)=e` and a verifier
that enforces it supplies an efficient message association. That helps fix
a transcript before `c`, but is not a substitute for the random-message,
hash-ordering and simulation analysis. Extracting a PQ signing key, or
having a trapdoor extractor whose security disappears with PQ hardness, is
not the required property. Ordinary EUF/SUF does not promise any of these
post-break properties.

Define a generic wrapper `tau=(e,sigma)` with
`V_wrapped(Q,e',tau) := (e'=e) AND V_q(Q,e,sigma)`, and use it as B's PQ
signature.

**[argued]** The wrapper is perfectly message binding even if its inner PQ
check becomes vacuous: a fixed canonical prefix carries one `e`. It also
has fixed-signature random-message density at most `1/|E|`. It restores a
structural property without trusting PQ authenticity, but adds `|e|` bytes
to the original PQ signature. Omitting B's independent EC challenge then
merely moves that field into the wrapper. When `|e|=|v|`, the total is
`|sigma|+|e|+|s|`, the same size as N. A naturally message-recovering PQ
format could already carry that information; that is a scheme-specific
opportunity, not a generic consequence of binding. The wrapper alone is
not a complete new security proof.

### 6.4 Derive the challenge from PQ public data

**[argued: limitation]** Suppose `c=F(P,Q,m,a,tau)` is computable from PQ
public data `a` and a PQ signature on `(P,Q,m,a)`, while the verifier only
reconstructs `R=sG-cP` and never binds that `R` to the PQ-authenticated
statement or a separately checked transcript hash. Under `PQ-K` choose
`a,tau`, compute `c`, then choose any canonical `s` with `R != O`.
Everything verifies. Public keys, leaf indices, authentication paths or
public salts do not alone turn this into proof of the EC secret.

**[argued]** If public data instead authenticates `R`, or a digest of its
full transcript, the proposal returns to D/B's binding question. If that
data explicitly transports `R` or `e`, its bytes must be counted. Hashing
`m,Q` into `c` does not help when nothing checks how the reconstructed `R`
relates to that hash. Omitting `tau` from `c` also leaves PQ re-signing
malleability unless another relation binds those bytes.

### 6.5 Restricted conclusion, not a general impossibility theorem

**[argued]** For the representation `(s,tau)` with Schnorr reconstruction,
no transmitted `R` or independent challenge, and no additional per-signature
data, the verifier must get `c` from `tau` and existing public inputs before
reconstructing `R`. That is the source of the saving in B. PQ verification
must then constrain the reconstructed transcript, or §6.4 applies. With
perfect binding, the accepted `e` is a *partial mathematical function* of
`(Q,tau)`; it need not be efficiently computable. The efficiently derived
quantity in BoP2 is **`c`**, not generally `e`.

**[argued]** In this restricted family, permitting the PQ verifier's
message dependence to disappear yields §4.1's counterexample regardless of
how strong the EC group remains. A generic wrapper restores binding by
carrying a digest, spending the generic saving. These are limitations of
this representation and corruption model, not a proof that every hybrid
signature combiner needs a challenge field.

**[open]** A concrete PQ scheme could contain enough recoverable transcript
information in its existing signature, or admit a special algebraic joint
encoding that saves bytes under weaker dependencies. This study supplies
neither such a construction nor a lower bound ruling it out. The defensible
result is a conditional BoP2 route and an explicit limitation on its
unrestricted failure interpretation.

## 7. Why the repository's EC/EC analysis does not transfer

**[argued, construction comparison]** SPEC uses
`h_i=H_i(T_i(R_i))`, `e=H_c(P1,P2,h1,h2)`,
`s_i=k_i+phi_i(e)x_i`, and sends `(s1,s2,e)`. Breaking companion curve `j`
allows choosing its commitment and solving its response relation. It does
not erase the surviving side's check that the transmitted `e` equals the
combiner hash of both reconstructed transcripts. There is no PQ verifier
whose acceptance of `e` can become vacuous.

**[argued]** In the milestone-7 written proof, a combiner query fixes the
surviving commitment through an earlier inner-hash query, excluding the
named collision/late-preimage events. In B, the analogous query is on
`tau`; finding an earlier `H_t` transcript associated with that signature
requires PQ MBS/RMV or a replacement property. A wildcard signature is
precisely a case where that association cannot be made. Independence of
the two EC groups does not supply it. See
[security-proof.md §4.3](security-proof.md#43-bad-events-and-the-fixing-lemma)
and [security-model.md §6–§7](security-model.md#6-corruption-models).

**[proved, existing lemmas only]** The repository proves abstract response
extraction and honest correctness under their named hypotheses; it does
not prove that a PQ signature has message binding. **[open]** EC/EC
unforgeability and the relativized surviving-group assumption remain open
here, and both EC components' quantum vulnerability gives no PQ guarantee.
Neither the negative PQ countermodel nor the conditional BoP2 proof settles
those repository questions. A common challenge-hash failure could also
invalidate the EC/EC analysis: that model expressly keeps its hash oracles
intact.

## 8. Reproducible abstract experiments and remaining work

The optional tests are in
[reference/pq_challenge/test_models.py](../reference/pq_challenge/test_models.py).
Run from the repository root:

```sh
python3 -I -m unittest discover -s reference/pq_challenge -p 'test_*.py' -v
```

They use the additive group modulo 101, four-bit hash outputs, public fixed
fixtures and abstract PQ verification predicates. Discrete logs are trivial;
there is no real PQ implementation, cryptanalysis or security estimate.

**[argued, runtime illustrations]** The expected checks are:

| Check | What its finite fixture establishes |
|---|---|
| Honest B accepts, literal L rejects | A specific correctness mismatch, §2.1 |
| Fixed wildcard forgery accepts; binding predicate rejects it | Dependency on the actual verifier relation, §4.1 |
| Forward universal forgery does not preserve a preselected `c` | Explicit ordering mismatch, §4.2 |
| Searching salts to satisfy both `e` and `c` succeeds | Tiny-domain `PQ-T` illustration; no implication for full hashes |
| Enumerate acceptance sets | Binding relation density `1/16` versus wildcard density `1` |
| Repeat EC nonce, change PQ salt, extract EC key | Algebraic nonce-reuse failure, §5.3 |

**[open]** Needed for a positive concrete result: choose a precise PQ
format/version and failure mechanism; prove the surviving MBS/RMV or
replacement properties with auxiliary access; validate independent EC nonce
generation; account for scalar fibers, oracle programming and key models;
then establish the appropriate classical or quantum reduction. This study's
new evidence is written analysis plus finite runtime checks, separate from
the repository's kernel-checked theorems and milestone 7.
