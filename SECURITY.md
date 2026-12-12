# Reporting construction and proof problems

This repository is research code, not deployed software. Unforgeability is kernel-checked only in the classical random-oracle model over abstract prime-order groups; the broken-curve cases are relative to the open assumption O-7. Real-curve security, SHA-256 and production use are out of scope, and nothing here is fit for production use. See [RESULTS.md](RESULTS.md).

Report a problem with the construction, an implementation or a proof claim
publicly as a [GitHub issue](https://github.com/dghelm/dual-curve-schnorr/issues/new/choose).
For construction or claim concerns, use that issue template and identify the
variant, game or theorem, exact revision, premises and a reproducible example.
Use only fixed test inputs, never real keys, wallet material or credentials.
Distinguish a runtime observation from a counterexample to a stated theorem
or from a gap in a written argument.
