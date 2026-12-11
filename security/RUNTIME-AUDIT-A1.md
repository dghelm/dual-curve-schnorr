# A₁ dependency and runtime-attribute audit

Baseline `86bffb6`; unchanged pins recorded in [STAGE72-A1.md](STAGE72-A1.md).
The complete `DualCurveSecurity SecurityChecks` build includes both A₂ and A₁.
Its legacy-mode type/value dependency census covers **2,311 roots and 42,041
dependencies** and finds exactly `{propext, Classical.choice, Quot.sound}`.
No new security axiom or proof placeholder occurs.

Explicit axiom checks include A₁'s extraction, actual path reachability,
residue-filtered solver bound, inner-query commutation, accepted-game/key/log
adapter, all three accumulated bad-event bounds, complete T1, positive-query,
zero-query and draw-budget corollaries.

The runtime census contains **90 attributes: 64 extern and 26 implemented-by**.
Comparing the complete names/targets from this build with the accepted
[A₂ inventory](RUNTIME-AUDIT-72.md) gives an empty addition and removal set.
The existing attribute inspection therefore applies unchanged. No additional
native or alternate crypto implementation enters through A₁.

Runtime attributes are inventoried independently from kernel proof axioms.
This is not a compiled-code correctness or machine-cost certificate. Shared
Table/Origin/Spy/State/result types and primitive services are reused; the new
directional proof modules introduce no new runtime override.
