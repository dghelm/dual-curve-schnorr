# Companion dependency and runtime audit

Baseline `db234c1`; pins unchanged. The complete named security build includes
[Checks](Checks.lean), through the library's existing default module glob.
Its legacy-mode census covers 2,637 roots and 42,788 type/value dependencies,
including both B reductions, exact accepted-game adapters, actual reachability,
extraction, branch combination, zero/positive budgets and certified corollaries.
The axiom union is exactly `{propext, Classical.choice, Quot.sound}`.

The accepted audit in the same build covers 2,321 roots / 42,433 dependencies.
Comparing complete runtime attribute names and targets gives **empty addition
and removal sets**. Both contain 90 attributes: 64 extern and 26 implemented-by.
The accepted [A₂ inventory](../../RUNTIME-AUDIT-72.md) and
[A₁ delta audit](../../RUNTIME-AUDIT-A1.md) therefore continue to apply. No new
native or alternate crypto implementation enters through Companion.

The census copies the existing audit algorithm under its own namespace so no
shared check source needs editing and no ambiguous cross-package AxiomsCheck
module is imported. Runtime attributes are inventoried separately from proof
axioms; this is no compiled-code correctness or bit-time certificate.
