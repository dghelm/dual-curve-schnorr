# Stage 7.1 runtime-attribute inventory

The full-body audit covers 719 roots and 39,727 reachable type/value declarations.
It rejects every axiom outside `{propext, Classical.choice, Quot.sound}`.
There are 87 runtime attributes: 64 extern and 23 implemented-by replacements.
No native evaluation tactic is used as a proof. This is an inspected logical
closure inventory, not a proof of compiler/native runtime correctness.

The [Stage 7.0 inspection](RUNTIME-AUDIT.md) covers 80 unchanged entries. The
seven additions were printed from the full imported environment and inspected:

| Addition | Inspection |
|---|---|
| `ByteArray.data` extern | Projection to the underlying array; logical data representation. |
| `UInt8.toBitVec`, `UInt8.toNat` extern | Projection to the bounded bit-vector and its natural value; no cryptographic native backend. |
| `DCS.Reject.ctorIdx` replacement | Logical cases on rejection constructors; generated unsafe implementation calls `getObjTagNat`. |
| `Accounting.Role.ctorIdx` replacement | Logical cases on the three hash roles; generated unsafe implementation calls `getObjTagNat`. |
| `Survivor.ctorIdx` replacement | Logical cases on the two survivor choices; generated unsafe implementation calls `getObjTagNat`. |
| `Except.ctorIdx` replacement | Logical cases on error/success; generated unsafe implementation calls `getObjTagNat`. |

The constructor replacements have the same Lean-generated shape inspected at
7.0. Replacement bodies are not assumed to discharge propositions. Sampling
and the abstract companion-DL oracle are mathematical definitions; compiled
execution and production randomness remain outside the claims. No new
handwritten `extern`, `implemented_by`, `unsafe`, or native-proof shortcut is
introduced in the security Lean sources.

Reproduce the census from `security/` with the default `SecurityChecks` target
or `LEAN_NUM_THREADS=8 lake env lean AxiomsCheck.lean`. Full observed inventory:

```text
extern Array.emptyWithCapacity
implemented_by Array.foldlM => Array.foldlMUnsafe (unsafe=true)
extern Array.getInternal
extern Array.mk
extern Array.push
extern Array.size
extern Array.toList
implemented_by Bool.ctorIdx => Bool.ctorIdx._impl (unsafe=true)
extern ByteArray.data
extern ByteArray.emptyWithCapacity
extern ByteArray.mk
extern ByteArray.push
extern ByteArray.size
extern Char.ofNatAux
implemented_by DCS.Reject.ctorIdx => DCS.Reject.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Accounting.Role.ctorIdx => DualCurveSecurity.Accounting.Role.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Fixing.Event.ctorIdx => DualCurveSecurity.Fixing.Event.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Survivor.ctorIdx => DualCurveSecurity.Survivor.ctorIdx._impl (unsafe=true)
implemented_by Except.ctorIdx => Except.ctorIdx._impl (unsafe=true)
implemented_by FiatShamir.Stateful.CmaQuery.ctorIdx => FiatShamir.Stateful.CmaQuery.ctorIdx._impl (unsafe=true)
implemented_by Int.Internal.Linear.Poly.ctorIdx => Int.Internal.Linear.Poly.ctorIdx._impl (unsafe=true)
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
implemented_by Nat.repr => Nat.reprFast (unsafe=false)
extern Nat.shiftLeft
extern Nat.shiftRight
extern Nat.sub
implemented_by Option.ctorIdx => Option.ctorIdx._impl (unsafe=true)
implemented_by Ordering.ctorIdx => Ordering.ctorIdx._impl (unsafe=true)
extern String.Internal.append
extern String.ofByteArray
extern String.ofList
extern String.toByteArray
extern String.utf8ByteSize
implemented_by Sum.ctorIdx => Sum.ctorIdx._impl (unsafe=true)
extern UInt32.ofBitVec
extern UInt32.toBitVec
extern UInt32.toNat
extern UInt8.ofBitVec
extern UInt8.ofNat
extern UInt8.toBitVec
extern UInt8.toNat
extern getObjTagNat
extern panicCore
```
