# Stage 7.2 runtime-attribute audit

The complete A₂ library and statement checks pass this audit. Parent acceptance
and skeptical implementation review are recorded separately in STAGE72.md.
The default audit imports the complete current security library and traverses
public project declarations plus their type/value dependencies, the pinned
replay modules and `Schnorr.signature_euf_cma`, using legacy import mode to
expose private bodies. VCVio remains pinned at
`f1e63c780de398fb62206dd5890f27e1ad64e0e6`; repository baseline is `afd9e79`.

The successful build covers **1,672 roots and 41,214 dependencies**.
The exact axiom union is `{propext, Classical.choice, Quot.sound}`.
The runtime inventory contains **90 attributes: 64 extern and 26 implemented-by**.
These attributes are inventoried separately from kernel proof axioms.

The additions relative to the accepted Stage 7.1 inventory are generated
constructor-index dispatch for the three new local data types. Each source
function has its ordinary generated constructor-tag definition; its compiler
replacement is generated from that same inductive type. They introduce no
cryptographic native backend. This inspection is not a compiled-code correctness
certificate. No prior runtime attribute was removed.

## Additions since Stage 7.1

```text
implemented_by DualCurveSecurity.Managed.Origin.ctorIdx => DualCurveSecurity.Managed.Origin.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Spy.ctorIdx => DualCurveSecurity.Managed.Spy.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Table.ctorIdx => DualCurveSecurity.Managed.Table.ctorIdx._impl (unsafe=true)
```

## Complete inventory

```text
extern Array.emptyWithCapacity
extern Array.getInternal
extern Array.mk
extern Array.push
extern Array.size
extern Array.toList
extern ByteArray.data
extern ByteArray.emptyWithCapacity
extern ByteArray.mk
extern ByteArray.push
extern ByteArray.size
extern Char.ofNatAux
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
extern Nat.shiftLeft
extern Nat.shiftRight
extern Nat.sub
extern String.Internal.append
extern String.ofByteArray
extern String.ofList
extern String.toByteArray
extern String.utf8ByteSize
extern UInt32.ofBitVec
extern UInt32.toBitVec
extern UInt32.toNat
extern UInt8.ofBitVec
extern UInt8.ofNat
extern UInt8.toBitVec
extern UInt8.toNat
extern getObjTagNat
extern panicCore
implemented_by Array.foldlM => Array.foldlMUnsafe (unsafe=true)
implemented_by Bool.ctorIdx => Bool.ctorIdx._impl (unsafe=true)
implemented_by DCS.Reject.ctorIdx => DCS.Reject.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Accounting.Role.ctorIdx => DualCurveSecurity.Accounting.Role.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Fixing.Event.ctorIdx => DualCurveSecurity.Fixing.Event.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Origin.ctorIdx => DualCurveSecurity.Managed.Origin.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Spy.ctorIdx => DualCurveSecurity.Managed.Spy.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Managed.Table.ctorIdx => DualCurveSecurity.Managed.Table.ctorIdx._impl (unsafe=true)
implemented_by DualCurveSecurity.Survivor.ctorIdx => DualCurveSecurity.Survivor.ctorIdx._impl (unsafe=true)
implemented_by Except.ctorIdx => Except.ctorIdx._impl (unsafe=true)
implemented_by FiatShamir.Stateful.CmaQuery.ctorIdx => FiatShamir.Stateful.CmaQuery.ctorIdx._impl (unsafe=true)
implemented_by Int.Internal.Linear.Poly.ctorIdx => Int.Internal.Linear.Poly.ctorIdx._impl (unsafe=true)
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
implemented_by Nat.repr => Nat.reprFast (unsafe=false)
implemented_by Option.ctorIdx => Option.ctorIdx._impl (unsafe=true)
implemented_by Ordering.ctorIdx => Ordering.ctorIdx._impl (unsafe=true)
implemented_by Sum.ctorIdx => Sum.ctorIdx._impl (unsafe=true)
```
