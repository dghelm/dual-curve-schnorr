/- Legacy import mode deliberately loads private bodies transitively. With a `module`
header, indirect imports can expose signature-only axiom-shaped placeholders;
those are unsuitable for a raw dependency/attribute census. -/
import VCVio.Schemes.Schnorr.Signature
import VCVio.CryptoFoundations.ReplayFork
import VCVio.CryptoFoundations.ReplayForkCost
import VCVio.CryptoFoundations.SeededFork
import VCVio.OracleComp.Constructions.Fork.Basic
import DualCurveSecurity
import DualCurveSecurity.Strong.All
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Util.CollectAxioms

/-! Traverse type AND value dependencies, with a visited set (including cycles).
Audit every declaration belonging to the replay modules, the Schnorr headline,
and all project declarations. Runtime attributes are inventoried independently:
they are not proof axioms, nor do their presence establish executable correctness.
Legacy import mode exposes private proof bodies transitively for this audit. -/
namespace StrongAudit
open Lean Elab Command

def replayModules : Array Name := #[
  `VCVio.CryptoFoundations.ReplayFork,
  `VCVio.CryptoFoundations.ReplayForkCost,
  `VCVio.CryptoFoundations.SeededFork,
  `VCVio.CryptoFoundations.FiatShamir.Sigma.Fork,
  `VCVio.OracleComp.Constructions.Fork.Basic]

def inReplayModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => replayModules.contains env.header.moduleNames[i.toNat]!

def closure (env : Environment) (roots : List Name) : CommandElabM (Array Name) := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut names := #[]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing audit dependency {n}"
    names := names.push n
    pending := ci.getUsedConstantsAsSet.toList ++ pending
    if let .inductInfo info := ci then
      pending := info.ctors ++ pending
  return names.qsort (fun a b => a.toString < b.toString)

run_cmd do
  let env := (← getEnv).setExporting false
  let roots := env.checked.get.constants.toList.filterMap fun (n, _) =>
    if n == ``Schnorr.signature_euf_cma || inReplayModule env n ||
        (`DualCurveSecurity).isPrefixOf n then some n else none
  let names ← closure env roots
  let mut axs : Array Name := #[]
  let mut overrides : Array String := #[]
  for n in names do
    let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
    if ci matches .axiomInfo _ then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError "Disallowed reachable axiom {n}"
      axs := axs.push n
    if let some impl := Lean.Compiler.getImplementedBy? env n then
      let some target := env.checked.get.find? impl | throwError "Missing runtime target {impl}"
      overrides := overrides.push s!"implemented_by {n} => {impl} (unsafe={target.isUnsafe})"
    if Lean.isExtern env n then
      overrides := overrides.push s!"extern {n}"
  logInfo m!"Audit: {roots.length} roots; {names.size} type/value dependencies; axioms {axs}."
  for row in overrides do logInfo m!"Runtime attribute: {row}"
  logInfo m!"Runtime attributes: {overrides.size}. Inspect against REPORT.md."

end StrongAudit

#print axioms DualCurveSecurity.Strong.First.main_pathCfReachable
#print axioms DualCurveSecurity.Strong.First.fork_extract_secret
#print axioms DualCurveSecurity.Strong.First.solver_bound
#print axioms DualCurveSecurity.Strong.First.companion_le_selection
#print axioms DualCurveSecurity.Strong.First.theorem_suf_K₁
#print axioms DualCurveSecurity.Strong.First.theorem_suf_L₁

example : type_of% (@DualCurveSecurity.Strong.First.theorem_suf_K₁_queries DualCurveSecurity.OrderPrimality.factPrimeN₂ DualCurveSecurity.OrderPrimality.factPrimeN₁) :=
  @DualCurveSecurity.Strong.First.theorem_suf_K₁_queries_certified


example : type_of% (@DualCurveSecurity.Strong.First.theorem_suf_K₁_zero_queries DualCurveSecurity.OrderPrimality.factPrimeN₂ DualCurveSecurity.OrderPrimality.factPrimeN₁) :=
  @DualCurveSecurity.Strong.First.theorem_suf_K₁_zero_queries_certified


example : type_of% (@DualCurveSecurity.Strong.First.theorem_suf_K₁_with_budget DualCurveSecurity.OrderPrimality.factPrimeN₂ DualCurveSecurity.OrderPrimality.factPrimeN₁) :=
  @DualCurveSecurity.Strong.First.theorem_suf_K₁_with_budget_certified


example : type_of% (@DualCurveSecurity.Strong.First.theorem_suf_L₁_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.First.theorem_suf_L₁_queries_certified


example : type_of% (@DualCurveSecurity.Strong.First.theorem_suf_L₁_zero_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.First.theorem_suf_L₁_zero_queries_certified


example : type_of% (@DualCurveSecurity.Strong.First.theorem_suf_L₁_with_budget DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.First.theorem_suf_L₁_with_budget_certified

#print axioms DualCurveSecurity.Strong.Second.main_pathCfReachable
#print axioms DualCurveSecurity.Strong.Second.fork_extract_secret
#print axioms DualCurveSecurity.Strong.Second.solver_bound
#print axioms DualCurveSecurity.Strong.Second.companion_le_selection
#print axioms DualCurveSecurity.Strong.Second.theorem_suf_K₂
#print axioms DualCurveSecurity.Strong.Second.theorem_suf_L₂

example : type_of% (@DualCurveSecurity.Strong.Second.theorem_suf_K₂_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.Second.theorem_suf_K₂_queries_certified


example : type_of% (@DualCurveSecurity.Strong.Second.theorem_suf_K₂_zero_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.Second.theorem_suf_K₂_zero_queries_certified


example : type_of% (@DualCurveSecurity.Strong.Second.theorem_suf_K₂_with_budget DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.Second.theorem_suf_K₂_with_budget_certified


example : type_of% (@DualCurveSecurity.Strong.Second.theorem_suf_L₂_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.Second.theorem_suf_L₂_queries_certified


example : type_of% (@DualCurveSecurity.Strong.Second.theorem_suf_L₂_zero_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.Second.theorem_suf_L₂_zero_queries_certified


example : type_of% (@DualCurveSecurity.Strong.Second.theorem_suf_L₂_with_budget DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.Second.theorem_suf_L₂_with_budget_certified

#print axioms DualCurveSecurity.Strong.BrokenFirst.resolve_main

#print axioms DualCurveSecurity.Strong.BrokenFirst.resolve_solver

#print axioms DualCurveSecurity.Strong.BrokenFirst.relative_experiment

#print axioms DualCurveSecurity.Strong.BrokenFirst.broken_le_selection

#print axioms DualCurveSecurity.Strong.BrokenFirst.solver_bound

#print axioms DualCurveSecurity.Strong.BrokenFirst.theorem_suf_B₁

example : type_of% (@DualCurveSecurity.Strong.BrokenFirst.theorem_suf_B₁_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.BrokenFirst.theorem_suf_B₁_queries_certified

example : type_of% (@DualCurveSecurity.Strong.BrokenFirst.theorem_suf_B₁_zero_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.BrokenFirst.theorem_suf_B₁_zero_queries_certified

example : type_of% (@DualCurveSecurity.Strong.BrokenFirst.theorem_suf_B₁_with_budget DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.BrokenFirst.theorem_suf_B₁_with_budget_certified

#print axioms DualCurveSecurity.Strong.BrokenSecond.resolve_main

#print axioms DualCurveSecurity.Strong.BrokenSecond.resolve_solver

#print axioms DualCurveSecurity.Strong.BrokenSecond.relative_experiment

#print axioms DualCurveSecurity.Strong.BrokenSecond.broken_le_selection

#print axioms DualCurveSecurity.Strong.BrokenSecond.solver_bound

#print axioms DualCurveSecurity.Strong.BrokenSecond.theorem_suf_B₂

example : type_of% (@DualCurveSecurity.Strong.BrokenSecond.theorem_suf_B₂_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.BrokenSecond.theorem_suf_B₂_queries_certified

example : type_of% (@DualCurveSecurity.Strong.BrokenSecond.theorem_suf_B₂_zero_queries DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.BrokenSecond.theorem_suf_B₂_zero_queries_certified

example : type_of% (@DualCurveSecurity.Strong.BrokenSecond.theorem_suf_B₂_with_budget DualCurveSecurity.OrderPrimality.factPrimeN₁ DualCurveSecurity.OrderPrimality.factPrimeN₂) :=
  @DualCurveSecurity.Strong.BrokenSecond.theorem_suf_B₂_with_budget_certified
