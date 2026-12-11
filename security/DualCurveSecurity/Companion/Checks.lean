/- Legacy import mode deliberately loads private bodies transitively. With a `module`
header, indirect imports can expose signature-only axiom-shaped placeholders;
those are unsuitable for a raw dependency/attribute census. -/
import VCVio.Schemes.Schnorr.Signature
import VCVio.CryptoFoundations.ReplayFork
import VCVio.CryptoFoundations.ReplayForkCost
import VCVio.CryptoFoundations.SeededFork
import VCVio.OracleComp.Constructions.Fork.Basic
import DualCurveSecurity
import DualCurveSecurity.Companion.All
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Util.CollectAxioms

/-! Traverse type AND value dependencies, with a visited set (including cycles).
Audit every declaration belonging to the replay modules, the Schnorr headline,
and all project declarations. Runtime attributes are inventoried independently:
they are not proof axioms, nor do their presence establish executable correctness.
Legacy import mode exposes private proof bodies transitively for this audit. -/
namespace CompanionAudit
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

end CompanionAudit


#print axioms DualCurveSecurity.Companion.Second.signing_origin_honest_queried
#print axioms DualCurveSecurity.Companion.Second.verified_K_selected_or_guess
#print axioms DualCurveSecurity.Companion.Second.clean_K_le_selection
#print axioms DualCurveSecurity.Companion.Second.main_pathCfReachable
#print axioms DualCurveSecurity.Companion.Second.fork_extract_secret
#print axioms DualCurveSecurity.Companion.Second.solver_bound
#print axioms DualCurveSecurity.Companion.Second.companion_eq_honest
#print axioms DualCurveSecurity.Companion.Second.companion_le_selection
#print axioms DualCurveSecurity.Companion.Second.theorem_B₂
#print axioms DualCurveSecurity.Companion.Second.theorem_B₂_queries_certified
#print axioms DualCurveSecurity.Companion.Second.theorem_B₂_zero_queries_certified
#print axioms DualCurveSecurity.Companion.Second.theorem_B₂_with_budget_certified
#print axioms DualCurveSecurity.Companion.First.signing_origin_honest_queried
#print axioms DualCurveSecurity.Companion.First.verified_K_selected_or_guess
#print axioms DualCurveSecurity.Companion.First.clean_K_le_selection
#print axioms DualCurveSecurity.Companion.First.main_pathCfReachable
#print axioms DualCurveSecurity.Companion.First.fork_extract_secret
#print axioms DualCurveSecurity.Companion.First.solver_bound
#print axioms DualCurveSecurity.Companion.First.companion_eq_honest
#print axioms DualCurveSecurity.Companion.First.companion_le_selection
#print axioms DualCurveSecurity.Companion.First.theorem_B₁
#print axioms DualCurveSecurity.Companion.First.theorem_B₁_queries_certified
#print axioms DualCurveSecurity.Companion.First.theorem_B₁_zero_queries_certified
#print axioms DualCurveSecurity.Companion.First.theorem_B₁_with_budget_certified


/- Stage 7.3: exact certified types, retaining arbitrary adversarial companion
outputs, both K-win branches, the zero-query case and the actual solver budget. -/
section CertifiedCompanion
open DualCurveSecurity.OrderPrimality
open DualCurveSecurity.Companion.Second DualCurveSecurity.Companion.First

example : type_of% (@theorem_B₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂_queries_certified

example : type_of% (@theorem_B₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂_zero_queries_certified

example : type_of% (@theorem_B₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_B₂_with_budget_certified

example : type_of% (@theorem_B₁_queries factPrimeN₂ factPrimeN₁) :=
  @theorem_B₁_queries_certified

example : type_of% (@theorem_B₁_zero_queries factPrimeN₂ factPrimeN₁) :=
  @theorem_B₁_zero_queries_certified

example : type_of% (@theorem_B₁_with_budget factPrimeN₂ factPrimeN₁) :=
  @theorem_B₁_with_budget_certified

end CertifiedCompanion
