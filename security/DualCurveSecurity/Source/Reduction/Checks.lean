/- Legacy import mode deliberately loads private bodies transitively. With a `module`
header, indirect imports can expose signature-only axiom-shaped placeholders;
those are unsuitable for a raw dependency/attribute census. -/
import VCVio.Schemes.Schnorr.Signature
import VCVio.CryptoFoundations.ReplayFork
import VCVio.CryptoFoundations.ReplayForkCost
import VCVio.CryptoFoundations.SeededFork
import VCVio.OracleComp.Constructions.Fork.Basic
import DualCurveSecurity
import DualCurveSecurity.Source.Reduction.All
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Util.CollectAxioms

/-! Traverse type AND value dependencies, with a visited set (including cycles).
Audit every declaration belonging to the replay modules, the Schnorr headline,
and all project declarations. Runtime attributes are inventoried independently:
they are not proof axioms, nor do their presence establish executable correctness.
Legacy import mode exposes private proof bodies transitively for this audit. -/
namespace SourceReductionAudit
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
  logInfo m!"Runtime attributes: {overrides.size}. Inspect against the Phase 1 PR validation record."

end SourceReductionAudit
#print axioms DualCurveSecurity.Source.Reduction.Second.main_consistent

#print axioms DualCurveSecurity.Source.Reduction.Second.main_no_collision

#print axioms DualCurveSecurity.Source.Reduction.Second.main_no_late

#print axioms DualCurveSecurity.Source.Reduction.Second.main_focus_good

#print axioms DualCurveSecurity.Source.Reduction.Second.main_pathCfReachable

#print axioms DualCurveSecurity.Source.Reduction.Second.fork_extract_secret

#print axioms DualCurveSecurity.Source.Reduction.Second.solver_bound

#print axioms DualCurveSecurity.Source.Reduction.Second.solver_bound_certified

#print axioms DualCurveSecurity.Source.Reduction.Second.sign_nonzero_tv

#print axioms DualCurveSecurity.Source.Reduction.Second.adaptive_nonzero_tv

#print axioms DualCurveSecurity.Source.Reduction.First.main_consistent

#print axioms DualCurveSecurity.Source.Reduction.First.main_no_collision

#print axioms DualCurveSecurity.Source.Reduction.First.main_no_late

#print axioms DualCurveSecurity.Source.Reduction.First.main_focus_good

#print axioms DualCurveSecurity.Source.Reduction.First.main_pathCfReachable

#print axioms DualCurveSecurity.Source.Reduction.First.fork_extract_secret

#print axioms DualCurveSecurity.Source.Reduction.First.solver_bound

#print axioms DualCurveSecurity.Source.Reduction.First.solver_bound_certified

#print axioms DualCurveSecurity.Source.Reduction.First.sign_nonzero_tv

#print axioms DualCurveSecurity.Source.Reduction.First.adaptive_nonzero_tv

#print axioms DualCurveSecurity.Source.Reduction.hash_projection
#print axioms DualCurveSecurity.Source.Reduction.simulate_projection

#print axioms DualCurveSecurity.Source.Reduction.First.theorem_A₁_certified

#print axioms DualCurveSecurity.Source.Reduction.First.theorem_B₁_certified

#print axioms DualCurveSecurity.Source.Reduction.First.theorem_A₁_with_budget_certified

#print axioms DualCurveSecurity.Source.Reduction.First.theorem_B₁_with_budget_certified

#print axioms DualCurveSecurity.Source.Reduction.First.companion_le_selection

#print axioms DualCurveSecurity.Source.Reduction.First.main_failure_bound

#print axioms DualCurveSecurity.Source.Reduction.First.main_oracle_bad_bound

#print axioms DualCurveSecurity.Source.Reduction.First.fixed_game_honest

#print axioms DualCurveSecurity.Source.Reduction.Second.theorem_A₂_certified

#print axioms DualCurveSecurity.Source.Reduction.Second.theorem_B₂_certified

#print axioms DualCurveSecurity.Source.Reduction.Second.theorem_A₂_with_budget_certified

#print axioms DualCurveSecurity.Source.Reduction.Second.theorem_B₂_with_budget_certified

#print axioms DualCurveSecurity.Source.Reduction.Second.companion_le_selection

#print axioms DualCurveSecurity.Source.Reduction.Second.main_failure_bound

#print axioms DualCurveSecurity.Source.Reduction.Second.main_oracle_bad_bound

#print axioms DualCurveSecurity.Source.Reduction.Second.fixed_game_honest
