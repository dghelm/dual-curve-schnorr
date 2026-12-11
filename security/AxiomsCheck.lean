/- Legacy import mode deliberately loads private bodies transitively. With a `module`
header, indirect imports can expose signature-only axiom-shaped placeholders;
those are unsuitable for a raw dependency/attribute census. -/
import VCVio.Schemes.Schnorr.Signature
import VCVio.CryptoFoundations.ReplayFork
import VCVio.CryptoFoundations.ReplayForkCost
import VCVio.CryptoFoundations.SeededFork
import VCVio.OracleComp.Constructions.Fork.Basic
import DualCurveSecurity
import DualCurveSecurity.Source.Reduction.Checks
import DualCurveSecurity.Source.Strong.Checks
import DualCurveSecurity.Flat.Checks
import DualCurveSecurity.Flat.Reduction.Checks
import DualCurveSecurity.Flat.Strong.Checks
import DualCurveSecurity.Flat.Broken.Checks
import DualCurveSecurity.FlatSource.Checks
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Util.CollectAxioms

/-! Traverse type AND value dependencies, with a visited set (including cycles).
Audit every declaration belonging to the replay modules, the Schnorr headline,
and all project declarations. Runtime attributes are inventoried independently:
they are not proof axioms, nor do their presence establish executable correctness.
Legacy import mode exposes private proof bodies transitively for this audit. -/
namespace SecurityAudit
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

end SecurityAudit

#print axioms Schnorr.signature_euf_cma
#print axioms OracleComp.le_prEvent_isSome_contextFork
#print axioms OracleComp.contextFork_success
#print axioms OracleComp.contextFork_propertyTransfer
#print axioms OracleComp.isQueryBoundP_contextFork
#print axioms OracleComp.le_prEvent_isSome_seededFork
#print axioms FiatShamir.Fork.replayForkingBound
#print axioms DualCurveSecurity.Fixing.shared_prefix_fixes_commitment
#print axioms DualCurveSecurity.Suite.coreLiftSignature_eq
#print axioms DualCurveSecurity.Suite.all_games_probability
#print axioms DualCurveSecurity.Suite.perfectlyComplete
#print axioms DualCurveSecurity.Encoding.innerInput_injective
#print axioms DualCurveSecurity.Encoding.combineInput_injective
#print axioms DualCurveSecurity.Sampling.nonzero_transcript
#print axioms DualCurveSecurity.Sampling.commitment_predictability
#print axioms DualCurveSecurity.Sampling.oneShotSimulator_abort
#print axioms DualCurveSecurity.Sampling.oneShotSimulator_mass
#print axioms DualCurveSecurity.SecondReduction.solver_bound
#print axioms DualCurveSecurity.SecondReduction.fork_extract_secret
#print axioms DualCurveSecurity.SecondReduction.main_pathCfReachable
#print axioms DualCurveSecurity.SecondReduction.solver_budget
#print axioms DualCurveSecurity.SecondReduction.adaptive_nonzero_tv
#print axioms DualCurveSecurity.SecondReduction.main_collision_bound
#print axioms DualCurveSecurity.SecondReduction.main_late_bound
#print axioms DualCurveSecurity.SecondReduction.honest_le_full_or_fault
#print axioms DualCurveSecurity.SecondReduction.main_failure_bound
#print axioms DualCurveSecurity.SecondReduction.nonzero_selected_le_source
#print axioms DualCurveSecurity.SecondReduction.nonzero_main_raw_support

#print axioms DualCurveSecurity.SecondReduction.fixed_game_honest
#print axioms DualCurveSecurity.SecondReduction.leaked_eq_honest
#print axioms DualCurveSecurity.SecondReduction.leaked_le_selection
#print axioms DualCurveSecurity.SecondReduction.theorem_A₂
#print axioms DualCurveSecurity.SecondReduction.theorem_A₂_queries
#print axioms DualCurveSecurity.SecondReduction.theorem_A₂_zero_queries
#print axioms DualCurveSecurity.SecondReduction.theorem_A₂_with_budget

#print axioms DualCurveSecurity.Suite.extractFirst_secret
#print axioms DualCurveSecurity.FirstReduction.main_pathCfReachable
#print axioms DualCurveSecurity.FirstReduction.fork_extract_secret
#print axioms DualCurveSecurity.FirstReduction.solver_bound
#print axioms DualCurveSecurity.FirstManaged.inner_commute
#print axioms DualCurveSecurity.FirstReduction.fixed_game_honest
#print axioms DualCurveSecurity.FirstReduction.leaked_eq_honest
#print axioms DualCurveSecurity.FirstReduction.main_failure_bound
#print axioms DualCurveSecurity.FirstReduction.main_collision_bound
#print axioms DualCurveSecurity.FirstReduction.main_late_bound
#print axioms DualCurveSecurity.FirstReduction.leaked_le_selection
#print axioms DualCurveSecurity.FirstReduction.theorem_A₁
#print axioms DualCurveSecurity.FirstReduction.theorem_A₁_queries
#print axioms DualCurveSecurity.FirstReduction.theorem_A₁_zero_queries
#print axioms DualCurveSecurity.FirstReduction.theorem_A₁_with_budget

#print axioms DualCurveSecurity.OrderPrimality.prime_n₁
#print axioms DualCurveSecurity.OrderPrimality.prime_n₂
#print axioms DualCurveSecurity.FirstReduction.theorem_A₁_queries_certified
#print axioms DualCurveSecurity.FirstReduction.theorem_A₁_zero_queries_certified
#print axioms DualCurveSecurity.FirstReduction.theorem_A₁_with_budget_certified
#print axioms DualCurveSecurity.SecondReduction.theorem_A₂_queries_certified
#print axioms DualCurveSecurity.SecondReduction.theorem_A₂_zero_queries_certified
#print axioms DualCurveSecurity.SecondReduction.theorem_A₂_with_budget_certified
