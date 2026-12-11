/- Import private proof bodies for the axiom audit. -/
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import DualCurveSecurity.Source.Broken.Fork
import DualCurveSecurity.Source.Strong.Canonical
import DualCurveSecurity.Source.Strong.Leaked

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`DualCurveSecurity.Source.Strong.Canonical, `DualCurveSecurity.Source.Strong.Leaked,
    `DualCurveSecurity.Source.Broken.Games, `DualCurveSecurity.Source.Broken.Fork]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut used : Array Name := #[]
  for mod in modules do
    let roots := env.checked.get.constants.toList.filterMap fun (n, _) => do
      let idx ← env.getModuleIdxFor? n
      guard (env.header.moduleNames[idx.toNat]! == mod)
      return n
    if roots.isEmpty then throwError "No declarations found in {mod}"
    for root in roots do
      for ax in ← collectAxioms root do
        unless allowed.contains ax do throwError "Disallowed axiom {ax} reachable from {root}"
        unless used.contains ax do used := used.push ax
    logInfo m!"{mod} has {roots.length} audited declarations."
  logInfo m!"Reachable axioms across the VSRC strong-game and forwarding modules: {used}."

#check DualCurveSecurity.Source.Strong.signing_cell_replay
#check DualCurveSecurity.Source.Strong.strongFresh_eq_false_of_replay
#check DualCurveSecurity.Source.Broken.relative_experiment
#check DualCurveSecurity.Source.Broken.Session.service_budget
#check DualCurveSecurity.Source.Broken.Session.draw_budget
