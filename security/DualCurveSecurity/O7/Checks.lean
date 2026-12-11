import DualCurveSecurity.O7.Orders
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- The library glob runs this check while the prototype is outside the security umbrella. -/
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for root in #[``DualCurveSecurity.O7.simulateCompanion_bound,
      ``DualCurveSecurity.O7.fullField_bound, ``DualCurveSecurity.O7.nonzero_bound,
      ``DualCurveSecurity.O7.generic_first, ``DualCurveSecurity.O7.generic_second] do
    let axioms ← collectAxioms root
    for ax in axioms do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {root}"
    logInfo m!"{root}: {axioms}"
