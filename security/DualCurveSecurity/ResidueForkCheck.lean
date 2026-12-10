import DualCurveSecurity.ResidueFork
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit every declaration from the proof module, including private helpers.
The security library's existing module glob runs this check in its normal build. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `DualCurveSecurity.ResidueFork
    | throwError "ResidueFork module missing from audit"
  let mut count : Nat := 0
  for (name, _) in env.checked.get.constants.toList do
    if env.getModuleIdxFor? name == some idx then
      for ax in ← Lean.collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Disallowed axiom {ax} in {name}"
      count := count + 1
  if count == 0 then throwError "No residue fork declarations audited"
  logInfo m!"Axiom whitelist passed for {count} residue fork declarations."

#print axioms DualCurveSecurity.ResidueFork.le_prEvent_residueFork
#print axioms DualCurveSecurity.ResidueFork.secp256k1_fiber_le_two
#print axioms DualCurveSecurity.ResidueFork.le_prEvent_secp256k1_residueFork
