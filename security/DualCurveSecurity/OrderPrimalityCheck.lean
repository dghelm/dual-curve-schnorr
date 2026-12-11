import DualCurveSecurity.SecondCorollariesCertified
import Lean.Util.CollectAxioms

/-! The explicit `@` checks the entire binder list. Each new statement must
match the original after supplying just its two primality arguments. -/
open DualCurveSecurity.OrderPrimality DualCurveSecurity.SecondReduction

example : type_of% (@theorem_A₂_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_queries_certified

example : type_of% (@theorem_A₂_zero_queries factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_zero_queries_certified

example : type_of% (@theorem_A₂_with_budget factPrimeN₁ factPrimeN₂) :=
  @theorem_A₂_with_budget_certified

/- Legacy imports make private proof bodies available to the transitive audit. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for mod in #[`DualCurveSecurity.OrderPrimality, `DualCurveSecurity.SecondCorollariesCertified] do
    let some idx := env.getModuleIdx? mod | throwError "Missing audit module {mod}"
    let mut count : Nat := 0
    for (name, _) in env.checked.get.constants.toList do
      if env.getModuleIdxFor? name == some idx then
        for ax in ← Lean.collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Disallowed axiom {ax} in {name}"
        count := count + 1
    if count == 0 then throwError "No declarations audited for {mod}"
    logInfo m!"Axiom whitelist passed for {count} declarations in {mod}."
