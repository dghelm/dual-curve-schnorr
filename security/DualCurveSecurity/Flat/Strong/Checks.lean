import DualCurveSecurity.Flat.Strong.Accepted
import DualCurveSecurity.Flat.Strong.Leaked
import DualCurveSecurity.Flat.Strong.Replay
import DualCurveSecurity.Flat.Broken.Fork
import DualCurveSecurity.OrderPrimality

namespace DualCurveSecurity.Flat
open DCS OracleSpec OracleComp
open scoped OrderPrimality

#check Strong.programmed_excludes_success
#check Strong.advantage_fixed
#check Strong.suf_eq_leaked
#check Strong.leaked_eq_companion
#check Broken.broken_eq_companion
#check Broken.strongBroken_eq_companion
#check Broken.relative_eq
#check Broken.draw_budget
#check Broken.service_budget

section
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
  (P : Parameters A₁ A₂) (i : Survivor)

example (adv : Flat.SUFAdversary P) :
    Flat.sufExperiment P adv =
      Flat.strongCompanionExperiment P i (Reduction.honestCompanionAdversary i (Strong.ignoreLeak P i adv)) :=
  (Strong.suf_eq_leaked P i adv).trans (Strong.leaked_eq_companion P i _)

example (adv : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) i) :
    Flat.strongBrokenExperiment P i adv =
      Flat.strongCompanionExperiment P i (Broken.resolvedAdversary P i adv) :=
  Broken.strongBroken_eq_companion P i adv
end

end DualCurveSecurity.Flat
