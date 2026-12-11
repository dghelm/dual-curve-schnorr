module

public import DualCurveSecurity.First.HonestSignProjection
public import DualCurveSecurity.LoggedGame

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FirstManaged

-- The accepted ROM and signing query log retain physical SPEC ordering.
export Managed (validLog log_base_run)

end DualCurveSecurity.FirstManaged

namespace DualCurveSecurity.FirstReduction
open DCS OracleComp OracleSpec FirstManaged
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂]

export SecondReduction (loggedSign loggedHandler logged_sign_run signing_log_projection)

theorem ordinary_projection (P : Suite A₁ A₂) (x : Secrets) (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((ordinarySign P x m).run s) =ᵈ
      (loggedSign P x m).run (logCache s) := by
  have h := (mapped_run (erasedBase false) logBase logCache
    (fun q t => by rw [log_base_projection]) (P.sign x m) s).map
      (fun z : Envelope × LogState =>
        (z.1, (z.2.1, if inDomain m then m :: z.2.2 else z.2.2)))
  by_cases hm : inDomain m <;>
    simpa [ordinarySign, loggedSign, StateT.run_bind, hm, logCache,
      QueryImpl.simulateQ_mapStateTBase_run, erasedBase, Functor.map_map, map_bind, cache] using h

theorem honest_sign_projection (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (x₁ : Nonzero F₁)
    (m : Message) (s : State) :
    Prod.map id logCache <$> simulateQ primitiveImpl ((honestSign P x₂ x₁.val m).run s) =ᵈ
      (loggedSign P (x₁, x₂) m).run (logCache s) :=
  (honest_standard_projection P x₂ x₁.val m s).trans
    (((standard_ordinary P x₂ x₁ m s).map (Prod.map id logCache)).trans
      (ordinary_projection P (x₁, x₂) m s))

end DualCurveSecurity.FirstReduction
