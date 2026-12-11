module

public import DualCurveSecurity.Source.Reduction.Second.FullDomination
public import DualCurveSecurity.Source.Reduction.Second.Session
public import DualCurveSecurity.Source.Reduction.Second.CacheShape
public import DualCurveSecurity.Source.Reduction.Faults
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def honestSession (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) :
    QueryImpl (SessionSpec A₁ A₂) Run :=
  (baseImpl .second true + honestSign P x target) +
    (fun r : VerifyRequest A₁ A₂ => simulateQ (baseImpl .second false) (Source.verify P r.1 r.2.1 r.2.2))

/-- Off-failure domination compares complete post-states and replies. -/
theorem full_session_domination (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂) :
    QueryImpl.DominatedUntilBad
      (primitiveImpl.mapStateTBase (sessionImpl P x (target.val • P.second.generator)))
      (primitiveImpl.mapStateTBase (honestSession P x target)) id (fun _ => True)
      (fun s => s.badSim = true) := by
  rintro ((q | m) | r) s _ _ Q
  · exact prEvent_and_le_left _ _ _
  · exact full_sign_domination P x target m s Q
  · exact prEvent_and_le_left _ _ _

theorem full_session_fault_sticky (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) :
    QueryImpl.PreservesInv (primitiveImpl.mapStateTBase (sessionImpl P x y))
      (fun s => s.badSim = true) := by
  intro q s hs z hz
  have hraw : QueryImpl.PreservesInv (sessionImpl P x y) (fun s => s.badSim = true) := by
    apply QueryImpl.PreservesInv.add (handler_protocol faultRules P x y)
    intro r st hst w hw
    exact simulateQ_run_preservesInv _ _ (faultRules.base .second false) _ st hst w hw
  exact hraw q s hs z (support_simulateQ_subset primitiveImpl _ hz)

/-- Whole-interaction complement inequality. The identity atom is charged by
badSim once; no extra TV term is added to this game-comparison inequality. -/
theorem honest_le_full_or_fault {V : Type} (P : Parameters A₁ A₂) (x : Nonzero F₁) (target : Nonzero F₂)
    (oa : OracleComp (SessionSpec A₁ A₂) V) (s : State) (Q : V × State → Prop) :
    Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase (honestSession P x target)) oa).run s}[Q z] ≤
      Pr{let z ← (simulateQ (primitiveImpl.mapStateTBase
        (sessionImpl P x (target.val • P.second.generator))) oa).run s}[Q z ∨ z.2.badSim] := by
  exact (full_session_domination P x target).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (full_session_fault_sticky P x _) oa s trivial Q

end DualCurveSecurity.Source.Reduction.Second
