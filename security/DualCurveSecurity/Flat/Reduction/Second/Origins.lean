module

public import DualCurveSecurity.Flat.Reduction.Second.Invariants
public import DualCurveSecurity.Flat.Reduction.Invariants

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
theorem base_absent (adv : Bool) (o : Origin)
    (ho : ∀ s : State, (if adv then (.adversary s.focusCount s.trace.length : Origin) else .verification) ≠ o) :
    QueryImpl.PreservesInv (baseImpl adv) (Absent o) := by
  rintro (n | b)
  · exact StateT.preservesInv_monadLift _ _
  · exact hash_absent adv b o ho

omit [DecidableEq A₁] in
theorem handler_absent (P : Parameters A₁ A₂) (x : Nonzero F₁) (y : A₂) (o : Origin)
    (ha : ∀ s : State, (.adversary s.focusCount s.trace.length : Origin) ≠ o)
    (hs : (.signing : Origin) ≠ o) : QueryImpl.PreservesInv (handler P x y) (Absent o) := by
  rintro (q | m)
  · exact base_absent true o ha q
  · exact sign_protocol (absent_sign_rules o hs) P x y m

theorem main_noInner (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) : NoInner out.state := by
  rw [main] at hout
  obtain ⟨x,_,hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r,hr,hout⟩ := mem_support_bind_peel _ _ hout
  rw [finish] at hout
  obtain ⟨v,hv,hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  have hh := simulateQ_run_preservesInv _ _ (handler_absent P x y .inner (fun _ => by simp) (by simp))
    (adv.main (x.val • P.first.generator, y) x.val) {} (absent_empty .inner) r hr
  exact simulateQ_run_preservesInv _ _ (base_absent false .inner (fun _ => by simp)) _ r.2 hh v hv

end DualCurveSecurity.Flat.Reduction.Second
