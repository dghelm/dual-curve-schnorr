module

public import DualCurveSecurity.Strong.First.ReturnedSign

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.First
open DCS OracleComp OracleSpec FirstManaged
open DualCurveSecurity.FirstReduction
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

theorem handler_returnedGood (P : Suite A₁ A₂) (x₂ : Nonzero F₂) (y : A₁) (hy : y ≠ 0)
    (q : SigningBase.Domain) (s : State) (log : QueryLog SignSpec)
    (hs : ReturnedGood P (y, x₂.val • P.second.generator) s log)
    (z : SigningBase.Range q × State) (hz : z ∈ support ((handler P x₂ y q).run s)) :
    ReturnedGood P (y, x₂.val • P.second.generator) z.2 (log ++ signingEntry q z.1) := by
  cases q with
  | inl q => simpa only [signingEntry, List.append_nil] using base_returnedGood P _ true q s log hs z hz
  | inr m => exact sign_returnedGood P x₂ y hy m s log hs z hz

/-- The invariant refers to replies actually logged while running the same
adaptive adversary, including repeated requests and failed signing replies. -/
theorem logged_run_returnedGood {V : Type} (P : Suite A₁ A₂) (x₂ : Nonzero F₂)
    (y : A₁) (hy : y ≠ 0) (oa : OracleComp SigningBase V)
    (s : State) (log : QueryLog SignSpec)
    (hs : ReturnedGood P (y, x₂.val • P.second.generator) s log)
    (z : (V × QueryLog SigningBase) × State)
    (hz : z ∈ support ((simulateQ (handler P x₂ y) oa.withQueryLog).run s)) :
    ReturnedGood P (y, x₂.val • P.second.generator) z.2 (log ++ signingReplies z.1.2) := by
  induction oa using OracleComp.inductionOn generalizing s log z with
  | pure v =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simpa only [signingReplies_nil, List.append_nil] using hs
  | query_bind q next ih =>
    rw [logged_bind] at hz
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_map, StateT.run_bind,
      StateT.run_map] at hz
    obtain ⟨a, ha, hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨b, hb, rfl⟩ := mem_support_map_peel _ _ hz
    have hga := handler_returnedGood P x₂ y hy q s log hs a ha
    have hgb := ih a.1 a.2 (log ++ signingEntry q a.1) hga b hb
    simpa only [signingReplies_cons, List.append_assoc] using hgb

theorem verify_returnedGood (P : Suite A₁ A₂) (pk actual : A₁ × A₂) (m : Message) (bs : Envelope)
    (s : State) (log : QueryLog SignSpec) (hs : ReturnedGood P pk s log)
    (z : Bool × State) (hz : z ∈ support ((simulateQ (baseImpl false) (P.verify actual m bs)).run s)) :
    ReturnedGood P pk z.2 log := by
  exact simulateQ_run_preservesInv _ (fun t => ReturnedGood P pk t log)
    (fun q t ht out hout => base_returnedGood P pk false q t log ht out hout)
    (P.verify actual m bs) s hs z hz

end DualCurveSecurity.Strong.First
