module

public import DualCurveSecurity.Source.Reduction.LoggedGame
public import DualCurveSecurity.Source.Reduction.Session

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

noncomputable def loggedSession (P : Parameters A₁ A₂) (x : Secrets) :
    QueryImpl (SessionSpec A₁ A₂) (StateT LogState ProbComp) :=
  logHandler P x + (fun r : VerifyRequest A₁ A₂ => simulateQ logBase (Source.verify P r.1 r.2.1 r.2.2))

@[simp] theorem logged_verify (P : Parameters A₁ A₂) (x : Secrets) (r : VerifyRequest A₁ A₂) :
    loggedSession P x (.inr r) = simulateQ logBase (Source.verify P r.1 r.2.1 r.2.2) := rfl

theorem logged_adversary_embed {V : Type} (P : Parameters A₁ A₂) (x : Secrets)
    (oa : OracleComp Source.SigningBase V) :
    simulateQ (loggedSession P x) (simulateQ (adversaryEmbed (A₁ := A₁) (A₂ := A₂)) oa) =
      simulateQ (logHandler P x) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  simp [adversaryEmbed, loggedSession, HasQuery.query]
  rfl

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)] in
theorem k_gate (p : Prop) [Decidable p] (fresh verified : Bool) :
    verified = true ∧ (p ∨ fresh = false) ↔ ((decide p || !fresh) && verified) = true := by
  cases fresh <;> cases verified <;> by_cases hp : p <;> simp [hp]

/-- Event checked by K before erasing the actual signing-reply log. -/
def RawSuccess {A : Type} (honest : A) (z : SessionResult A × State) : Prop :=
  z.1.2 = true ∧ (z.1.1.1 ≠ honest ∨ z.2.replyLog.wasQueried z.1.1.2.1 = false)

end DualCurveSecurity.Source.Reduction
