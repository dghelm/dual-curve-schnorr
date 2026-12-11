module

public import DualCurveSecurity.Source.Reduction.ROM
public import DualCurveSecurity.Source.Reduction.WeightedHazard

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp
variable {A₁ A₂ : Type}

abbrev VerifyRequest (A₁ A₂ : Type) := (A₁ × A₂) × Message × Envelope
abbrev VerifySpec (A₁ A₂ : Type) := VerifyRequest A₁ A₂ →ₒ Bool
/-- The sole extra caller service executes the ONE final verifier. Grouping its
three hash evaluations gives the exact budget qa_h + 3 qs + 3. It is proof
bookkeeping, not another random oracle. -/
abbrev SessionSpec (A₁ A₂ : Type) := Source.SigningBase + VerifySpec A₁ A₂
abbrev SessionResult (A : Type) := (A × Message × Envelope) × Bool

def adversaryEmbed : QueryImpl Source.SigningBase (OracleComp (SessionSpec A₁ A₂)) :=
  fun q => HasQuery.query (spec := SessionSpec A₁ A₂) (.inl q)

abbrev sessionHash : (SessionSpec A₁ A₂).Domain → Prop
  | .inl q => Source.hashQuery q
  | .inr _ => False
abbrev sessionTriple : (SessionSpec A₁ A₂).Domain → Prop
  | .inl q => Source.signQuery q
  | .inr _ => True
abbrev sessionSign : (SessionSpec A₁ A₂).Domain → Prop
  | .inl q => Source.signQuery q
  | .inr _ => False

instance : DecidablePred (sessionHash (A₁ := A₁) (A₂ := A₂)) := by
  rintro (q | r) <;> dsimp [sessionHash] <;> infer_instance
instance : DecidablePred (sessionTriple (A₁ := A₁) (A₂ := A₂)) := by
  rintro (q | r) <;> dsimp [sessionTriple] <;> infer_instance
instance : DecidablePred (sessionSign (A₁ := A₁) (A₂ := A₂)) := by
  rintro (q | r) <;> dsimp [sessionSign] <;> infer_instance

end DualCurveSecurity.Source.Reduction
