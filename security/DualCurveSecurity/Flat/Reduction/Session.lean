module

public import DualCurveSecurity.Flat.Reduction.ROM

@[expose] public section
namespace DualCurveSecurity.Flat.Reduction
open DCS OracleSpec OracleComp
variable {A₁ A₂ : Type}
abbrev VerifyRequest (A₁ A₂ : Type) := (A₁ × A₂) × Message × Envelope
abbrev VerifySpec (A₁ A₂ : Type) := VerifyRequest A₁ A₂ →ₒ Bool
/-- Bookkeeping for the ONE final verification, not a new oracle role. -/
abbrev SessionSpec (A₁ A₂ : Type) := Flat.SigningBase + VerifySpec A₁ A₂
abbrev SessionResult (A : Type) := (A × Message × Envelope) × Bool

def adversaryEmbed : QueryImpl Flat.SigningBase (OracleComp (SessionSpec A₁ A₂)) :=
  fun q => HasQuery.query (spec := SessionSpec A₁ A₂) (.inl q)
abbrev sessionHash : (SessionSpec A₁ A₂).Domain → Prop
  | .inl q => Flat.hashQuery q | .inr _ => False
abbrev sessionSign : (SessionSpec A₁ A₂).Domain → Prop
  | .inl q => Flat.signQuery q | .inr _ => False
instance : DecidablePred (sessionHash (A₁ := A₁) (A₂ := A₂)) := by
  rintro (q | r) <;> dsimp [sessionHash] <;> infer_instance
instance : DecidablePred (sessionSign (A₁ := A₁) (A₂ := A₂)) := by
  rintro (q | r) <;> dsimp [sessionSign] <;> infer_instance

end DualCurveSecurity.Flat.Reduction
