/- Exercise the public umbrella exactly as a downstream proof imports it. -/
import DualCurveSecurity

open DCS DualCurveSecurity OracleSpec OracleComp
open scoped DualCurveSecurity.OrderPrimality

example : Flat.hashOverhead = 276 := rfl
example : Flat.inDomain (ascii "c", ascii "m") := by decide
example : InputLengthsValid Flat.hashOverhead 0 (2^61 - 277) := by decide
example : ¬ InputLengthsValid Flat.hashOverhead 0 (2^61 - 276) := by decide
example : ¬ InputLengthsValid Flat.hashOverhead (2^32) 0 := by decide

section
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]
variable (P : Flat.Parameters A₁ A₂)

-- A single tagged-role query with the frozen field order and the v0.1 message framing.
example (r p : A₁ × A₂) (m : Message) :
    Flat.oracleTranscript P r.1 r.2 p.1 p.2 m =
      Flat.queryHash (P.encoding₁.encode r.1 ++ P.encoding₂.encode r.2 ++
        P.encoding₁.encode p.1 ++ P.encoding₂.encode p.2 ++ messageBlock m.1 m.2) := rfl

example (hash : Hash) (pk : A₁ × A₂) (m : Message) (bytes : Bytes) :
    simulateQ (Flat.evalWorld (Flat.hashOfRaw hash)) (Flat.verify P pk m (some bytes)) =
      pure (decide (DCS.verifyBytes (Flat.core P (taggedHash hash Flat.tag))
        RealEnvelope.codec₁ RealEnvelope.codec₂ pk.1 pk.2 m.1 m.2 bytes = .ok ())) :=
  Flat.evalWorld_verify P (Flat.hashOfRaw hash) pk m (some bytes)

example (side : Survivor) (b : Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side)
    (pk : A₁ × A₂) (x : CompanionScalar side) :
    OracleComp (Flat.SigningBase + DLSpec A₁ A₂ side) (CompanionPoint A₁ A₂ side × Message × Envelope) :=
  b.main pk x

end

#check Flat.eufExperiment
#check Flat.leakedExperiment
#check Flat.companionExperiment
#check Flat.brokenExperiment
#check Flat.sufExperiment
#check Flat.strongLeakedExperiment
#check Flat.strongCompanionExperiment
#check Flat.strongBrokenExperiment
#check Flat.relativeDLExperiment

#print axioms Flat.signature_fixedWorld
#print axioms Flat.valid_complete
#print axioms Flat.canonical_bytes_at_input
