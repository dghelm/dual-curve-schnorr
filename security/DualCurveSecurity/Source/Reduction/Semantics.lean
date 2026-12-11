module

public import DualCurveSecurity.Source.Reduction.Oracle
public import DualCurveSecurity.PrimitiveSemantics

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp MeasureTheory ProbabilityTheory

theorem primitive_evalDist {V : Type} [MeasurableSpace V] (p : OracleComp FocusSpec V) :
    𝒟[simulateQ primitiveImpl p] = 𝒟[p] := by
  apply evalDist_simulateQ_eq_of_forall
  intro q
  let : MeasurableSpace (FocusSpec.Range q) := ⊤
  rcases q with q | (event | u)
  · change @evalDist ProbComp _ (unifSpec.Range q) ⊤
        (HasQuery.query (spec := unifSpec) q : ProbComp (unifSpec.Range q)) =
      AnswerMeasure.toMeasure (spec := unifSpec) q
    rw [evalDist_query, MeasureTheory.trim_eq_self]
  · change @evalDist ProbComp _ Unit ⊤ (pure ()) =
      AnswerMeasure.toMeasure (spec := (Spy →ₒ Unit)) event
    rw [AnswerMeasure.toMeasure_eq_uniformOn]
    exact DualCurveSecurity.SecondReduction.unit_uniform
  · let : MeasurableSpace Challenge := ⊤
    change @evalDist ProbComp _ Challenge ⊤ ($ᵗ Challenge) =
      AnswerMeasure.toMeasure (spec := (Unit →ₒ Challenge)) u
    rw [SampleableType.evalDist_uniformSample, AnswerMeasure.toMeasure_eq_uniformOn]

theorem primitive_prEvent {V : Type} (p : OracleComp FocusSpec V) (event : V → Prop) :
    Pr{let v ← simulateQ primitiveImpl p}[event v] = Pr{let v ← p}[event v] := by
  let : MeasurableSpace V := ⊤
  simp only [prEvent_eq_evalDist_of_discrete, primitive_evalDist]

end DualCurveSecurity.Source.Reduction
