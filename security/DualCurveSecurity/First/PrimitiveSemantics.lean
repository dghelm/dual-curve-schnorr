module

public import DualCurveSecurity.PrimitiveSemantics
public import DualCurveSecurity.First.Reduction

@[expose] public section
namespace DualCurveSecurity.FirstReduction

-- The services and their interpretation are shared verbatim with A₂.
export SecondReduction (unit_uniform primitive_evalDist primitive_prEvent)

end DualCurveSecurity.FirstReduction
