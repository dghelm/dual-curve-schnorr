module

public import DualCurveSecurity.Source.Reduction.LogSign
public import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

@[expose] public section
namespace DualCurveSecurity.Source.Reduction
open DCS OracleSpec OracleComp

@[simp] theorem rom_queryHash (b : Bytes) :
    simulateQ Source.HashSpec.romImpl (Source.queryHash b) = Source.HashSpec.randomOracle b := by
  simp [Source.queryHash, HasQuery.query]

@[simp] theorem rom_sample_run {V : Type} (p : ProbComp V) (c : Source.HashSpec.QueryCache) :
    (simulateQ Source.HashSpec.romImpl (liftM p : OracleComp Source.Base V)).run c =
      (fun v => (v, c)) <$> p :=
  roSim.run_liftM Source.HashSpec.randomOracle p c

end DualCurveSecurity.Source.Reduction
