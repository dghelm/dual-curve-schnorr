module

public import DualCurveSecurity.FlatSource.SigningLog
public import DualCurveSecurity.Flat.Reduction.All
public import DualCurveSecurity.Flat.Strong.All
public import DualCurveSecurity.Flat.Broken.All

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

/-- Explicit budget-preserving adversary for the existing Flat K game. -/
def companionAdversary (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) side where
  main pk x := (fun r => (r.1,r.2.1,cleanEnvelope r.2.1 r.2.2)) <$>
    simulateQ translate (adv.main pk x)

def leakedAdversary (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.LeakedAdversary (A₁ := A₁) (A₂ := A₂) side where
  main pk x := (fun r => (r.1,cleanEnvelope r.1 r.2)) <$>
    simulateQ translate (adv.main pk x)

/-- Full experiment transfer, retaining the K changed-key disjunction and
using the filtered actual reply log only after an accepted empty-ctx output. -/
theorem companion_transfer (P : Parameters A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    simulateQ routeBase (companionExperiment P side adv) =
      Flat.companionExperiment P side (companionAdversary side adv) := by
  classical
  simp only [companionExperiment,Flat.companionExperiment,signature,Flat.signature,
    simulateQ_bind,simulateQ_pure,route_sample,companionAdversary,
    SignatureAlg.Wire.runWithSigningOracle_map,bind_map_left]
  apply bind_congr
  intro x
  have hlog := signing_log_transfer P x.1 x.2 (adv.main x.1 (companionSecret side x.2))
  simp only [Flat.signature,signature] at hlog
  rw [hlog]
  simp only [bind_map_left,Prod.map,id_eq]
  apply bind_congr
  intro z
  rw [route_verify]
  by_cases hc : z.1.2.1.1 = []
  · simp only [cleanEnvelope,hc,↓reduceIte]
    rw [filterLog_message z.2 z.1.2.1 hc]
  · simp [cleanEnvelope,hc,Flat.verify]

theorem strong_companion_transfer (P : Parameters A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    simulateQ routeBase (strongCompanionExperiment P side adv) =
      Flat.strongCompanionExperiment P side (companionAdversary side adv) := by
  classical
  simp only [strongCompanionExperiment,Flat.strongCompanionExperiment,signature,Flat.signature,
    simulateQ_bind,simulateQ_pure,route_sample,companionAdversary,
    SignatureAlg.Wire.runWithSigningOracle_map,bind_map_left]
  apply bind_congr
  intro x
  have hlog := signing_log_transfer P x.1 x.2 (adv.main x.1 (companionSecret side x.2))
  simp only [Flat.signature,signature] at hlog
  rw [hlog]
  simp only [bind_map_left,Prod.map,id_eq]
  apply bind_congr
  intro z
  rw [route_verify]
  by_cases hc : z.1.2.1.1 = []
  · simp only [cleanEnvelope,hc,↓reduceIte]
    rw [filterLog_pair z.2 z.1.2.1 z.1.2.2 hc]
  · simp [cleanEnvelope,hc,Flat.verify]

theorem leaked_transfer (P : Parameters A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    simulateQ routeBase (leakedExperiment P side adv) =
      Flat.leakedExperiment P side (leakedAdversary side adv) := by
  simp only [leakedExperiment,Flat.leakedExperiment,signature,Flat.signature,
    simulateQ_bind,simulateQ_pure,route_sample,leakedAdversary,
    SignatureAlg.Wire.runWithSigningOracle_map,bind_map_left]
  apply bind_congr
  intro x
  have hlog := signing_log_transfer P x.1 x.2 (adv.main x.1 (companionSecret side x.2))
  simp only [Flat.signature,signature] at hlog
  rw [hlog]
  simp only [bind_map_left,Prod.map,id_eq]
  apply bind_congr
  intro z
  rw [route_verify]
  by_cases hc : z.1.1.1 = []
  · simp only [cleanEnvelope,hc,↓reduceIte]
    rw [filterLog_message z.2 z.1.1 hc]
  · simp [cleanEnvelope,hc,Flat.verify]

theorem strong_leaked_transfer (P : Parameters A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    simulateQ routeBase (strongLeakedExperiment P side adv) =
      Flat.strongLeakedExperiment P side (leakedAdversary side adv) := by
  simp only [strongLeakedExperiment,Flat.strongLeakedExperiment,signature,Flat.signature,
    simulateQ_bind,simulateQ_pure,route_sample,leakedAdversary,
    SignatureAlg.Wire.runWithSigningOracle_map,bind_map_left]
  apply bind_congr
  intro x
  have hlog := signing_log_transfer P x.1 x.2 (adv.main x.1 (companionSecret side x.2))
  simp only [Flat.signature,signature] at hlog
  rw [hlog]
  simp only [bind_map_left,Prod.map,id_eq]
  apply bind_congr
  intro z
  rw [route_verify]
  by_cases hc : z.1.1.1 = []
  · simp only [cleanEnvelope,hc,↓reduceIte]
    rw [filterLog_pair z.2 z.1.1 z.1.2 hc]
  · simp [cleanEnvelope,hc,Flat.verify]


theorem companion_advantage (P : Parameters A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    advantage (companionExperiment P side adv) =
      Flat.advantage (Flat.companionExperiment P side (companionAdversary side adv)) := by
  rw [← companion_transfer,advantage_route]
  rfl

theorem strong_companion_advantage (P : Parameters A₁ A₂) (side : Survivor)
    (adv : CompanionAdversary (A₁ := A₁) (A₂ := A₂) side) :
    advantage (strongCompanionExperiment P side adv) =
      Flat.advantage (Flat.strongCompanionExperiment P side (companionAdversary side adv)) := by
  rw [← strong_companion_transfer,advantage_route]
  rfl

theorem leaked_advantage (P : Parameters A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    advantage (leakedExperiment P side adv) =
      Flat.advantage (Flat.leakedExperiment P side (leakedAdversary side adv)) := by
  rw [← leaked_transfer,advantage_route]
  rfl

theorem strong_leaked_advantage (P : Parameters A₁ A₂) (side : Survivor)
    (adv : LeakedAdversary (A₁ := A₁) (A₂ := A₂) side) :
    advantage (strongLeakedExperiment P side adv) =
      Flat.advantage (Flat.strongLeakedExperiment P side (leakedAdversary side adv)) := by
  rw [← strong_leaked_transfer,advantage_route]
  rfl

end DualCurveSecurity.FlatSource
