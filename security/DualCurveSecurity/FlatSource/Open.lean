module

public import DualCurveSecurity.FlatSource.Transfer
public import DualCurveSecurity.FlatSource.Budget

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.FlatSource
open DCS OracleSpec OracleComp
attribute [local implicit_reducible] PFunctor.Idx

/-- Leave the companion-DL service open. This handler never answers it. -/
def translateOpen {A₁ A₂ : Type} (side : Survivor) :
    QueryImpl (SigningBase + DLSpec A₁ A₂ side) (OracleComp (Flat.SigningBase + DLSpec A₁ A₂ side))
  | .inl (.inl (.inl n)) => HasQuery.query (spec := Flat.SigningBase + DLSpec A₁ A₂ side) (.inl (.inl (.inl n)))
  | .inl (.inl (.inr b)) => HasQuery.query (spec := Flat.SigningBase + DLSpec A₁ A₂ side) (.inl (.inl (.inr (routeAddress b))))
  | .inl (.inr m) => if m.1 = [] then HasQuery.query (spec := Flat.SigningBase + DLSpec A₁ A₂ side) (.inl (.inr m)) else pure none
  | .inr p => HasQuery.query (spec := Flat.SigningBase + DLSpec A₁ A₂ side) (.inr p)

theorem translateOpen_hash_bound {A₁ A₂ V : Type} (side : Survivor)
    (oa : OracleComp (SigningBase + DLSpec A₁ A₂ side) V) (q : Nat)
    (h : IsQueryBoundP oa (DualCurveSecurity.Broken.ordinary hashQuery) q) :
    IsQueryBoundP (simulateQ (translateOpen side) oa)
      (DualCurveSecurity.Broken.ordinary Flat.hashQuery) q := by
  apply h.simulateQ_of_step
  · rintro (((n | b) | m) | p) hq
    · cases hq
    · simp only [translateOpen]
      exact (isQueryBoundP_query_iff _ _ _).mpr (fun _ => Nat.zero_lt_one)
    · cases hq
    · cases hq
  · rintro (((n | b) | m) | p) hq
    · simp only [translateOpen]
      exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [DualCurveSecurity.Broken.ordinary])
    · exact (hq trivial).elim
    · by_cases hc : m.1 = []
      · simp only [translateOpen,hc,↓reduceIte]
        exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [DualCurveSecurity.Broken.ordinary])
      · simp only [translateOpen,hc,↓reduceIte]
        exact isQueryBoundP_pure _ _ _
    · simp only [translateOpen]
      exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [DualCurveSecurity.Broken.ordinary])

theorem translateOpen_sign_bound {A₁ A₂ V : Type} (side : Survivor)
    (oa : OracleComp (SigningBase + DLSpec A₁ A₂ side) V) (q : Nat)
    (h : IsQueryBoundP oa (DualCurveSecurity.Broken.ordinary signQuery) q) :
    IsQueryBoundP (simulateQ (translateOpen side) oa)
      (DualCurveSecurity.Broken.ordinary Flat.signQuery) q := by
  apply h.simulateQ_of_step
  · rintro (((n | b) | m) | p) hq
    · cases hq
    · cases hq
    · by_cases hc : m.1 = []
      · simp only [translateOpen,hc,↓reduceIte]
        exact (isQueryBoundP_query_iff _ _ _).mpr (fun _ => Nat.zero_lt_one)
      · simp only [translateOpen,hc,↓reduceIte]
        exact isQueryBoundP_pure _ _ _
    · cases hq
  · rintro (((n | b) | m) | p) hq
    · simp only [translateOpen]
      exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [DualCurveSecurity.Broken.ordinary])
    · simp only [translateOpen]
      exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [DualCurveSecurity.Broken.ordinary])
    · exact (hq trivial).elim
    · simp only [translateOpen]
      exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [DualCurveSecurity.Broken.ordinary])

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

def brokenAdversary (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    Flat.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side where
  main pk x := (fun r => (r.1,r.2.1,cleanEnvelope r.2.1 r.2.2)) <$>
    simulateQ (translateOpen side) (adv.main pk x)

omit [DecidableEq A₁] [DecidableEq A₂] in
/-- Service resolution commutes with translation only in this proof-side
identity. The transferred solver retains the open service. -/
theorem resolve_translate (P : Parameters A₁ A₂) (side : Survivor) {V : Type}
    (oa : OracleComp (SigningBase + DLSpec A₁ A₂ side) V) :
    simulateQ (Flat.SigningBase.passthrough + (fun p => pure (P.companionLog side p)))
      (simulateQ (translateOpen side) oa) =
    simulateQ translate (simulateQ (SigningBase.passthrough + (fun p => pure (P.companionLog side p))) oa) := by
  have hl (q : SigningBase.Domain) :
      ((SigningBase.passthrough + (fun p => pure (P.companionLog side p))) :
        QueryImpl (SigningBase + DLSpec A₁ A₂ side) (OracleComp SigningBase)) (.inl q) =
        HasQuery.query (spec := SigningBase) q := rfl
  have hr (p : CompanionPoint A₁ A₂ side) :
      ((SigningBase.passthrough + (fun p => pure (P.companionLog side p))) :
        QueryImpl (SigningBase + DLSpec A₁ A₂ side) (OracleComp SigningBase)) (.inr p) =
        pure (P.companionLog side p) := rfl
  induction oa using OracleComp.inductionOn with
  | pure v => simp
  | query_bind q next ih =>
    rcases q with ((n | b) | m) | p
    · simp [translateOpen,translate,HasQuery.query,hl,ih]
    · simp [translateOpen,translate,HasQuery.query,hl,ih]
    · by_cases hc : m.1 = [] <;> simp [translateOpen,translate,hc,HasQuery.query,hl,ih]
    · simp [translateOpen,HasQuery.query,hr,ih]

theorem broken_transfer (P : Parameters A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    simulateQ routeBase (brokenExperiment P side adv) =
      Flat.brokenExperiment P side (brokenAdversary side adv) := by
  rw [FlatSource.brokenExperiment.eq_def,companion_transfer]
  unfold Flat.brokenExperiment
  congr 1
  unfold companionAdversary brokenAdversary
  congr 1
  funext pk x
  simp [resolve_translate]

theorem strong_broken_transfer (P : Parameters A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    simulateQ routeBase (strongBrokenExperiment P side adv) =
      Flat.strongBrokenExperiment P side (brokenAdversary side adv) := by
  rw [FlatSource.strongBrokenExperiment.eq_def,strong_companion_transfer]
  unfold Flat.strongBrokenExperiment
  congr 1
  unfold companionAdversary brokenAdversary
  congr 1
  funext pk x
  simp [resolve_translate]


theorem broken_advantage (P : Parameters A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    advantage (brokenExperiment P side adv) =
      Flat.advantage (Flat.brokenExperiment P side (brokenAdversary side adv)) := by
  rw [← broken_transfer,advantage_route]
  rfl

theorem strong_broken_advantage (P : Parameters A₁ A₂) (side : Survivor)
    (adv : BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    advantage (strongBrokenExperiment P side adv) =
      Flat.advantage (Flat.strongBrokenExperiment P side (brokenAdversary side adv)) := by
  rw [← strong_broken_transfer,advantage_route]
  rfl

end DualCurveSecurity.FlatSource
