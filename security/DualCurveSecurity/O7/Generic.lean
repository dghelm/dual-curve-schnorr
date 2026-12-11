module

public import VCVio.CryptoFoundations.GroupModel.GenericHardness
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import DualCurveSecurity.Sampling

/-! Independent generic registers for the two groups in security-proof §9.2.
The companion table stores exponents relative to its own generator. -/

@[expose] public section

namespace DualCurveSecurity.O7
open GroupModel OracleComp OracleSpec
open scoped ENNReal

abbrev logSpec (K : Type) : OracleSpec Handle := fun _ => K
abbrev companionSpec (K : Type) := spec K groupSig + logSpec K
abbrev relativeSpec (F K : Type) := genSpec F groupSig + companionSpec K

variable {F K : Type}

/-- Only a surviving-group operation is charged. -/
def charged (q : (relativeSpec F K).Domain) : Bool :=
  Sum.elim isGroupOp (fun _ => false) q

abbrev CompanionTable (K : Type) := Tbl (fun _ : Unit => K)

/-- Companion arithmetic uses the existing group handler on exponent registers.
Reading a log uses the same register and zero default as the arithmetic handler. -/
def companionStep [Field K] [DecidableEq K] :
    QueryImpl (companionSpec K) (StateT (CompanionTable K) Id) :=
  QueryImpl.add (impl (F := K) (Model.group K) (fun _ => id) Id)
    (fun h t => (lookup t () h, t))

def handler [Field K] [DecidableEq K] :
    QueryImpl (relativeSpec F K) (StateT (CompanionTable K) (OracleComp (genSpec F groupSig))) :=
  QueryImpl.add
    (fun q t => (fun a => (a, t)) <$>
      (liftM ((genSpec F groupSig).query q) : OracleComp (genSpec F groupSig) _))
    (fun q t => pure ((companionStep q).run t))

/-- The initial companion register holds its generator, of logarithm one. -/
def simulateCompanion [Field K] [DecidableEq K] {α : Type}
    (A : OracleComp (relativeSpec F K) α) : OracleComp (genSpec F groupSig) α :=
  Prod.fst <$> (simulateQ handler A).run (fun _ => [1])

theorem simulateCompanion_bound [Field K] [DecidableEq K] {α : Type}
    (A : OracleComp (relativeSpec F K) α) (t : ℕ)
    (h : IsQueryBoundP A (fun q => charged q = true) t) :
    IsQueryBoundP (simulateCompanion A) (fun q => isGroupOp q = true) t := by
  rw [simulateCompanion, isQueryBoundP_map_iff]
  apply h.simulateQ_run_of_step
  · rintro (q | q) hq st
    · change IsQueryBoundP ((fun a => (a, st)) <$>
        (liftM ((genSpec F groupSig).query q) : OracleComp (genSpec F groupSig) _)) _ 1
      rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ q 1).2 (fun _ => by decide)
    · cases hq
  · rintro (q | q) hq st
    · change IsQueryBoundP ((fun a => (a, st)) <$>
        (liftM ((genSpec F groupSig).query q) : OracleComp (genSpec F groupSig) _)) _ 0
      rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ q 0).2 (fun hp => (hq hp).elim)
    · change IsQueryBoundP (pure ((companionStep q).run st)) _ 0
      simp

variable [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable [Field K] [DecidableEq K]
variable {G : Type} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Uniform full-field challenge. All companion queries may be adaptive. -/
theorem fullField_bound (g : G) (hg : g ≠ 0) (A : OracleComp (relativeSpec F K) F)
    (t : ℕ) (h : IsQueryBoundP A (fun q => charged q = true) t) :
    Pr{let b ← DiffieHellman.dlogExperiment g (DLogAdversary.ofGeneric (simulateCompanion A))}[b = true]
      ≤ (((t + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F :=
  dlogExperiment_ofGeneric_le g hg _ t (simulateCompanion_bound A t h)

/-- Sample a nonzero surviving exponent, as in the project's relative DL game. -/
noncomputable def nonzeroExperiment (g : G) (A : OracleComp (relativeSpec F K) F) : ProbComp Bool := do
  let x ← $ᵗ (Nonzero F)
  let guess ← DLogAdversary.ofGeneric (simulateCompanion A) g (x.val • g)
  pure (decide (guess = x.val))

private theorem uniformAverage {T : Type} [Fintype T] [SampleableType T]
    (trial : T → ProbComp Bool) :
    Pr{let b ← ($ᵗ T >>= trial)}[b = true] =
      (∑ x, Pr{let b ← trial x}[b = true]) / Fintype.card T := by
  rw [prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, ← Finset.mul_sum, div_eq_mul_inv]
  rw [mul_comm]

/-- Restricting the challenge to the nonzero scalars changes the denominator to |F| − 1. -/
theorem nonzero_bound (g : G) (hg : g ≠ 0) (A : OracleComp (relativeSpec F K) F)
    (t : ℕ) (h : IsQueryBoundP A (fun q => charged q = true) t) :
    Pr{let b ← nonzeroExperiment g A}[b = true] ≤
      (((t + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) := by
  let trial := fun x : F => do
    let guess ← DLogAdversary.ofGeneric (simulateCompanion A) g (x • g)
    pure (decide (guess = x))
  let win := fun x : F => Pr{let b ← trial x}[b = true]
  have hall := fullField_bound g hg A t h
  change Pr{let b ← ($ᵗ F >>= trial)}[b = true] ≤ _ at hall
  rw [uniformAverage] at hall
  have hcard : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htotal := mul_le_mul' hall (le_refl (Fintype.card F : ℝ≥0∞))
  simp only [ENNReal.div_mul_cancel hcard (ENNReal.natCast_ne_top _)] at htotal
  have hsub : (∑ x : Nonzero F, win x.val) ≤ ∑ x : F, win x := by
    rw [Fintype.sum_eq_add_sum_subtype_ne win 0]
    exact le_add_self
  change Pr{let b ← ($ᵗ (Nonzero F) >>= fun x => trial x.val)}[b = true] ≤ _
  rw [uniformAverage, Sampling.nonzero_card]
  exact ENNReal.div_le_div_right (hsub.trans htotal) _

end DualCurveSecurity.O7
