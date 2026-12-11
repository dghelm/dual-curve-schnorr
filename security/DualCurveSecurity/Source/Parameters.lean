module

public import DualCurveSecurity.GameAdapter

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source
open DCS OracleSpec OracleComp

/-- VSRC uses the existing real-order algebra/encoding parameters. The protocol
and hash interface below are separate from SPEC v0.1's three-role scheme. -/
abbrev Parameters (A₁ A₂ : Type)
    [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
    [AddCommGroup A₁] [AddCommGroup A₂] [Module F₁ A₁] [Module F₂ A₂] :=
  DualCurveSecurity.Suite A₁ A₂

/-- ONE byte-indexed random function, with no role index or domain tag. -/
abbrev HashSpec := Bytes →ₒ Challenge
abbrev Base := unifSpec + HashSpec
abbrev SigningBase := Base + SignSpec

/-- One shared lazy table for adversary, signer and final verifier. -/
noncomputable def runtime : ProbCompRuntime (OracleComp Base) :=
  ProbCompRuntime.rom HashSpec ∅

/-- Context remains an API field, but VSRC admits only the empty context. The
frozen variant retains SPEC v0.1's conservative input-length domain. -/
def inDomain (m : Message) : Prop := m.1 = [] ∧ DualCurveSecurity.inDomain m
instance (m : Message) : Decidable (inDomain m) := inferInstanceAs (Decidable (_ ∧ _))

def innerInput {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    (r p : A) (msg : Bytes) : Bytes := enc.encode r ++ enc.encode p ++ msg

def combineInput (u v : Challenge) : Bytes := u.bytes ++ v.bytes

def queryHash (b : Bytes) : OracleComp Base Challenge :=
  HasQuery.query (spec := Base) (.inr b)

@[simp] theorem combineInput_length (u v : Challenge) : (combineInput u v).length = 64 := by
  simp [combineInput, u.width, v.width]

theorem combineInput_injective (u v u' v' : Challenge)
    (h : combineInput u v = combineInput u' v') : u = u' ∧ v = v' := by
  have hh := Encoding.split_fixed_prefix u.bytes v.bytes u'.bytes v'.bytes 32 u.width u'.width h
  exact ⟨(Encoding.raw_challenge_eq _ _).mpr hh.1, (Encoding.raw_challenge_eq _ _).mpr hh.2⟩

theorem innerInput_injective {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    (r p r' p' : A) (msg msg' : Bytes)
    (hr : r ≠ 0) (hp : p ≠ 0) (hr' : r' ≠ 0) (hp' : p' ≠ 0)
    (h : innerInput enc r p msg = innerInput enc r' p' msg') :
    r = r' ∧ p = p' ∧ msg = msg' := by
  have h₁ := Encoding.split_fixed_prefix (enc.encode r) (enc.encode p ++ msg)
    (enc.encode r') (enc.encode p' ++ msg') w (enc.length r hr) (enc.length r' hr')
    (by simpa [innerInput, List.append_assoc] using h)
  have h₂ := Encoding.split_fixed_prefix (enc.encode p) msg (enc.encode p') msg' w
    (enc.length p hp) (enc.length p' hp') h₁.2
  exact ⟨enc.injective r r' hr hr' h₁.1, enc.injective p p' hp hp' h₂.1, h₂.2⟩

/-- Real-width VSRC separates combiner inputs from each nonidentity inner role.
It does not separate the two inner roles from each other. -/
theorem combine_ne_inner {A : Type} [Zero A] {w : Nat} (enc : PointEncoding A w)
    (hw : 32 < w) (r p : A) (hr : r ≠ 0) (hp : p ≠ 0) (msg : Bytes)
    (u v : Challenge) : combineInput u v ≠ innerInput enc r p msg := by
  intro h
  have hl := congrArg List.length h
  simp only [combineInput_length, innerInput, List.length_append, enc.length r hr,
    enc.length p hp] at hl
  omega

/-- A value obtained in ANY role is reused by every later role querying the
same bytes. There is no role-specific cache coordinate. -/
theorem queryHash_cached (c : HashSpec.QueryCache) (b : Bytes) (u : Challenge)
    (hc : c b = some u) :
    (simulateQ HashSpec.romImpl (queryHash b)).run c = pure (u, c) := by
  simp only [queryHash, HasQuery.query, simulateQ_spec_query]
  change (uniformSampleImpl.withCaching b).run c = pure (u, c)
  exact QueryImpl.withCaching_run_some _ hc

end DualCurveSecurity.Source
