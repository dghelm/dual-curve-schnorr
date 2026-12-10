module

import DualCurveSecurity
import VCVio.CryptoFoundations.ReplayFork
import VCVio.CryptoFoundations.ReplayForkCost
import Statements.Extraction

/-! Fix the full prototype statement. This is a trace fact with explicit bad events,
not a random-oracle game, a probability estimate, or an unforgeability theorem. -/
open DualCurveSecurity.Fixing

example {Input Digest Commitment : Type} (commit : Input → Commitment)
    (t u : Trace Input Digest) (c a b : Nat) (x y : Input) (h : Digest)
    (htc : t[c]? = some (.combine h)) (huc : u[c]? = some (.combine h))
    (hta : t[a]? = some (.inner x h)) (hub : u[b]? = some (.inner y h))
    (ht : Consistent t) (hu : Consistent u)
    (hnt : ¬ InnerCollision t) (hnu : ¬ InnerCollision u)
    (hlt : ¬ LateFirstPreimage t) (hlu : ¬ LateFirstPreimage u)
    (hprefix : ∀ k, k < c → t[k]? = u[k]?) : commit x = commit y :=
  shared_prefix_fixes_commitment commit t u c a b x y h htc huc hta hub
    ht hu hnt hnu hlt hlu hprefix

#check OracleComp.contextForkWitness
#check OracleComp.CfReachable.toPathCfReachable
#check OracleComp.contextForkWitness_success
#check OracleComp.le_prEvent_isSome_contextFork
#check OracleComp.isQueryBoundP_contextFork
#check DCS.extract_secret

/-! Non-vacuity and bad-event boundary witnesses (small fixed data). -/
example :
    let t : Trace Nat Nat := [.inner 7 11, .combine 11, .inner 7 11]
    Consistent t ∧ ¬ InnerCollision t ∧ ¬ LateFirstPreimage t := by
  dsimp only
  let t : Trace Nat Nat := [.inner 7 11, .combine 11, .inner 7 11]
  have hi : ∀ (a x h : Nat), t[a]? = some (.inner x h) → x = 7 ∧ h = 11 := by
    intro a x h ha
    simpa [t] using List.mem_of_getElem? ha
  refine ⟨?_, ?_, ?_⟩
  · intro a b x h g ha hb
    exact (hi a x h ha).2.trans (hi b x g hb).2.symm
  · rintro ⟨a, b, x, y, h, ha, hb, hne⟩
    exact hne ((hi a x h ha).1.trans (hi b y h hb).1.symm)
  · rintro ⟨c, a, x, h, hc, ha, hca, hfirst⟩
    have hc_lt : c < 3 := by
      obtain ⟨hc_lt, _⟩ := List.getElem?_eq_some_iff.mp hc
      exact hc_lt
    have hc_eq : c = 1 := by interval_cases c <;> simp_all [t]
    obtain ⟨rfl, rfl⟩ := hi a x h ha
    exact hfirst 0 (by omega) 11 rfl

example :
    let t : Trace Nat Nat := [.combine 11, .inner 7 11]
    LateFirstPreimage t := by
  refine ⟨0, 1, 7, 11, rfl, rfl, by decide, ?_⟩
  intro b hb g
  have : b = 0 := by omega
  subst b
  simp

example :
    let t : Trace Nat Nat := [.inner 7 11, .inner 8 11, .combine 11]
    InnerCollision t := by
  exact ⟨0, 1, 7, 8, 11, rfl, rfl, by decide⟩

section Stage71
set_option linter.concreteInstances false
open DCS DualCurveSecurity
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

example (P : Suite A₁ A₂) :
    P.validSignature.PerfectlyComplete runtime := P.perfectlyComplete

example (P : Suite A₁ A₂) : P.coreLiftSignature = P.signature := P.coreLiftSignature_eq

example (P : Suite A₁ A₂) (side : Survivor)
    (adv : Suite.BrokenAdversary (A₁ := A₁) (A₂ := A₂) side) :
    runtime.evalDist (P.coreBrokenExperiment side adv) {true} =
      runtime.evalDist (P.brokenExperiment side adv) {true} := by rw [P.broken_adapter]

example (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message)
    (hm : ¬ inDomain m) (bs : Envelope) : P.verify pk m bs = pure false :=
  P.verify_outside_domain pk m hm bs

end Stage71

example : Fintype.card DCS.Challenge = 2^256 := DualCurveSecurity.challenge_card

example (sig : DCS.Signature DualCurveSecurity.F₁ DualCurveSecurity.F₂) :
    DCS.decodeSignature DCS.RealEnvelope.codec₁ DCS.RealEnvelope.codec₂
      (DCS.encodeSignature DCS.RealEnvelope.codec₁ DCS.RealEnvelope.codec₂ sig) = .ok sig :=
  DualCurveSecurity.Encoding.envelope_roundtrip sig
