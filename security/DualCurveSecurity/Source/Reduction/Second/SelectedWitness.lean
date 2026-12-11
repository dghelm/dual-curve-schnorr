module

public import DualCurveSecurity.Source.Reduction.Second.Fork
public import DualCurveSecurity.Source.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

structure SelectedTranscript (P : Parameters A₁ A₂) (y : A₂) (s : State) (c : Candidate A₂) where
  other : A₁
  message : Message
  digest : Challenge
  input : Bytes
  valid : Source.earlyValid P (other, y) message c.signature
  commitment : c.commitment = (P.reconstructed (other, y) c.signature).2
  origin : s.cache.lookup input = some (c.signature.challenge, .adversary c.ordinal c.position)
  survivingField : targetField .second input = digest.bytes
  innerEvent : ∃ j : Nat, s.trace[j]? = some (Fixing.Event.inner
    (Source.innerInput P.encoding₂ c.commitment y message.2) digest.bytes)

theorem main_selected_flags (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (out : Output A₂) (hs : out ∈ support (main P adv y))
    (c : Candidate A₂) (hc : out.selected = some c) :
    out.state.badSim = false ∧ out.state.collision = false ∧ out.state.late = false := by
  rw [main] at hs
  obtain ⟨x, _, hs⟩ := mem_support_bind_peel _ _ hs
  obtain ⟨r, _, hs⟩ := mem_support_bind_peel _ _ hs
  rw [finish] at hs
  obtain ⟨v, _, hs⟩ := mem_support_bind_peel _ _ hs
  rw [mem_support_pure_iff] at hs
  subst out
  obtain ⟨_, hb, hc', hl, _⟩ := select_details P _ r.1.2.1 _ _ _ c hc
  exact ⟨hb, hc', hl⟩

theorem main_selected_transcript (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (out : Output A₂) (hs : out ∈ support (main P adv y))
    (c : Candidate A₂) (hc : out.selected = some c) :
    Nonempty (SelectedTranscript P y out.state c) := by
  rw [main] at hs
  obtain ⟨x, _, hs⟩ := mem_support_bind_peel _ _ hs
  obtain ⟨r, _, hs⟩ := mem_support_bind_peel _ _ hs
  rw [finish] at hs
  obtain ⟨v, hv, hs⟩ := mem_support_bind_peel _ _ hs
  rw [mem_support_pure_iff] at hs
  subst out
  obtain ⟨hverified, _, _, _, bytes, input, hb, hd, hlast, _, hcell, hcommit⟩ :=
    select_details P _ r.1.2.1 _ _ _ c hc
  have hv' : (true, v.2) ∈ support ((simulateQ (baseImpl .second false)
      (Source.verify P (r.1.1, y) r.1.2.1 r.1.2.2)).run r.2) := by
    have he : v = (true, v.2) := Prod.ext hverified rfl
    rwa [he] at hv
  obtain ⟨w⟩ := verify_success_witness .second P _ _ _ _ _ hv'
  have hbytes : bytes = w.bytes := Option.some.inj (hb.symm.trans w.envelope_eq)
  subst bytes
  have hsig : w.sig = c.signature := by
    rw [w.decoded] at hd
    exact Option.some.inj hd
  have hinput : input = Source.combineInput w.firstDigest w.secondDigest :=
    Option.some.inj (hlast.symm.trans w.last)
  subst input
  refine ⟨⟨r.1.1, r.1.2.1, w.secondDigest, _, hsig ▸ w.valid, hcommit, hcell, ?_, ?_⟩⟩
  · exact targetField_combineInput .second _ _
  · refine ⟨r.2.trace.length + 1, ?_⟩
    rw [w.events]
    simp only [List.getElem?_append_right (by omega : r.2.trace.length ≤ r.2.trace.length + 1)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Fixing.Event.inner.injEq]
    exact ⟨by rw [hcommit, ← hsig], True.intro⟩

theorem main_selected_safe (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (y : A₂) (out : Output A₂) (hs : out ∈ support (main P adv y))
    (c : Candidate A₂) (hc : out.selected = some c) :
    Fixing.Consistent out.state.trace ∧ ¬ Fixing.InnerCollision out.state.trace ∧
      ¬ Fixing.LateFirstPreimage out.state.trace := by
  obtain ⟨_, hcollision, hlate⟩ := main_selected_flags P adv y out hs c hc
  refine ⟨main_consistent P adv y out hs, ?_, main_no_late P adv y out hs hlate⟩
  exact Managed.no_collision_of_flag (safetyView out.state)
    (main_invariant historyRules Managed.history_empty P adv y out hs)
    (main_invariant Managed.collisionRules Managed.collisionState_empty P adv y out hs) hcollision

end DualCurveSecurity.Source.Reduction.Second
