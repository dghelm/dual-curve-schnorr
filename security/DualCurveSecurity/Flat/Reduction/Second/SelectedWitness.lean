module

public import DualCurveSecurity.Flat.Reduction.Second.Fork
public import DualCurveSecurity.Flat.Reduction.Verification

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Flat.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

structure SelectedTranscript (P : Parameters A₁ A₂) (y : A₂) (s : State) (c : Candidate A₂) where
  other : A₁
  message : Message
  input : Bytes
  valid : Flat.earlyValid P (other,y) message c.signature
  commitment : c.commitment = (P.reconstructed (other,y) c.signature).2
  input_eq : input = Flat.flatInput P (P.reconstructed (other,y) c.signature).1 (P.reconstructed (other,y) c.signature).2
    other y message
  origin : s.cache.lookup input = some (c.signature.challenge,.adversary c.ordinal c.position)

theorem main_selected_transcript (P : Parameters A₁ A₂)
    (adv : Flat.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (out : Output A₂)
    (hs : out ∈ support (main P adv y)) (c : Candidate A₂) (hc : out.selected = some c) :
    Nonempty (SelectedTranscript P y out.state c) := by
  rw [main] at hs
  obtain ⟨x,_,hs⟩ := mem_support_bind_peel _ _ hs
  obtain ⟨r,_,hs⟩ := mem_support_bind_peel _ _ hs
  rw [finish] at hs
  obtain ⟨v,hv,hs⟩ := mem_support_bind_peel _ _ hs
  rw [mem_support_pure_iff] at hs
  subst out
  obtain ⟨hverified,_,bytes,input,hb,hd,hlast,hcell,hcommit⟩ := select_details P _ r.1.2.1 _ _ _ c hc
  have hv' : (true,v.2) ∈ support ((simulateQ (baseImpl false)
      (Flat.verify P (r.1.1,y) r.1.2.1 r.1.2.2)).run r.2) := by
    have he : v = (true,v.2) := Prod.ext hverified rfl
    rwa [he] at hv
  obtain ⟨w⟩ := verify_success_witness P _ _ _ _ _ hv'
  have hbytes : bytes = w.bytes := Option.some.inj (hb.symm.trans w.envelope_eq)
  subst bytes
  have hsig : w.sig = c.signature := by rw [w.decoded] at hd; exact Option.some.inj hd
  have hi := Option.some.inj (hlast.symm.trans w.last)
  refine ⟨⟨r.1.1,r.1.2.1,input,hsig ▸ w.valid,hcommit,?_,hcell⟩⟩
  simpa only [hsig] using hi

end DualCurveSecurity.Flat.Reduction.Second
