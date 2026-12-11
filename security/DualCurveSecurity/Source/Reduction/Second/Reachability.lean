module

public import DualCurveSecurity.Source.Reduction.Second.Focus

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Source.Reduction.Second
open DCS OracleSpec OracleComp
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem select_details (P : Parameters A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (verified : Bool) (s : State) (c : Candidate A₂)
    (h : select P pk m bs verified s = some c) :
    verified = true ∧ s.badSim = false ∧ s.collision = false ∧ s.late = false ∧ ∃ bytes input,
      bs = some bytes ∧
      (decodeSignature RealEnvelope.codec₁ RealEnvelope.codec₂ bytes).toOption = some c.signature ∧
      s.lastCombine = some input ∧ input.length = 64 ∧
      s.cache.lookup input = some (c.signature.challenge, .adversary c.ordinal c.position) ∧
      c.commitment = (P.reconstructed pk c.signature).2 := by
  unfold select at h
  split at h
  · cases h
  next hfail =>
    have hv : verified = true := by cases he : verified <;> simp_all
    have hb : s.badSim = false := by cases he : s.badSim <;> simp_all
    have hc : s.collision = false := by cases he : s.collision <;> simp_all
    have hl : s.late = false := by cases he : s.late <;> simp_all
    obtain ⟨bytes, hbytes, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sig, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨input, hlast, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next hlen =>
      obtain ⟨⟨e, origin⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      cases origin with
      | inner => cases h
      | signing => cases h
      | verification => cases h
      | adversary ordinal position =>
        dsimp only at h
        split at h
        next heq =>
          have hc' := Option.some.inj h
          rw [← hc']
          exact ⟨hv, hb, hc, hl, bytes, input, hbytes, hd, hlast, by simpa using hlen,
            heq ▸ he, rfl⟩
        · cases h

theorem main_selected_origin (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (hout : out ∈ support (main P adv y)) (c : Candidate A₂)
    (hc : out.selected = some c) : ∃ input, out.state.cache.lookup input =
      some (c.signature.challenge, .adversary c.ordinal c.position) := by
  rw [main] at hout
  obtain ⟨x, _, hout⟩ := mem_support_bind_peel _ _ hout
  obtain ⟨r, _, hout⟩ := mem_support_bind_peel _ _ hout
  rw [finish] at hout
  obtain ⟨v, _, hout⟩ := mem_support_bind_peel _ _ hout
  rw [mem_support_pure_iff] at hout
  subst out
  obtain ⟨_, _, _, _, bytes, input, _, _, _, _, he, _⟩ := select_details P _ r.1.2.1 _ _ _ c hc
  exact ⟨input, he⟩

/-- Reachability is a proved property of this concrete single-cache source. -/
theorem main_cfReachable (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb : Nat) :
    CfReachable (main P adv y) (fun _ => qb) focusIndex (selector qb) := by
  intro out log h n hn
  obtain ⟨c, hc, hn⟩ := Option.bind_eq_some_iff.mp hn
  split at hn
  next hlt =>
    simp only [Option.some.injEq] at hn
    have hord : c.ordinal = n.val := congrArg Fin.val hn
    have hg := main_focus_good P adv y out log h
    have hm : out ∈ support (main P adv y) := by
      have hmap : out ∈ support (Prod.fst <$> (main P adv y).withQueryLog) :=
        by rw [support_map]; exact ⟨(out, log), h, rfl⟩
      have heq : Prod.fst <$> (main P adv y).withQueryLog = main P adv y :=
        loggingOracle.fst_map_run_simulateQ _
      rwa [heq] at hmap
    obtain ⟨input, he⟩ := main_selected_origin P adv y out hm c hc
    have hp := (hg.2.2 input c.signature.challenge c.ordinal c.position he).query_value
    rw [hord] at hp
    rw [hp]
    rfl
  next => cases hn

theorem main_pathCfReachable (P : Parameters A₁ A₂)
    (adv : Source.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb : Nat) :
    PathCfReachable (main P adv y) (fun _ => qb) focusIndex (selector qb) :=
  CfReachable.toPathCfReachable (main := main P adv y) (qb := fun _ => qb)
    (i := focusIndex) (cf := selector qb) (main_cfReachable P adv y qb)

end DualCurveSecurity.Source.Reduction.Second
