module

public import DualCurveSecurity.Companion.Second.Certified

public import DualCurveSecurity.SecondCorollaries
public import DualCurveSecurity.Strong.Second.Trace
public import DualCurveSecurity.FocusBridge
public import DualCurveSecurity.Strong.Second.Reduction

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.Strong.Second
open DCS OracleComp OracleSpec Managed
variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

open DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed ENNReal


theorem mainRun_focus_preserves (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    FocusPreserves (mainRun P adv y) := by
  unfold mainRun
  apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
  intro x₁
  apply (simulateQ_focus_preserves _ (handler_focus_preserves P x₁ y) _).bind
  rintro ⟨other, m, bs⟩
  apply (simulateQ_focus_preserves _ (baseImpl_focus_preserves false) _).bind
  intro verified
  apply FocusPreserves.get.bind
  intro s
  exact FocusPreserves.pure _

/-- Provenance for the actual complete source run. In particular every cached
adversarial-origin cell names a real focused query with its exact reply. -/
theorem main_focus_good (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (log : QueryLog FocusSpec)
    (h : (out, log) ∈ support (main P adv y).withQueryLog) : FocusGood out.state log := by
  rw [main_eq_run, logged_map, support_map] at h
  obtain ⟨z, hz, h⟩ := h
  cases h
  simpa only [List.nil_append, id_eq] using
    mainRun_focus_preserves P adv y {} [] focusGood_empty z hz

omit [DecidableEq A₁] [DecidableEq A₂] in
theorem select_origin (P : Suite A₁ A₂) (pk : A₁ × A₂) (m : Message) (bs : Envelope)
    (verified : Bool) (s : State) (c : Candidate A₂)
    (h : select P pk m bs verified s = some c) :
    ∃ input, s.combine.lookup input =
      some (c.signature.challenge, .adversary c.ordinal c.position) := by
  unfold select at h
  split at h
  · cases h
  · obtain ⟨bytes, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sig, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨input, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨e, origin⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    cases origin with
    | signing => cases h
    | verification => cases h
    | adversary ordinal position =>
      dsimp only at h
      by_cases heq : e = sig.challenge
      · rw [ite_eq_left heq] at h
        have hc' := Option.some.inj h
        rw [← hc']
        exact ⟨input, heq ▸ he⟩
      · rw [ite_eq_right heq] at h
        cases h

theorem main_selected_origin (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (h : out ∈ support (main P adv y)) (c : Candidate A₂)
    (hc : out.selected = some c) :
    ∃ input, out.state.combine.lookup input =
      some (c.signature.challenge, .adversary c.ordinal c.position) := by
  rw [main] at h
  obtain ⟨x₁, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨result, _, h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨last, _, hout⟩ := mem_support_bind_peel _ _ h
  rw [support_pure, Set.mem_singleton_iff] at hout
  subst out
  exact select_origin P _ result.1.2.1 _ _ _ c hc

/-- Selector reachability is proved from actual source provenance rather than
assumed as an adversary condition. The ordinal check itself handles truncation
to `qb+1` slots. -/
theorem main_cfReachable (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb : Nat) :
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

theorem main_pathCfReachable (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb : Nat) :
    PathCfReachable (main P adv y) (fun _ => qb) focusIndex (selector qb) :=
  CfReachable.toPathCfReachable (main := main P adv y) (qb := fun _ => qb)
    (i := focusIndex) (cf := selector qb) (main_cfReachable P adv y qb)

/-- Quantitative fork component with no unproved reachability premise. The
accepted K₁ adapter and actual extraction compose this bound at the headline. -/
theorem source_fork_probability (P : Suite A₁ A₂)
    (adv : Suite.CompanionAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) :
    acceptance P adv qb y *
      (acceptance P adv qb y / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← fork P adv qb y}[result.isSome] :=
  fork_probability P adv qb y (main_pathCfReachable P adv y qb)


end DualCurveSecurity.Strong.Second
