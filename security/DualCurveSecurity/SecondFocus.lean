module

public import DualCurveSecurity.SecondTrace
public import DualCurveSecurity.FocusBridge

@[expose] public section
set_option linter.concreteInstances false
namespace DualCurveSecurity.SecondReduction
open DCS OracleSpec OracleComp Managed ENNReal

variable [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
variable {A₁ A₂ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
  [Module F₁ A₁] [Module F₂ A₂] [DecidableEq A₁] [DecidableEq A₂]

omit [DecidableEq A₁] in
theorem sign_passive (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂) (m : Message) :
    Passive (sign P x₁ y m) := by
  unfold sign
  split
  · exact Passive.pure _
  · apply (privateSample_passive _).bind
    intro e
    apply (privateSample_passive _).bind
    intro s₂
    dsimp only
    split
    · apply Passive.bind
      · apply Passive.modify
        · intro _
          rfl
        · intro _ _ _ _ _ he
          exact he
      · intro _
        exact Passive.pure _
    · apply (privateSample_passive _).bind
      intro k₁
      apply Passive.get.bind
      intro before
      apply (answerFirst_passive _).bind
      intro h₁
      apply (answerSecond_passive _).bind
      intro h₂
      split
      · apply Passive.bind
        · apply Passive.modify
          · intro _
            rfl
          · intro _ _ _ _ _ he
            exact he
        · intro _
          exact Passive.pure _
      · apply (program_passive _ _ _).bind
        intro ok
        split <;> exact Passive.pure _

omit [DecidableEq A₁] in
theorem handler_focus_preserves (P : Suite A₁ A₂) (x₁ : Nonzero F₁) (y : A₂)
    (q : SigningBase.Domain) : FocusPreserves (handler P x₁ y q) := by
  rcases q with q | m
  · exact baseImpl_focus_preserves true q
  · exact passive_traced_preserves (sign_passive P x₁ y m) (sign_traced P x₁ y m)

theorem mainRun_focus_preserves (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) :
    FocusPreserves (mainRun P adv y) := by
  unfold mainRun
  apply (passive_traced_preserves (privateSample_passive _) (privateSample_traced _)).bind
  intro x₁
  apply (simulateQ_focus_preserves _ (handler_focus_preserves P x₁ y) _).bind
  rintro ⟨m, bs⟩
  apply (simulateQ_focus_preserves _ (baseImpl_focus_preserves false) _).bind
  intro verified
  apply FocusPreserves.get.bind
  intro s
  exact FocusPreserves.pure _

/-- Provenance for the actual complete source run. In particular every cached
adversarial-origin cell names a real focused query with its exact reply. -/
theorem main_focus_good (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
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
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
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
  exact select_origin P _ _ _ _ _ c hc

/-- Selector reachability is proved from actual source provenance rather than
assumed as an adversary condition. The ordinal check itself handles truncation
to `qb+1` slots. -/
theorem main_cfReachable (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb : Nat) :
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

theorem main_selected_location (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂)
    (out : Output A₂) (log : QueryLog FocusSpec)
    (h : (out, log) ∈ support (main P adv y).withQueryLog)
    (c : Candidate A₂) (hc : out.selected = some c) :
    ∃ input, LocatedFocus log input c.signature.challenge c.ordinal c.position := by
  have hm : out ∈ support (main P adv y) := by
    have hmap : out ∈ support (Prod.fst <$> (main P adv y).withQueryLog) := by
      rw [support_map]
      exact ⟨(out, log), h, rfl⟩
    have heq : Prod.fst <$> (main P adv y).withQueryLog = main P adv y :=
      loggingOracle.fst_map_run_simulateQ _
    rwa [heq] at hmap
  obtain ⟨input, he⟩ := main_selected_origin P adv y out hm c hc
  exact ⟨input, (main_focus_good P adv y out log h).2.2 _ _ _ _ he⟩

omit [Fact (Nat.Prime RealEnvelope.n₁)] [Fact (Nat.Prime RealEnvelope.n₂)]
  [AddCommGroup A₁] [AddCommGroup A₂] [Module F₁ A₁] [Module F₂ A₂]
  [DecidableEq A₁] [DecidableEq A₂] in
theorem selector_some {A : Type} (qb : Nat) (out : Output A) (n : Fin (qb + 1))
    (h : selector qb out = some n) : ∃ c, out.selected = some c ∧ c.ordinal = n.val := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next hlt => exact ⟨c, hc, congrArg Fin.val (Option.some.inj h)⟩
  next => cases h

/-- Successful forks produce distinct raw challenges in the actual selected
signatures. No event is conditioned on eventual extraction success. -/
theorem fork_challenges_differ (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) (left right : Output A₂)
    (h : some (left, right) ∈ support (fork P adv qb y)) :
    ∃ a b, left.selected = some a ∧ right.selected = some b ∧ a.signature.challenge ≠ b.signature.challenge := by
  let inv := fun (out : Output A₂) (log : QueryLog FocusSpec) =>
    ∀ c, out.selected = some c →
      QueryLog.getQueryValue? log focusIndex c.ordinal = some c.signature.challenge
  have hi : ∀ {out log}, (out, log) ∈ support (replayFirstRun (main P adv y)) → inv out log := by
    intro out log hs c hc
    obtain ⟨input, hl⟩ := main_selected_location P adv y out log hs c hc
    exact hl.query_value
  obtain ⟨log₁, log₂, n, hc₁, hc₂, hi₁, hi₂, hne⟩ :=
    contextFork_propertyTransfer (main P adv y) (fun _ => qb) focusIndex (selector qb) inv hi h
  obtain ⟨a, ha, hn₁⟩ := selector_some qb left n hc₁
  obtain ⟨b, hb, hn₂⟩ := selector_some qb right n hc₂
  have he₁ := hi₁ a ha
  have he₂ := hi₂ b hb
  rw [hn₁] at he₁
  rw [hn₂] at he₂
  rw [he₁, he₂] at hne
  exact ⟨a, b, ha, hb, fun he => hne (congrArg some he)⟩

theorem main_pathCfReachable (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second) (y : A₂) (qb : Nat) :
    PathCfReachable (main P adv y) (fun _ => qb) focusIndex (selector qb) :=
  CfReachable.toPathCfReachable (main := main P adv y) (qb := fun _ => qb)
    (i := focusIndex) (cf := selector qb) (main_cfReachable P adv y qb)

/-- Quantitative fork component with no unproved reachability premise. The
remaining A₂ obligations relate this acceptance to L₁ and extract from forks. -/
theorem source_fork_probability (P : Suite A₁ A₂)
    (adv : Suite.LeakedAdversary (A₁ := A₁) (A₂ := A₂) .second)
    (qb : Nat) (y : A₂) :
    acceptance P adv qb y *
      (acceptance P adv qb y / (qb + 1 : Nat) - (2^256 : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← fork P adv qb y}[result.isSome] :=
  fork_probability P adv qb y (main_pathCfReachable P adv y qb)

end DualCurveSecurity.SecondReduction
